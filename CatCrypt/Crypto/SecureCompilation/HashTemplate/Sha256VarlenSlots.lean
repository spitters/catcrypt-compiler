/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256MultiRef

/-!
# SHA-256 of any length as a block loop over the slot layout of the linked kernel

The linked SHA-256 compression `Sha256Linked.sha256Kernel` takes an output array of 8 words and
an input array `hm` of 24 words, the 8 chaining words followed by the 16 message words, each in a
64-bit slot; its meaning `sha256KRef` is `sha2CompressRef sha256P` on the low 32 bits of the slots,
where every slot lies below `2 ^ 32`. This module states the block loop of a message of any
length at that layout and proves that it computes `HMACMulti.sha256Multi`.

`slotIn o w` is the input array of a trip: the chaining slots `o` and the message slots `w`.
`kernelOut hm` is the output of the kernel on `hm`, the zero extension of `sha256KRef`'s value.
`slotLoop msg` folds `kernelOut ∘ slotIn` over the FIPS 180-4 padded blocks of `msg` from the slots of
the initial hash value, with the 16 big-endian message words of each block.

## Main results

* `slotStep_low`: one trip is `Sha256MultiRef.sha256MultiRef` on the low halves of the slots.
* `slotLoop_low`: the loop is `mdIterate sha256MultiRef sha256P.H0` on the low halves.
* `sha256Multi_eq_slotLoop`: `sha256Multi msg` is the serialization of the low halves of the loop.
* `slotIn_lt`, `slotLoop_lt`: every slot the loop passes to the kernel and every slot it
  returns lies below `2 ^ 32`, the condition under which `sha256KRef` has a value.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256VarlenSlots

open CatCrypt.Crypto.Primitives.HMACMulti

/-! ## The slot layout -/

/-- The input array of a trip: the chaining slots `o` at `0..8`, the message slots `w` at `8..24`. -/
def slotIn (o : Fin 8 → BitVec 64) (w : Fin 16 → BitVec 64) : Fin 24 → BitVec 64 :=
  fun i => if h : i.1 < 8 then o ⟨i.1, h⟩ else w ⟨i.1 - 8, by omega⟩

/-- The output of the kernel on the input array `hm`: the template compression at SHA-256 on the
    low halves of the chaining and message slots, each word zero-extended to a slot. -/
def kernelOut (hm : Fin 24 → BitVec 64) : Fin 8 → BitVec 64 :=
  fun i => (sha256P.sha2CompressRef (fun k => (hm ⟨k.1, by omega⟩).setWidth 32)
    (fun j => (hm ⟨8 + j.1, by omega⟩).setWidth 32) i).setWidth 64

/-- The 16 message slots of a block: its big-endian words, zero-extended. -/
def blockSlots (b : Fin 64 → UInt8) : Fin 16 → BitVec 64 :=
  fun j => (sha256BlockWords b j).setWidth 64

/-- One trip of the block loop: the kernel on the chaining slots and the slots of the block. -/
def slotStep (o : Fin 8 → BitVec 64) (b : Fin 64 → UInt8) : Fin 8 → BitVec 64 :=
  kernelOut (slotIn o (blockSlots b))

/-- The slots of the SHA-256 initial hash value. -/
def slotIV : Fin 8 → BitVec 64 := fun i => (sha256P.H0 i).setWidth 64

/-- **The block loop** over the padded blocks of `msg` from `slotIV`. -/
def slotLoop (msg : List UInt8) : Fin 8 → BitVec 64 := mdIterate slotStep slotIV msg

/-! ## Low halves -/

/-- The low half of the zero extension of a 32-bit word is the word. -/
theorem low_setWidth (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- The zero extension of a 32-bit word lies below `2 ^ 32`. -/
theorem setWidth_lt (x : BitVec 32) : (x.setWidth 64).toNat < 2 ^ 32 := by
  simp only [BitVec.toNat_setWidth]
  have := x.isLt
  omega

/-- A chaining slot of the input array. -/
theorem slotIn_lo (o : Fin 8 → BitVec 64) (w : Fin 16 → BitVec 64) (k : Fin 8) :
    slotIn o w ⟨k.1, by omega⟩ = o k :=
  dite_eq_left k.2

/-- A message slot of the input array. -/
theorem slotIn_hi (o : Fin 8 → BitVec 64) (w : Fin 16 → BitVec 64) (j : Fin 16) :
    slotIn o w ⟨8 + j.1, by omega⟩ = w j :=
  (dite_eq_right (show ¬ (8 + j.1 < 8) by omega)).trans
    (congrArg w (Fin.ext (Nat.add_sub_cancel_left 8 j.1)))

/-- **One trip** is the template compression `sha256MultiRef` on the low halves of the chaining
    slots. -/
theorem slotStep_low (o : Fin 8 → BitVec 64) (b : Fin 64 → UInt8) :
    (fun i => (slotStep o b i).setWidth 32) = sha256MultiRef (fun i => (o i).setWidth 32) b := by
  have hA : (fun k : Fin 8 => (slotIn o (blockSlots b) ⟨k.1, by omega⟩).setWidth 32) =
      fun k => (o k).setWidth 32 := funext fun k => by rw [slotIn_lo]
  have hB : (fun j : Fin 16 => (slotIn o (blockSlots b) ⟨8 + j.1, by omega⟩).setWidth 32) =
      sha256BlockWords b := funext fun j => by
        rw [slotIn_hi]; exact low_setWidth _
  funext i
  show ((sha256P.sha2CompressRef
      (fun k : Fin 8 => (slotIn o (blockSlots b) ⟨k.1, by omega⟩).setWidth 32)
      (fun j : Fin 16 => (slotIn o (blockSlots b) ⟨8 + j.1, by omega⟩).setWidth 32) i).setWidth
        64).setWidth 32 =
    sha256P.sha2CompressRef (fun i => (o i).setWidth 32) (sha256BlockWords b) i
  refine (low_setWidth _).trans ?_
  exact congrFun (congr (congrArg sha256P.sha2CompressRef hA) hB) i

/-- The fold of `slotStep` over any list of blocks is the fold of `sha256MultiRef` on the low
    halves. -/
theorem foldl_slotStep (bs : List (Fin 64 → UInt8)) (o : Fin 8 → BitVec 64) :
    (fun i => (bs.foldl slotStep o i).setWidth 32) =
      bs.foldl sha256MultiRef (fun i => (o i).setWidth 32) := by
  induction bs generalizing o with
  | nil => rfl
  | cons b bs ih =>
    exact (ih (slotStep o b)).trans (congrArg (fun s => bs.foldl sha256MultiRef s)
      (slotStep_low o b))

/-- The low halves of the initial slots are the initial hash value. -/
theorem slotIV_low : (fun i => (slotIV i).setWidth 32) = sha256P.H0 :=
  funext fun i => low_setWidth (sha256P.H0 i)

/-- **The block loop** is, on the low halves, the Merkle–Damgård iteration of the template
    compression from `sha256P.H0`. -/
theorem slotLoop_low (msg : List UInt8) :
    (fun i => (slotLoop msg i).setWidth 32) = mdIterate sha256MultiRef sha256P.H0 msg :=
  (foldl_slotStep _ slotIV).trans (by rw [slotIV_low]; rfl)

/-- **SHA-256 of a message of any length is the block loop over the kernel's slot layout**:
    `sha256Multi msg` is the serialization of the low halves of `slotLoop msg`. -/
theorem sha256Multi_eq_slotLoop (msg : List UInt8) :
    sha256Multi msg = List.ofFn (Primitives.SHA256.serializeState fun i =>
      UInt32.ofBitVec ((slotLoop msg i).setWidth 32)) := by
  rw [sha256Multi_eq_ref, ← slotLoop_low]

/-! ## The slots lie below `2 ^ 32` -/

/-- Every slot of the input array of a trip lies below `2 ^ 32` when the chaining slots do. -/
theorem slotIn_lt (o : Fin 8 → BitVec 64) (b : Fin 64 → UInt8) (ho : ∀ i, (o i).toNat < 2 ^ 32)
    (i : Fin 24) : (slotIn o (blockSlots b) i).toNat < 2 ^ 32 := by
  unfold slotIn
  split <;> first | exact ho _ | exact setWidth_lt _

/-- Every output slot of the kernel lies below `2 ^ 32`. -/
theorem kernelOut_lt (hm : Fin 24 → BitVec 64) (i : Fin 8) : (kernelOut hm i).toNat < 2 ^ 32 :=
  setWidth_lt _

/-- The fold of `slotStep` keeps every slot below `2 ^ 32`. -/
theorem foldl_slotStep_lt (bs : List (Fin 64 → UInt8)) (o : Fin 8 → BitVec 64)
    (ho : ∀ i, (o i).toNat < 2 ^ 32) (i : Fin 8) : (bs.foldl slotStep o i).toNat < 2 ^ 32 := by
  induction bs generalizing o with
  | nil => exact ho i
  | cons b bs ih => exact ih (slotStep o b) (fun k => kernelOut_lt _ k)

/-- Every slot of the block loop lies below `2 ^ 32`. -/
theorem slotLoop_lt (msg : List UInt8) (i : Fin 8) : (slotLoop msg i).toNat < 2 ^ 32 :=
  foldl_slotStep_lt _ slotIV (fun k => setWidth_lt (sha256P.H0 k)) i

end CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256VarlenSlots
