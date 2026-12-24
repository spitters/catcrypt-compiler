/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305
public import CatCrypt.Crypto.Primitives.Poly1305

/-!
# The Poly1305 step iterated over a message is the Poly1305 of RFC 8439

`polyStep` is the reference step of the Poly1305 kernel on ten input words. This module gives the
input words of a message block of bytes (`polySlots`), iterates the step over the blocks of a
message (`polyMac`), and proves that the two tag words of the result are the tag
`Primitives.Poly1305.poly1305` of RFC 8439 of the same key and message bytes. The key half `r` is
clamped by the step. A full block has the pad bit `2 ^ 128`; the final block of `k < 16` bytes has
the byte `1` after its bytes, which is the number `2 ^ (8 k)`.

## Main definitions

* `polySlots`: the ten input words of the accumulator words, the key bytes and a block.
* `polyMac`: the step iterated over the blocks of a message, from the accumulator `0`.

## Main results

* `bytesToNat_append_one`: the byte `1` after a block is the pad of `blockToNat`.
* `polyMac_eq`: the five words of `polyMac` are those of the accumulator of RFC 8439.
* `polyMac_tag`: **the tag words of `polyMac` are the tag of RFC 8439.**
* `polyMac_tagBytes`: the same for the 16 tag bytes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.Primitives.Poly1305

/-! ## 1. Bytes as numbers -/

/-- The fold of `bytesToNat` from an accumulator `a` at the bit position `n`. -/
theorem bytesToNat_fold (l : List UInt8) (a n : Nat) :
    (l.foldl (fun (acc : Nat × Nat) b => (acc.1 + b.toNat * 2 ^ acc.2, acc.2 + 8)) (a, n)).1 =
      a + 2 ^ n * (l.foldl (fun (acc : Nat × Nat) b =>
        (acc.1 + b.toNat * 2 ^ acc.2, acc.2 + 8)) (0, 0)).1 := by
  induction l generalizing a n with
  | nil => simp
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [ih (a + b.toNat * 2 ^ n) (n + 8), ih (0 + b.toNat * 2 ^ 0) (0 + 8)]
      ring

/-- The number of a nonempty list of bytes. -/
theorem bytesToNat_cons (b : UInt8) (l : List UInt8) :
    bytesToNat (b :: l) = b.toNat + 256 * bytesToNat l := by
  unfold bytesToNat
  rw [List.foldl_cons, bytesToNat_fold]
  simp

/-- The number of the empty list. -/
theorem bytesToNat_nil : bytesToNat [] = 0 := by
  unfold bytesToNat
  rfl

/-- The number of a concatenation. -/
theorem bytesToNat_append (l l' : List UInt8) :
    bytesToNat (l ++ l') = bytesToNat l + 2 ^ (8 * l.length) * bytesToNat l' := by
  induction l with
  | nil => simp [bytesToNat_nil]
  | cons b l ih =>
      rw [List.cons_append, bytesToNat_cons, bytesToNat_cons, ih, List.length_cons,
        show 8 * (l.length + 1) = 8 + 8 * l.length by ring, pow_add]
      ring

/-- A list of `k` bytes is a number below `2 ^ (8 k)`. -/
theorem bytesToNat_lt (l : List UInt8) : bytesToNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [bytesToNat_nil]
  | cons b l ih =>
      have hb := b.toNat_lt
      rw [bytesToNat_cons, List.length_cons, show 8 * (l.length + 1) = 8 + 8 * l.length by ring,
        pow_add]
      omega

/-- At most 16 bytes are a number below `2 ^ 128`. -/
theorem bytesToNat_lt16 {l : List UInt8} (h : l.length ≤ 16) : bytesToNat l < 2 ^ 128 :=
  (bytesToNat_lt l).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- **The pad of a short block**: the byte `1` after the bytes of a block gives the number
    `blockToNat` of the block. -/
theorem bytesToNat_append_one (l : List UInt8) : bytesToNat (l ++ [1]) = blockToNat l := by
  unfold blockToNat
  rw [bytesToNat_append, bytesToNat_cons, bytesToNat_nil]
  simp

/-- The number of a block of at most 16 bytes, below `2 ^ 129`. -/
theorem blockToNat_lt {l : List UInt8} (h : l.length ≤ 16) : blockToNat l < 2 ^ 129 := by
  have h1 := bytesToNat_lt16 h
  have h2 : 2 ^ (8 * l.length) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold blockToNat
  omega

/-! ## 2. The clamp -/

/-- The clamp of a number of 128 bits is the clamp of its two words. -/
theorem polyClamp_eq (R : Nat) (hR : R < 2 ^ 128) :
    (BitVec.ofNat 64 R &&& polyClamp0).toNat +
        2 ^ 64 * (BitVec.ofNat 64 (R / 2 ^ 64) &&& polyClamp1).toNat = clampR R := by
  have key : ∀ a b : BitVec 64, (b ++ a).toNat = a.toNat + 2 ^ 64 * b.toNat := fun a b => by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]
    ring
  have hR' : (BitVec.ofNat 64 (R / 2 ^ 64) ++ BitVec.ofNat 64 R).toNat = R := by
    rw [key, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hC : (polyClamp1 ++ polyClamp0).toNat = 0x0ffffffc0ffffffc0ffffffc0fffffff := by decide
  rw [← key, ← BitVec.and_append, BitVec.toNat_and, hR', hC]
  unfold clampR
  rfl

/-! ## 3. The step on a block of bytes -/

/-- **The ten input words of the step** at the words `o` of the previous result, the 32 key bytes
    `key` and the block `blk` of at most 16 bytes: the accumulator words of `o`, the two words of
    `r`, the three words of the padded block, and the two words of `s`. -/
def polySlots (key : List UInt8) (o : Fin 5 → BitVec 64) (blk : List UInt8) :
    Fin 10 → BitVec 64 :=
  ![o 0, o 1, o 2,
    BitVec.ofNat 64 (bytesToNat (key.take 16)),
    BitVec.ofNat 64 (bytesToNat (key.take 16) / 2 ^ 64),
    BitVec.ofNat 64 (blockToNat blk), BitVec.ofNat 64 (blockToNat blk / 2 ^ 64),
    BitVec.ofNat 64 (blockToNat blk / 2 ^ 128),
    BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16)),
    BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16) / 2 ^ 64)]

/-- **The step iterated over the blocks of a message**, from the accumulator `0` and the tag `s`
    of the empty message. -/
def polyMac (key msg : List UInt8) : Fin 5 → BitVec 64 :=
  (chunkMessage msg).foldl (fun o blk => polyStep (polySlots key o blk))
    (polyOut 0 (bytesToNat ((key.drop 16).take 16)))

/-- The step at the words of an accumulator below the prime is the block step of RFC 8439. -/
theorem polyStep_slots (key blk : List UInt8) (hb : blk.length ≤ 16) {A : Nat} (hA : A < polyP) :
    polyStep (polySlots key (polyOut A (bytesToNat ((key.drop 16).take 16))) blk) =
      polyOut (processBlock (clampR (bytesToNat (key.take 16))) A blk)
        (bytesToNat ((key.drop 16).take 16)) := by
  have hr : bytesToNat (key.take 16) < 2 ^ 128 := bytesToNat_lt16 (by simp)
  have hs : bytesToNat ((key.drop 16).take 16) < 2 ^ 128 :=
    bytesToNat_lt16 ((List.length_take_le _ _))
  have hB := blockToNat_lt hb
  have hA' : A < 2 ^ 130 := hA.trans (by decide)
  obtain ⟨s, hse⟩ : ∃ s, s = bytesToNat ((key.drop 16).take 16) := ⟨_, rfl⟩
  rw [← hse] at hs ⊢
  have hS : polyS (polySlots key (polyOut A s) blk) = s := by
    change (BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16))).toNat +
      2 ^ 64 * (BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16) / 2 ^ 64)).toNat = _
    rw [← hse]
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hAcc : polyAcc (polySlots key (polyOut A s) blk) = A := by
    change (BitVec.ofNat 64 _).toNat + 2 ^ 64 * (BitVec.ofNat 64 _).toNat +
      2 ^ 128 * ((BitVec.ofNat 64 _).toNat % 4) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hMsg : polyMsg (polySlots key (polyOut A s) blk) = blockToNat blk := by
    change (BitVec.ofNat 64 _).toNat + 2 ^ 64 * (BitVec.ofNat 64 _).toNat +
      2 ^ 128 * ((BitVec.ofNat 64 _).toNat % 2) = _
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hR : polyR (polySlots key (polyOut A s) blk) = clampR (bytesToNat (key.take 16)) :=
    polyClamp_eq _ hr
  have hN : polyNext (polySlots key (polyOut A s) blk) =
      processBlock (clampR (bytesToNat (key.take 16))) A blk := by
    unfold polyNext processBlock mulMod addMod poly1305_prime
    rw [hAcc, hMsg, hR]
    exact (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)).symm
  rw [polyStep, hN, hS]

/-! ## 4. The iteration -/

/-- A block step of RFC 8439 returns an accumulator below the prime. -/
theorem processBlock_lt (r A : Nat) (blk : List UInt8) : processBlock r A blk < polyP := by
  unfold processBlock mulMod poly1305_prime
  exact Nat.mod_lt _ (by decide)

/-- The blocks of a message have at most 16 bytes. -/
theorem chunkMessage_length (msg : List UInt8) :
    ∀ blk ∈ chunkMessage msg, blk.length ≤ 16 := by
  induction h : msg.length using Nat.strong_induction_on generalizing msg with
  | _ n ih =>
      cases msg with
      | nil => intro blk hb; unfold chunkMessage at hb; simp at hb
      | cons b l =>
          intro blk hb
          unfold chunkMessage at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact List.length_take_le _ _
          · refine ih ((b :: l).drop 16).length ?_ _ rfl blk hb
            rw [← h, List.length_drop, List.length_cons]
            omega

/-- The step iterated over blocks of at most 16 bytes, from the words of an accumulator below
    the prime, gives the words of the iterated block step of RFC 8439. -/
theorem polyStep_foldl (key : List UInt8) (blks : List (List UInt8))
    (hb : ∀ blk ∈ blks, blk.length ≤ 16) {A : Nat} (hA : A < polyP) :
    blks.foldl (fun o blk => polyStep (polySlots key o blk))
        (polyOut A (bytesToNat ((key.drop 16).take 16))) =
      polyOut (blks.foldl (processBlock (clampR (bytesToNat (key.take 16)))) A)
        (bytesToNat ((key.drop 16).take 16)) := by
  induction blks generalizing A with
  | nil => rfl
  | cons blk blks ih =>
      rw [List.foldl_cons, List.foldl_cons, polyStep_slots key blk (hb _ List.mem_cons_self) hA]
      exact ih (fun b h => hb b (List.mem_cons_of_mem _ h)) (processBlock_lt _ _ _)

/-- **The words of `polyMac`** are those of the final accumulator of RFC 8439 and of its tag. -/
theorem polyMac_eq (key msg : List UInt8) :
    polyMac key msg = polyOut
      ((chunkMessage msg).foldl (processBlock (clampR (bytesToNat (key.take 16)))) 0)
      (bytesToNat ((key.drop 16).take 16)) :=
  polyStep_foldl key _ (chunkMessage_length msg) (by decide)

/-- **The iterated step computes the Poly1305 of RFC 8439**: the two tag words of `polyMac` at
    the bytes of the key and the message are the tag `Primitives.Poly1305.poly1305`. -/
theorem polyMac_tag (key msg : List UInt8) :
    (polyMac key msg 3).toNat + 2 ^ 64 * (polyMac key msg 4).toNat = poly1305 key msg := by
  rw [polyMac_eq]
  unfold poly1305
  dsimp only
  generalize List.foldl _ 0 (chunkMessage msg) = N
  generalize bytesToNat ((key.drop 16).take 16) = s
  change (BitVec.ofNat 64 ((N + s) % 2 ^ 128)).toNat +
    2 ^ 64 * (BitVec.ofNat 64 ((N + s) % 2 ^ 128 / 2 ^ 64)).toNat = _
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The tag bytes of RFC 8439** are the little-endian bytes of the two tag words. -/
theorem polyMac_tagBytes (key msg : List UInt8) :
    tagToBytes (poly1305 key msg) = (List.range 16).map fun i =>
      ((if i < 8 then (polyMac key msg 3).toNat / 2 ^ (8 * i)
        else (polyMac key msg 4).toNat / 2 ^ (8 * (i - 8))) % 256).toUInt8 := by
  rw [← polyMac_tag]
  have ha := (polyMac key msg 3).isLt
  generalize (polyMac key msg 3).toNat = a at *
  generalize (polyMac key msg 4).toNat = b at *
  unfold tagToBytes
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [Nat.shiftRight_eq_div_pow]
  congr 1
  split
  · rename_i h
    interval_cases i <;> omega
  · rename_i h
    have : 2 ^ (8 * i) = 2 ^ 64 * 2 ^ (8 * (i - 8)) := by
      rw [← pow_add]
      congr 1
      omega
    rw [this, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt ha, Nat.zero_add]

end CatCrypt.Crypto.SecureCompilation.HashTemplate