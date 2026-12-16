/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnEntry
public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked

/-!
# An entry state of the X25519 byte kernel

The linked X25519 byte kernel `x25519KernelAbi hck` takes the 32 bytes of the scalar at `%rdi`
and the 32 bytes of the u-coordinate at `%rsi`, one byte per word. This module gives, for two
byte lists of length 32, a concrete entry state at which the resources of a call of the kernel
hold and its layout reads the two lists: the scalar at address `0`, the u-coordinate at address
`256`, the stack register at `2 ^ 64 - 8` with return index `0`. The only hypothesis about the
kernel is the check `hck : x25519KCICheck = true`, which bounds the frame of its code below
`2 ^ 32`.

## Main definitions

* `byteMem`: the byte memory holding one value modulo `256` per word.
* `entryState`: the entry state of the kernel at two byte lists.

## Main results

* `wordsAt_byteMem`: the words of `byteMem f` are the values of `f` modulo `256`.
* `entryState_reads`: the parameters of the kernel read the two byte lists at `entryState`.
* `x25519KernelAbi_entryAt`: the resources of a call of the kernel hold at `entryState xs ys`,
  at the logical variables read off that state, and the layout reads `xs` and `ys` there.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519KernelEntry

open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnEntry
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState AMem InRange8 Disjoint8 read64)
open CatCrypt.Crypto.SecureCompilation.Haxc (wordsAt)
open CatCrypt.Crypto.SecureCompilation.HashTemplate (redZone redLayout)
open CatCrypt.Crypto.Hax (LinkedFn)
open _root_.Hax (Value)

/-- The byte memory whose byte at an address `y` divisible by `8` is `f (y / 8)` and whose
    other bytes are `0`. -/
def byteMem (f : Nat → Nat) : AMem := fun y =>
  if y.toNat % 8 = 0 then BitVec.ofNat 8 (f (y.toNat / 8)) else 0

/-- The word of `byteMem f` at `8 j` is `f j` modulo `256`. -/
theorem read64_byteMem (f : Nat → Nat) {j : Nat} (hj : 8 * j + 8 ≤ 2 ^ 64) :
    read64 (byteMem f) (BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (f j % 256) := by
  have h0 : 8 * j % 2 ^ 64 = 8 * j := Nat.mod_eq_of_lt (by omega)
  simp only [read64, byteMem, BitVec.toNat_add, BitVec.toNat_ofNat, h0]
  have h8 : 8 * j / 8 = j := by omega
  split_ifs <;> first | omega | simp_all

/-- The frame of the X25519 byte kernel at the System V convention is the frame of its code
    with the red zone. -/
theorem x25519KernelAbi_frame (hck : x25519KCICheck = true) :
    (x25519KernelAbi hck).frame = x25519KFrame + redZone := by
  unfold x25519KernelAbi HashTemplate.ProgKernelData.abiKernel
  simp only [LinkedFn.ofRegion, x25519KData, redLayout, x25519KAbi, x25519KPol]
  generalize x25519KFrame = F
  omega

/-- Unfolding lemma of `x25519KernelAbi`: its layout is `redLayout x25519KAbi x25519KFrame`. -/
theorem x25519KernelAbi_layout (hck : x25519KCICheck = true) :
    (x25519KernelAbi hck).layout = redLayout x25519KAbi x25519KFrame := rfl

/-- The pointer regions of the X25519 byte kernel at the System V convention: the 32 words at
    `%rdi` and the 32 words at `%rsi`. -/
theorem x25519KernelAbi_regions (hck : x25519KCICheck = true) :
    (x25519KernelAbi hck).layout.regions = [("%rdi", 32), ("%rsi", 32)] := by
  simp only [x25519KernelAbi_layout]
  rfl

/-- The region of the out result of the X25519 byte kernel is the region at `%rdi`. -/
theorem x25519KernelAbi_isResRegion (hck : x25519KCICheck = true) (p : String × Nat) :
    isResRegion (x25519KernelAbi hck).layout p = (p == ("%rdi", 32)) := by
  rw [x25519KernelAbi_layout]
  rfl

/-- The parameters of the X25519 byte kernel at the System V convention are those of
    `x25519KAbi`. -/
theorem x25519KernelAbi_args (hck : x25519KCICheck = true) :
    (x25519KernelAbi hck).layout.args = x25519KAbi.args := by
  simp only [x25519KernelAbi_layout]
  rfl

/-- **The entry state of the X25519 byte kernel at two byte lists**: the scalar bytes `xs`, one
    byte per word, at address `0` (`%rdi`), the u-coordinate bytes `ys` at address `256`
    (`%rsi`), the stack register at `2 ^ 64 - 8`, and zero memory elsewhere. -/
def entryState (xs ys : List Nat) : AState where
  regs r := if r = "%rdi" then 0 else if r = "%rsi" then BitVec.ofNat 64 256
    else if r = "%rsp" then BitVec.ofNat 64 (2 ^ 64 - 8) else 0
  mem := byteMem fun j => if j < 32 then xs.getD j 0 else if j < 64 then ys.getD (j - 32) 0
    else 0

/-- An address below `512` lies neither in the return word at `2 ^ 64 - 8` nor in a frame of
    `F` bytes below it, where `F + 520 ≤ 2 ^ 64`. -/
theorem not_inRange8_inFrame_top {F : Nat} (hF : F + 520 ≤ 2 ^ 64) {y : BitVec 64}
    (hy : y.toNat < 512) :
    ¬ InRange8 (BitVec.ofNat 64 (2 ^ 64 - 8)) y
      ∧ ¬ X86Backend.Callee.InFrame (BitVec.ofNat 64 (2 ^ 64 - 8)) F y := by
  simp only [InRange8, X86Backend.Callee.InFrame]
  bv_omega

/-- A byte of the word at `x + 8 k`, where `x + 8 k + 8 ≤ 512`, lies below `512`. -/
theorem toNat_lt_512_of_inRange8 {x : BitVec 64} {k : Nat} {y : BitVec 64}
    (h : InRange8 (x + BitVec.ofNat 64 (8 * k)) y) (hx : x.toNat + 8 * k + 8 ≤ 512) :
    y.toNat < 512 := by
  simp only [InRange8] at h
  bv_omega

/-- The word cells at `256 + 8 k` and at `0 + 8 k'` are separated for `k, k' < 32`. -/
theorem disjoint8_256_0 {k k' : Nat} (hk : k < 32) (hk' : k' < 32) :
    Disjoint8 (BitVec.ofNat 64 256 + BitVec.ofNat 64 (8 * k)) (0 + BitVec.ofNat 64 (8 * k')) := by
  simp only [Disjoint8]
  bv_omega

/-- The register `%rdi` of `entryState xs ys` is `0`. -/
theorem entryState_rdi (xs ys : List Nat) : (entryState xs ys).regs "%rdi" = 0 := by
  simp [entryState]

/-- The register `%rsi` of `entryState xs ys` is `256`. -/
theorem entryState_rsi (xs ys : List Nat) :
    (entryState xs ys).regs "%rsi" = BitVec.ofNat 64 256 := by
  simp [entryState]

/-- The register `%rsp` of `entryState xs ys` is `2 ^ 64 - 8`. -/
theorem entryState_rsp (xs ys : List Nat) :
    (entryState xs ys).regs "%rsp" = BitVec.ofNat 64 (2 ^ 64 - 8) := by
  simp [entryState]

/-- No byte of a region cell of `entryState xs ys` lies in the return word at the stack
    register or in a frame of `F + redZone` bytes below it, where `F + redZone + 520 ≤ 2 ^ 64`. -/
theorem entryState_out {F : Nat} (hF : F + redZone + 520 ≤ 2 ^ 64) (xs ys : List Nat) :
    ∀ (r : String) (m : Nat), (r, m) ∈ [("%rdi", 32), ("%rsi", 32)] → ∀ k < m,
      ∀ y : BitVec 64, InRange8 ((entryState xs ys).regs r + BitVec.ofNat 64 (8 * k)) y →
        ¬ InRange8 ((entryState xs ys).regs "%rsp") y
          ∧ ¬ X86Backend.Callee.InFrame ((entryState xs ys).regs "%rsp") (F + redZone) y := by
  simp only [redZone] at hF ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, entryState_rsp]
  rintro r m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) k hk y hyr
  · refine not_inRange8_inFrame_top (by omega) (toNat_lt_512_of_inRange8 hyr ?_)
    simp only [entryState_rdi]
    simp
    omega
  · refine not_inRange8_inFrame_top (by omega) (toNat_lt_512_of_inRange8 hyr ?_)
    simp only [entryState_rsi]
    simp
    omega

/-- Every cell of the read-only region at `%rsi` of `entryState xs ys` is separated from every
    cell of the result region at `%rdi`, for a layout whose result region is `("%rdi", 32)`. -/
theorem entryState_ro {σ : Haxc.AbiLayout} (hres : ∀ p, isResRegion σ p = (p == ("%rdi", 32)))
    (xs ys : List Nat) :
    ∀ p ∈ [("%rdi", 32), ("%rsi", 32)], ∀ p' ∈ [("%rdi", 32), ("%rsi", 32)],
      isResRegion σ p = false → isResRegion σ p' = true → ∀ k < p.2, ∀ k' < p'.2,
        Disjoint8 ((entryState xs ys).regs p.1 + BitVec.ofNat 64 (8 * k))
          ((entryState xs ys).regs p'.1 + BitVec.ofNat 64 (8 * k')) := by
  simp only [hres, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl) p' (rfl | rfl) h1 h2 k hk k' hk' <;> simp at h1 h2
  rw [entryState_rdi, entryState_rsi]
  exact disjoint8_256_0 hk hk'

/-- Unfolding lemma of `entryState`: its memory. -/
theorem entryState_mem (xs ys : List Nat) :
    (entryState xs ys).mem = byteMem fun j => if j < 32 then xs.getD j 0
      else if j < 64 then ys.getD (j - 32) 0 else 0 := rfl

/-- The `n` words of `byteMem f` from `8 o` are the values of `f` modulo `256` from `o`. -/
theorem wordsAt_byteMem (f : Nat → Nat) (o n : Nat) (h : 8 * (o + n) ≤ 2 ^ 64) :
    Haxc.wordsAt (byteMem f) (BitVec.ofNat 64 (8 * o)) n
      = (List.range n).map fun j => Value.int ((f (o + j) % 256 : Nat) : Int) := by
  unfold Haxc.wordsAt
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.1 hj
  rw [BitVec.ofNat_add_ofNat, show 8 * o + 8 * j = 8 * (o + j) by ring,
    read64_byteMem f (by omega)]
  simp only [BitVec.toNat_ofNat, Value.int.injEq, Nat.cast_inj]
  have : f (o + j) % 256 < 2 ^ 64 := by omega
  omega

/-- The words of byte list `xs` of length `32`, read as source integers, are `xs`. -/
theorem range_map_getD_eq {xs : List Nat} (hx : xs.length = 32) (hx8 : ∀ x ∈ xs, x < 256)
    (g : Nat → Nat) (hg : ∀ j < 32, g j = xs.getD j 0) :
    (List.range 32).map (fun j => Value.int ((g j % 256 : Nat) : Int))
      = xs.map fun x : Nat => Value.int (x : Int) := by
  apply List.ext_getElem
  · simp [hx]
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, Value.int.injEq, Nat.cast_inj]
    have hj : j < 32 := by simpa using h1
    rw [hg j hj, List.getD_eq_getElem _ _ (by omega)]
    exact Nat.mod_eq_of_lt (hx8 _ (List.getElem_mem _))

/-- A frame below `2 ^ 32` leaves room for the red zone, the return word and the two arrays
    below `2 ^ 64`. -/
theorem frame_fit_of_lt {F : Nat} (h : F < 2 ^ 32) : F + redZone + 520 ≤ 2 ^ 64 := by
  simp only [redZone]
  omega

/-- The parameters of `x25519KAbi` read at `entryState xs ys` the two byte lists. -/
theorem entryState_reads {xs ys : List Nat} (hx : xs.length = 32) (hy : ys.length = 32)
    (hx8 : ∀ x ∈ xs, x < 256) (hy8 : ∀ y ∈ ys, y < 256) :
    x25519KAbi.args.map (·.read (entryState xs ys))
      = [.array (xs.map fun x : Nat => .int (x : Int)),
          .array (ys.map fun y : Nat => .int (y : Int))] := by
  simp only [x25519KAbi, List.map_cons, List.map_nil, Haxc.AbiArg.read, entryState_rdi,
    entryState_rsi, entryState_mem]
  rw [show (0 : BitVec 64) = BitVec.ofNat 64 (8 * 0) from rfl,
    show BitVec.ofNat 64 256 = BitVec.ofNat 64 (8 * 32) from rfl,
    wordsAt_byteMem _ 0 32 (by norm_num), wordsAt_byteMem _ 32 32 (by norm_num)]
  simp only [List.cons.injEq, Value.array.injEq, and_true]
  constructor
  · exact range_map_getD_eq hx hx8 _ fun j hj => by simp [hj]
  · refine range_map_getD_eq hy hy8 _ fun j hj => ?_
    simp only [show ¬ 32 + j < 32 by omega, ite_false, show 32 + j < 64 by omega, ite_true,
      Nat.add_sub_cancel_left]

/-- **The resources of a call of the X25519 byte kernel at two byte lists.** The resources of
    a call hold at `entryState xs ys`, and the layout reads there the two byte lists. -/
theorem x25519KernelAbi_entryAt (hck : x25519KCICheck = true) (xs ys : List Nat)
    (hx : xs.length = 32) (hy : ys.length = 32) (hx8 : ∀ x ∈ xs, x < 256)
    (hy8 : ∀ y ∈ ys, y < 256) :
    ((x25519KernelAbi hck).entryAt (callVarAt (x25519KernelAbi hck) (entryState xs ys) 0)).holds
        (entryState xs ys)
      ∧ (x25519KernelAbi hck).layout.args.map (·.read (entryState xs ys))
        = [.array (xs.map fun x : Nat => .int (x : Int)),
            .array (ys.map fun y : Nat => .int (y : Int))] := by
  have hF : x25519KFrame + redZone + 520 ≤ 2 ^ 64 := frame_fit_of_lt (x25519KFrame_lt hck)
  have hreg := x25519KernelAbi_regions hck
  have hargs := x25519KernelAbi_args hck
  have hfr := x25519KernelAbi_frame hck
  constructor
  · apply entryAt_callVarAt
    · simp only [hargs]
      decide
    · simp only [hargs, x25519KAbi, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq]
      exact ⟨fun k => (show "%rdi" ≠ _ from Haxc.ne_stackArgReg (by decide) k),
        fun k => (show "%rsi" ≠ _ from Haxc.ne_stackArgReg (by decide) k)⟩
    · grind
    · simp only [hreg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro r m (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) i j hij hj <;> simp only [entryState, Disjoint8] <;>
        bv_omega
    · rw [hreg, hfr]
      exact entryState_out hF xs ys
    · rw [hreg]
      exact entryState_ro (x25519KernelAbi_isResRegion hck) xs ys
    · simp [entryState, read64, byteMem]
  · rw [hargs]
    exact entryState_reads hx hy hx8 hy8

end CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519KernelEntry
