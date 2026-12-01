/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaSched
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame

@[expose] public section

set_option autoImplicit false

/-!
# One Karatsuba level as a driver over the linked one-limb kernels

`MpnKaratsubaSched.kara1` is one Karatsuba level (`n = 2m`, `m ≥ 2`) as a schedule of kernel
calls over the denotations. This module runs that schedule on the machine: `KaraRunP Run` is
a sequence of halting runs of the decoded linked objects of the one-limb `add_n`
(`MpnAddU1Shipped.addU1Dec`) and `sub_n` (`MpnSubU1Shipped.subU1Dec`) and of a product run
`Run` that meets `ProdSpecF`, each from an entry state that sets the argument registers, with
the carry limbs of the two half sums stored. `KaraRun1` takes for `Run` the row driver over the
linked `addmul_1` (`MpnMulRowsU1Frame.RowsRun1`). The driver is a state transformer, not
bytes, as `RowsRun1`.

The buffers: the operands `A`, `B` (`2m` words), the half sums `SA`, `SB` (`m + 1` words), the
middle product `Z1` (`3m + 2` words, zero) and the result `R` (`4m + 2` words, zero). The calls:

1. `add_n(SA, A, A + 8m, m)`, the carry stored at `SA[m]`; the same for `SB`;
2. the product `(Z1, SA, SB, m + 1)`: `Z1[0, 2m + 2) = z1`;
3. the product `(R, A, B, m)`: `R[0, 2m) = z0`, with `R[2m, 2m + 2)` still zero;
4. `sub_n(Z1, Z1, R, 2m + 2)` in place: `z1 - z0` (no borrow);
5. the product `(R + 16m, A + 8m, B + 8m, m)`: `R[2m, 4m) = z2`, `R[4m, 4m + 2)` still zero;
6. `sub_n(Z1, Z1, R + 16m, 2m + 2)` in place: `t = z1 - z0 - z2`, `Z1[2m + 2, 3m)` still zero;
7. `add_n(R + 8m, R + 8m, Z1, 3m)` in place.

The zero tails of `R` and `Z1` are the paddings of `kara1`, so no call copies.

## Main results

* `ws_split`, `ws_store`, `ws_store_kept`: the words of a buffer split at a window, and a
  store of one word.
* `halts_det`, `add1_bkeep`, `sub1_bkeep`, `prod_bkeep`, `store_bkeep`: a halting run has one
  final state, and the byte-level keeps of the calls.
* `ProdSpec`, `rowsRun_spec`: a product specification with the `208` frame bytes of the row
  driver over the linked `addmul_1`, which meets it.
* `PLayout`, `ProdSpecF`, `rowsRun_specF`: a product specification with a frame of `F n` bytes
  and two zero words after the result; the row driver meets it for every `F ≥ 208`.
* `clearW`, `clearW_words`, `clearW_keep`, `klayout_of_stack`, `read64_bytes`: for a
  recursion, a zeroing step for scratch, the layout of a level whose scratch lies on the stack
  below the sub-products' frames, and the bytes of a word from the word.
* `KaraRunP`, `KaraRun1`, `KLayout`: the driver of one level and its layout; the theorems about
  them are in `MpnKaratsubaLevel`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (ArgLayout)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (addD subD mulBaseD mulBaseD_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaSched (pad kara1 kara1_eq_mulBaseD kara1_sub_ok)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
  (read64_congr inRange8_toNat wordsOf_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame
  (InWin inWin_toNat kept_gen window_gen am1Fr add1Fr mpn_add_n_u1_window mpn_sub_n_u1_window)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame
  (RowsRun1 RowsLayout1 mpn_mul_rows_u1_correct Keeps1)

/-- The `n` words of the buffer `X` in the memory `mm`. -/
local notation "ws " mm:max X:max n:max => List.map (wordsOf mm X) (List.range n)

/-- `omega` with the named layout facts only (the layout's disjunctions are not in the context). -/
local macro "lay " "[" ts:term,* "]" : tactic => do
  let mut acc ← `(tactic| omega)
  for t in ts.getElems.reverse do
    acc ← `(tactic| (have := $t; $acc))
  return acc

-- The fit facts of the layout and the addresses of the windows, by name.
set_option hygiene false in
local macro "kprep" : tactic => `(tactic| (
  have aFit := hL.aFit; have bFit := hL.bFit; have saFit := hL.saFit; have sbFit := hL.sbFit
  have z1Fit := hL.z1Fit; have rFit := hL.rFit; have frFit := hL.frFit; have g208 := hL.g208
  have eAm := toNat_ix A m (by omega); have eBm := toNat_ix B m (by omega)
  have eRm := toNat_ix R m (by omega); have eR2 := toNat_ix R (2 * m) (by omega)
  have eR4 := toNat_ix R (4 * m) (by omega); have eZt := toNat_ix Z1 (2 * m + 2) (by omega)
  have eR22 := toNat_ix (ix R (BitVec.ofNat 64 (2 * m))) (2 * m) (by omega)
  have lw : ∀ (mm : AMem) (X : BitVec 64) (k : Nat), (ws mm X k).length = k := by simp))

/-! ## 1. Words of buffers -/

theorem ix_zero (X : BitVec 64) : ix X (BitVec.ofNat 64 0) = X := by
  simp [ix]

/-- The words of a buffer split at a window. -/
theorem ws_split (mm : AMem) (X : BitVec 64) (j n : Nat) (h : j + n < 2 ^ 64) :
    (ws mm X (j + n)) = (ws mm X j) ++ (ws mm (ix X (BitVec.ofNat 64 j)) n) := by
  rw [List.range_add, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) rfl ?_
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  simp only [Function.comp]
  exact (wordsOf_ix mm X j i (by omega)).symm

theorem ws_congr {m0 m1 : AMem} {Y : BitVec 64} {k : Nat}
    (h : ∀ i, i < k → wordsOf m1 Y i = wordsOf m0 Y i) : (ws m1 Y k) = (ws m0 Y k) :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem ws_zero {mm : AMem} {Y : BitVec 64} {k : Nat}
    (h : ∀ i, i < k → wordsOf mm Y i = 0) : (ws mm Y k) = List.replicate k 0#64 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact h i (by simpa using h1)

/-- A word of `X` before `n` is kept by a store at `X[n]`. -/
theorem read_store_other (mm : AMem) (X Y v : BitVec 64)
    (hX : X.toNat + 8 ≤ 2 ^ 64) (hY : Y.toNat + 8 ≤ 2 ^ 64)
    (hsep : Y.toNat + 8 ≤ X.toNat ∨ X.toNat + 8 ≤ Y.toNat) :
    read64 (write64 mm X v) Y = read64 mm Y := by
  apply read64_congr
  intro x hx
  apply write64_of_not_inRange
  intro hx'
  have h1 := inRange8_toNat hY hx
  have h2 := inRange8_toNat hX hx'
  omega

/-- **A store of one word** at `X[n]` appends it to the `n` words of `X`. -/
theorem ws_store (mm : AMem) (X v : BitVec 64) (n : Nat) (hfit : X.toNat + 8 * (n + 1) < 2 ^ 64) :
    (ws (write64 mm (ix X (BitVec.ofNat 64 n)) v) X (n + 1)) = (ws mm X n) ++ [v] := by
  rw [List.range_succ, List.map_append, List.map_singleton]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    have ei := toNat_ix X i (by omega)
    have en := toNat_ix X n (by omega)
    exact read_store_other mm _ _ v (by omega) (by omega) (by omega)
  · simp only [wordsOf, read64_write64_same]

/-- **A store of one word** at `X[n]` keeps the words of a disjoint buffer. -/
theorem ws_store_kept (mm : AMem) (X v : BitVec 64) (n : Nat) (Y : BitVec 64) (k : Nat)
    (hX : X.toNat + 8 * (n + 1) < 2 ^ 64) (hY : Y.toNat + 8 * k < 2 ^ 64)
    (hsep : Y.toNat + 8 * k ≤ X.toNat + 8 * n ∨ X.toNat + 8 * (n + 1) ≤ Y.toNat) :
    (ws (write64 mm (ix X (BitVec.ofNat 64 n)) v) Y k) = (ws mm Y k) := by
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  have ei := toNat_ix Y i (by omega)
  have en := toNat_ix X n (by omega)
  exact read_store_other mm _ _ v (by omega) (by omega) (by omega)

/-! ## 2. The driver -/

/-- The entry of a call of `add_n` or `sub_n`: `%rdi`, `%rsi`, `%rdx` the destination and the
    operands, `%rcx` the limb count. -/
def entry3 (s : AState) (D X Y : BitVec 64) (n : Nat) : AState :=
  { s with regs := fun r =>
      if r = "%rdi" then D
      else if r = "%rsi" then X
      else if r = "%rdx" then Y
      else if r = "%rcx" then BitVec.ofNat 64 n
      else s.regs r }

/-- The store of the returned carry limb `%rax` at `P`. -/
def storeAt (s : AState) (P : BitVec 64) : AState :=
  { s with mem := write64 s.mem P (s.regs "%rax") }

@[simp] theorem entry3_rdi (s : AState) (D X Y : BitVec 64) (n : Nat) :
    (entry3 s D X Y n).regs "%rdi" = D := by simp [entry3]
@[simp] theorem entry3_rsi (s : AState) (D X Y : BitVec 64) (n : Nat) :
    (entry3 s D X Y n).regs "%rsi" = X := by simp [entry3]
@[simp] theorem entry3_rdx (s : AState) (D X Y : BitVec 64) (n : Nat) :
    (entry3 s D X Y n).regs "%rdx" = Y := by simp [entry3]
@[simp] theorem entry3_rcx (s : AState) (D X Y : BitVec 64) (n : Nat) :
    (entry3 s D X Y n).regs "%rcx" = BitVec.ofNat 64 n := by simp [entry3]
@[simp] theorem entry3_rsp (s : AState) (D X Y : BitVec 64) (n : Nat) :
    (entry3 s D X Y n).regs "%rsp" = s.regs "%rsp" := by simp [entry3]
@[simp] theorem entry3_mem (s : AState) (D X Y : BitVec 64) (n : Nat) :
    (entry3 s D X Y n).mem = s.mem := rfl
theorem entry3_cs (s : AState) (D X Y : BitVec 64) (n : Nat) (R : String) (hR : R ∈ calleeSavedL) :
    (entry3 s D X Y n).regs R = s.regs R := by
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [entry3]

/-! ## 2a. Byte-level keeps of the calls -/

/-- **A halting run has one final state.** (As `MpnChainFrame.haltsC_det`.) -/
theorem halts_det {prog} {pc : Nat} {s s₁ s₂ : AState} (h₁ : Halts aMachine prog pc s s₁)
    (h₂ : Halts aMachine prog pc s s₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ with
  | ret h =>
    cases h₂ with
    | ret _ => rfl
    | go hs _ => rw [RInstrSemantics.step, h] at hs; cases hs
    | call hc _ _ => rw [h] at hc; cases hc
  | go hs _ ih =>
    cases h₂ with
    | ret h => rw [RInstrSemantics.step, h] at hs; cases hs
    | go hs' hr' =>
      rw [hs] at hs'
      cases hs'
      exact ih hr'
    | call hc _ _ => rw [RInstrSemantics.step, hc] at hs; cases hs
  | call hc _ _ ihc ihr =>
    cases h₂ with
    | ret h => rw [h] at hc; cases hc
    | go hs _ => rw [RInstrSemantics.step, hc] at hs; cases hs
    | call hc' hcc' hr' =>
      rw [hc] at hc'
      cases hc'
      have := ihc hcc'
      subst this
      exact ihr hr'

/-- The `208` bytes below `E`. -/
def InFrT (E x : BitVec 64) : Prop := E.toNat - 208 ≤ x.toNat ∧ x.toNat < E.toNat

/-- The bytes of the `n` words from `X`, as an interval. -/
def InIv (X : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  X.toNat ≤ x.toNat ∧ x.toNat < X.toNat + 8 * n

/-- The bytes of the written buffers of one level: `SA`, `SB` (`m + 1` words), `Z1` (`3m + 2`),
    `R` (`4m`; its two padding words after them are not written). -/
def InBufs (SA SB Z1 R : BitVec 64) (m : Nat) (x : BitVec 64) : Prop :=
  InIv SA (m + 1) x ∨ InIv SB (m + 1) x ∨ InIv Z1 (3 * m + 2) x ∨ InIv R (4 * m) x

/-- **A halting run of the linked `add_n` keeps every byte** outside the frame and the
    destination words. -/
theorem add1_bkeep (e s' : AState) (n : Nat) (hrcx : e.regs "%rcx" = BitVec.ofNat 64 n)
    (hL : ArgLayout 80 (e.regs "%rsp") (e.regs "%rdi") (e.regs "%rsi") (e.regs "%rdx") n)
    (h : Halts aMachine MpnAddU1Shipped.addU1Dec 0 e s') :
    ∀ x, ¬ InFrT (e.regs "%rsp") x → ¬ InIv (e.regs "%rdi") n x → s'.mem x = e.mem x := by
  obtain ⟨s'', hh, -, -, -, -, hK⟩ :=
    (MpnAddU1LinkedCorrect.mpn_add_n_u1_linked_correct).2.2.2 e n hrcx hL
  rw [halts_det h hh]
  intro x h1 h2
  apply hK x
  · intro hf
    have := add1Fr hL.frFit hf
    exact h1 ⟨by omega, this.2⟩
  · intro hw
    exact h2 (inWin_toNat hL.rpFit hw)

/-- **A halting run of the linked `sub_n` keeps every byte** outside the frame and the
    destination words. -/
theorem sub1_bkeep (e s' : AState) (n : Nat) (hrcx : e.regs "%rcx" = BitVec.ofNat 64 n)
    (hL : ArgLayout 80 (e.regs "%rsp") (e.regs "%rdi") (e.regs "%rsi") (e.regs "%rdx") n)
    (h : Halts aMachine MpnSubU1Shipped.subU1Dec 0 e s') :
    ∀ x, ¬ InFrT (e.regs "%rsp") x → ¬ InIv (e.regs "%rdi") n x → s'.mem x = e.mem x := by
  obtain ⟨s'', hh, -, -, -, -, hK⟩ :=
    (MpnSubU1LinkedCorrect.mpn_sub_n_u1_linked_correct).2.2.2 e n hrcx hL
  rw [halts_det h hh]
  intro x h1 h2
  apply hK x
  · intro hf
    have := add1Fr hL.frFit hf
    exact h1 ⟨by omega, this.2⟩
  · intro hw
    exact h2 (inWin_toNat hL.rpFit hw)

/-- The byte-level keep of a product run, from `Keeps1`. -/
theorem prod_bkeep {E RP : BitVec 64} {N : Nat} {m m' : AMem} (hE : 208 ≤ E.toNat)
    (hfit : RP.toNat + 8 * N < 2 ^ 64) (hK : Keeps1 (at' E (-80)) RP N m m') :
    ∀ x, ¬ InFrT E x → ¬ InIv RP N x → m' x = m x := by
  intro x h1 h2
  apply hK x
  · intro hf
    exact h1 (am1Fr hE x hf)
  · intro hw
    exact h2 (inWin_toNat hfit hw)

/-- A store of one word keeps every other byte. -/
theorem store_bkeep (mm : AMem) (P v : BitVec 64) (hP : P.toNat + 8 ≤ 2 ^ 64) :
    ∀ x, ¬ InIv P 1 x → write64 mm P v x = mm x := by
  intro x h
  apply write64_of_not_inRange
  intro hr
  exact h (by have := inRange8_toNat hP hr; simp only [InIv]; omega)

/-- A product run `Run RP UP VP n s s'` (`n × n` limbs into `RP`, from `s` to `s'`). -/
abbrev RunT := BitVec 64 → BitVec 64 → BitVec 64 → Nat → AState → AState → Prop

/-- **The product specification** that the level needs of a product run `Run RP UP VP n`
    (`n × n` limbs): from every state with a layout of the `2n` words of `RP` (zero), the `n`
    words of `UP` and `VP` and the `208` frame bytes below `%rsp`, a run reaches a state whose
    `2n` words of `RP` are `mulBaseD` of the words of `UP` and `VP`, with `%rsp` and the
    callee-saved registers as at the entry and every byte outside the frame and the `2n` words of
    `RP` kept. -/
def ProdSpec (Run : RunT) : Prop :=
  ∀ (s : AState) (n : Nat) (RP UP VP : BitVec 64),
    RowsLayout1 (s.regs "%rsp") RP UP VP n n → (∀ i, i < n + n → wordsOf s.mem RP i = 0) →
    ∃ s', Run RP UP VP n s s'
      ∧ (ws s'.mem RP (n + n)) = mulBaseD (ws s.mem UP n) (ws s.mem VP n)
      ∧ s'.regs "%rsp" = s.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s.regs R)
      ∧ Keeps1 (at' (s.regs "%rsp") (-80)) RP (n + n) s.mem s'.mem

/-- The row driver over the linked one-limb `addmul_1`. -/
def rowsRun : RunT :=
  fun RP UP VP n => RowsRun1 RP UP VP n n

/-- **The row driver meets the product specification** (`mpn_mul_rows_u1_correct`). -/
theorem rowsRun_spec : ProdSpec rowsRun := by
  intro s n RP UP VP hL hz
  obtain ⟨s', r, w, sp, cs, k⟩ := mpn_mul_rows_u1_correct s n n RP UP VP hL hz
  exact ⟨s', r, w, sp, cs, k⟩

/-! ## 5. Building blocks for a recursion -/

/-- The zeroing of the `k` words from `X` (a state transformer, as `storeAt`). -/
def clearW (s : AState) (X : BitVec 64) : Nat → AState
  | 0 => s
  | k + 1 => { clearW s X k with mem := write64 (clearW s X k).mem (ix X (BitVec.ofNat 64 k)) 0#64 }

theorem clearW_regs (s : AState) (X : BitVec 64) : ∀ k, (clearW s X k).regs = s.regs
  | 0 => rfl
  | k + 1 => clearW_regs s X k

/-- **The zeroing keeps every byte outside its words.** -/
theorem clearW_keep (s : AState) (X : BitVec 64) :
    ∀ k, X.toNat + 8 * k < 2 ^ 64 → ∀ x, ¬ InIv X k x → (clearW s X k).mem x = s.mem x
  | 0, _, _, _ => rfl
  | k + 1, hfit, x, hx => by
    have ek := toNat_ix X k (by omega)
    show write64 (clearW s X k).mem _ _ x = _
    rw [store_bkeep _ _ _ (by omega) x (by simp only [InIv] at hx ⊢; omega)]
    exact clearW_keep s X k (by omega) x (by simp only [InIv] at hx ⊢; omega)

/-- **The zeroing writes zero words.** -/
theorem clearW_words (s : AState) (X : BitVec 64) :
    ∀ k, X.toNat + 8 * k < 2 ^ 64 → ∀ i, i < k → wordsOf (clearW s X k).mem X i = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, hfit, i, hi => by
    have ek := toNat_ix X k (by omega)
    have ei := toNat_ix X i (by omega)
    show read64 (write64 (clearW s X k).mem _ _) _ = _
    rcases Nat.lt_or_ge i k with h | h
    · rw [read_store_other _ _ _ _ (by omega) (by omega) (by omega)]
      exact clearW_words s X k (by omega) i h
    · rw [show i = k by omega, read64_write64_same]; rfl

/-- **The layout a framed product run needs**: the `2n + 2` words of `RP`, the `n` words of
    `UP` and `VP` in the address space, `RP` disjoint from `UP` and `VP`, all three off the `F`
    bytes below `E` (`208 ≤ F ≤ E`). -/
structure PLayout (F : Nat) (E RP UP VP : BitVec 64) (n : Nat) : Prop where
  f208 : 208 ≤ F
  frFit : F ≤ E.toNat
  rpFit : RP.toNat + 8 * (2 * n + 2) < 2 ^ 64
  upFit : UP.toNat + 8 * n < 2 ^ 64
  vpFit : VP.toNat + 8 * n < 2 ^ 64
  rpUp : RP.toNat + 8 * (2 * n + 2) ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat
  rpVp : RP.toNat + 8 * (2 * n + 2) ≤ VP.toNat ∨ VP.toNat + 8 * n ≤ RP.toNat
  rpFr : RP.toNat + 8 * (2 * n + 2) ≤ E.toNat - F ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * n ≤ E.toNat - F ∨ E.toNat ≤ UP.toNat
  vpFr : VP.toNat + 8 * n ≤ E.toNat - F ∨ E.toNat ≤ VP.toNat

/-- **A product specification with a frame of `F n` bytes** and two zero words after the
    result, the form a recursion needs: from every state with a `PLayout` of the `2n + 2`
    words of `RP` (zero), the `n` words of `UP` and `VP` and the `F n` bytes below `%rsp`, a run
    reaches a state whose `2n` words of `RP` are `mulBaseD` of the words of `UP` and `VP`, with
    `%rsp` and the callee-saved registers as at the entry and every byte outside the frame and
    the `2n` words of `RP` kept. -/
def ProdSpecAt (Run : RunT) (F n : Nat) : Prop :=
  ∀ (s : AState) (RP UP VP : BitVec 64),
    PLayout F (s.regs "%rsp") RP UP VP n →
    (∀ i, i < 2 * n + 2 → wordsOf s.mem RP i = 0) →
    ∃ s', Run RP UP VP n s s'
      ∧ (ws s'.mem RP (n + n)) = mulBaseD (ws s.mem UP n) (ws s.mem VP n)
      ∧ s'.regs "%rsp" = s.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s.regs R)
      ∧ (∀ x, ¬ ((s.regs "%rsp").toNat - F ≤ x.toNat ∧ x.toNat < (s.regs "%rsp").toNat) →
          ¬ InIv RP (n + n) x → s'.mem x = s.mem x)

/-- The framed specification at every size, with the frame `F n` at size `n`. -/
def ProdSpecF (Run : RunT) (F : Nat → Nat) : Prop := ∀ n, ProdSpecAt Run (F n) n

/-- **The row driver meets the framed specification** at every frame of at least `208` bytes. -/
theorem rowsRun_specF (F : Nat → Nat) : ProdSpecF rowsRun F := by
  intro n s RP UP VP hL hz
  have := hL.f208
  have := hL.frFit
  have := hL.rpFit
  obtain ⟨s', r, w, sp, cs, k⟩ := rowsRun_spec s n RP UP VP
    ⟨by omega, hL.upFit, hL.vpFit, by omega, by have := hL.rpUp; omega, by have := hL.rpVp; omega,
      by have := hL.rpFr; omega, by have := hL.upFr; omega, by have := hL.vpFr; omega⟩
    (fun i hi => hz i (by omega))
  refine ⟨s', r, w, sp, cs, fun x hf hx => prod_bkeep (by omega) (by omega) k x ?_ hx⟩
  intro h
  simp only [InFrT] at h
  omega

/-- A word of a buffer disjoint from an interval and a window is kept by a run that keeps every
    byte outside them. -/
theorem kept_iv {lo up : Nat} {W : BitVec 64} {n : Nat} {m m' : AMem}
    (hK : ∀ x, ¬ (lo ≤ x.toNat ∧ x.toNat < up) → ¬ InIv W n x → m' x = m x)
    {B : BitVec 64} {n' i : Nat} (hi : i < n') (hB : B.toNat + 8 * n' < 2 ^ 64)
    (hBW : B.toNat + 8 * n' ≤ W.toNat ∨ W.toNat + 8 * n ≤ B.toNat)
    (hBF : B.toNat + 8 * n' ≤ lo ∨ up ≤ B.toNat) :
    wordsOf m' B i = wordsOf m B i := by
  apply read64_congr
  intro x hx
  have ei := toNat_ix B i (by omega)
  have hxr := inRange8_toNat (by rw [ei]; omega) hx
  rw [ei] at hxr
  apply hK x
  · intro hf
    omega
  · intro ho
    simp only [InIv] at ho
    omega

/-- The `G` bytes below `E`. -/
def InFrG (G : Nat) (E x : BitVec 64) : Prop := E.toNat - G ≤ x.toNat ∧ x.toNat < E.toNat

/-- **One Karatsuba level over a product run `Run`** and the linked one-limb `add_n` and
    `sub_n` (see the module docstring). -/
def KaraRunP (Run : RunT) (m : Nat) (A B SA SB Z1 R : BitVec 64) (s0 sf : AState) : Prop :=
  ∃ s1 s2 s3 s4 s5 s6 s7 : AState,
    Halts aMachine MpnAddU1Shipped.addU1Dec 0 (entry3 s0 SA A (ix A (BitVec.ofNat 64 m)) m) s1
    ∧ Halts aMachine MpnAddU1Shipped.addU1Dec 0
        (entry3 (storeAt s1 (ix SA (BitVec.ofNat 64 m))) SB B (ix B (BitVec.ofNat 64 m)) m) s2
    ∧ Run Z1 SA SB (m + 1) (storeAt s2 (ix SB (BitVec.ofNat 64 m))) s3
    ∧ Run R A B m s3 s4
    ∧ Halts aMachine MpnSubU1Shipped.subU1Dec 0 (entry3 s4 Z1 Z1 R (2 * m + 2)) s5
    ∧ Run (ix R (BitVec.ofNat 64 (2 * m))) (ix A (BitVec.ofNat 64 m))
        (ix B (BitVec.ofNat 64 m)) m s5 s6
    ∧ Halts aMachine MpnSubU1Shipped.subU1Dec 0
        (entry3 s6 Z1 Z1 (ix R (BitVec.ofNat 64 (2 * m))) (2 * m + 2)) s7
    ∧ Halts aMachine MpnAddU1Shipped.addU1Dec 0
        (entry3 s7 (ix R (BitVec.ofNat 64 m)) (ix R (BitVec.ofNat 64 m)) Z1 (3 * m)) sf

/-- **One Karatsuba level over the linked one-limb kernels**: `KaraRunP` over the row driver. -/
def KaraRun1 (m : Nat) (A B SA SB Z1 R : BitVec 64) (s0 sf : AState) : Prop :=
  KaraRunP rowsRun m A B SA SB Z1 R s0 sf

/-- **A layout of one Karatsuba level.** With the entry stack pointer `E`: the six buffers lie
    in the address space without wrapping, off the `G` frame bytes below `E` (`208 ≤ G`), and every written buffer (`SA`,
    `SB`, `Z1`, `R`) is disjoint from every other buffer (`A` and `B` may overlap). -/
structure KLayout (G : Nat) (E A B SA SB Z1 R : BitVec 64) (m : Nat) : Prop where
  g208 : 208 ≤ G
  aFit : A.toNat + 8 * (2 * m) < 2 ^ 64
  bFit : B.toNat + 8 * (2 * m) < 2 ^ 64
  saFit : SA.toNat + 8 * (m + 1) < 2 ^ 64
  sbFit : SB.toNat + 8 * (m + 1) < 2 ^ 64
  z1Fit : Z1.toNat + 8 * (3 * m + 2) < 2 ^ 64
  rFit : R.toNat + 8 * (4 * m + 2) < 2 ^ 64
  frFit : G ≤ E.toNat
  aFr : A.toNat + 8 * (2 * m) ≤ E.toNat - G ∨ E.toNat ≤ A.toNat
  bFr : B.toNat + 8 * (2 * m) ≤ E.toNat - G ∨ E.toNat ≤ B.toNat
  saFr : SA.toNat + 8 * (m + 1) ≤ E.toNat - G ∨ E.toNat ≤ SA.toNat
  sbFr : SB.toNat + 8 * (m + 1) ≤ E.toNat - G ∨ E.toNat ≤ SB.toNat
  z1Fr : Z1.toNat + 8 * (3 * m + 2) ≤ E.toNat - G ∨ E.toNat ≤ Z1.toNat
  rFr : R.toNat + 8 * (4 * m + 2) ≤ E.toNat - G ∨ E.toNat ≤ R.toNat
  saA : SA.toNat + 8 * (m + 1) ≤ A.toNat ∨ A.toNat + 8 * (2 * m) ≤ SA.toNat
  saB : SA.toNat + 8 * (m + 1) ≤ B.toNat ∨ B.toNat + 8 * (2 * m) ≤ SA.toNat
  saSb : SA.toNat + 8 * (m + 1) ≤ SB.toNat ∨ SB.toNat + 8 * (m + 1) ≤ SA.toNat
  saZ1 : SA.toNat + 8 * (m + 1) ≤ Z1.toNat ∨ Z1.toNat + 8 * (3 * m + 2) ≤ SA.toNat
  saR : SA.toNat + 8 * (m + 1) ≤ R.toNat ∨ R.toNat + 8 * (4 * m + 2) ≤ SA.toNat
  sbA : SB.toNat + 8 * (m + 1) ≤ A.toNat ∨ A.toNat + 8 * (2 * m) ≤ SB.toNat
  sbB : SB.toNat + 8 * (m + 1) ≤ B.toNat ∨ B.toNat + 8 * (2 * m) ≤ SB.toNat
  sbZ1 : SB.toNat + 8 * (m + 1) ≤ Z1.toNat ∨ Z1.toNat + 8 * (3 * m + 2) ≤ SB.toNat
  sbR : SB.toNat + 8 * (m + 1) ≤ R.toNat ∨ R.toNat + 8 * (4 * m + 2) ≤ SB.toNat
  z1A : Z1.toNat + 8 * (3 * m + 2) ≤ A.toNat ∨ A.toNat + 8 * (2 * m) ≤ Z1.toNat
  z1B : Z1.toNat + 8 * (3 * m + 2) ≤ B.toNat ∨ B.toNat + 8 * (2 * m) ≤ Z1.toNat
  z1R : Z1.toNat + 8 * (3 * m + 2) ≤ R.toNat ∨ R.toNat + 8 * (4 * m + 2) ≤ Z1.toNat
  rA : R.toNat + 8 * (4 * m + 2) ≤ A.toNat ∨ A.toNat + 8 * (2 * m) ≤ R.toNat
  rB : R.toNat + 8 * (4 * m + 2) ≤ B.toNat ∨ B.toNat + 8 * (2 * m) ≤ R.toNat

/-- The address `d` bytes below `E`. -/
theorem toNat_sub_ofNat (E : BitVec 64) (d : Nat) (h : d ≤ E.toNat) :
    (E - BitVec.ofNat 64 d).toNat = E.toNat - d := by
  have hE := E.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The layout of a level with its scratch on the stack.** If the result `R`
    (`4m + 2` words) and the operands `A`, `B` (`2m` words) have the `PLayout` of a product
    with the frame `G + 8 (5m + 4)`, then `SA`, `SB`, `Z1` placed directly below the `G` bytes
    under `E` (`SA` at `E - G - 8(m + 1)`, `SB` below it, `Z1` below that) give a `KLayout G`. -/
theorem klayout_of_stack (G m : Nat) (hG : 208 ≤ G) (E A B R : BitVec 64)
    (hL : PLayout (G + 8 * (5 * m + 4)) E R A B (2 * m)) :
    KLayout G E A B (E - BitVec.ofNat 64 (G + 8 * (m + 1)))
      (E - BitVec.ofNat 64 (G + 16 * (m + 1)))
      (E - BitVec.ofNat 64 (G + 8 * (5 * m + 4))) R m := by
  have hF := hL.frFit
  have eSA := toNat_sub_ofNat E (G + 8 * (m + 1)) (by omega)
  have eSB := toNat_sub_ofNat E (G + 16 * (m + 1)) (by omega)
  have eZ1 := toNat_sub_ofNat E (G + 8 * (5 * m + 4)) (by omega)
  have hEl := E.isLt
  have rFit := hL.rpFit
  have aFit := hL.upFit
  have bFit := hL.vpFit
  constructor <;> first
    | omega
    | lay [hL.rpUp]
    | lay [hL.rpVp]
    | lay [hL.rpFr]
    | lay [hL.upFr]
    | lay [hL.vpFr]

/-- **`read64` determines its eight bytes**: equal words give equal bytes (option (a) of the
    padding-word keep of a recursion). -/
theorem read64_bytes {m m' : AMem} {a : BitVec 64} (h : read64 m a = read64 m' a) :
    m a = m' a ∧ m (a + BitVec.ofNat 64 1) = m' (a + BitVec.ofNat 64 1)
    ∧ m (a + BitVec.ofNat 64 2) = m' (a + BitVec.ofNat 64 2)
    ∧ m (a + BitVec.ofNat 64 3) = m' (a + BitVec.ofNat 64 3)
    ∧ m (a + BitVec.ofNat 64 4) = m' (a + BitVec.ofNat 64 4)
    ∧ m (a + BitVec.ofNat 64 5) = m' (a + BitVec.ofNat 64 5)
    ∧ m (a + BitVec.ofNat 64 6) = m' (a + BitVec.ofNat 64 6)
    ∧ m (a + BitVec.ofNat 64 7) = m' (a + BitVec.ofNat 64 7) := by
  have h2 := congrArg BitVec.toNat h
  simp only [read64, BitVec.toNat_ofNat] at h2
  generalize m a = b0, m (a + BitVec.ofNat 64 1) = b1, m (a + BitVec.ofNat 64 2) = b2,
    m (a + BitVec.ofNat 64 3) = b3, m (a + BitVec.ofNat 64 4) = b4,
    m (a + BitVec.ofNat 64 5) = b5, m (a + BitVec.ofNat 64 6) = b6,
    m (a + BitVec.ofNat 64 7) = b7 at h2 ⊢
  generalize m' a = c0, m' (a + BitVec.ofNat 64 1) = c1, m' (a + BitVec.ofNat 64 2) = c2,
    m' (a + BitVec.ofNat 64 3) = c3, m' (a + BitVec.ofNat 64 4) = c4,
    m' (a + BitVec.ofNat 64 5) = c5, m' (a + BitVec.ofNat 64 6) = c6,
    m' (a + BitVec.ofNat 64 7) = c7 at h2 ⊢
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  have := c0.isLt; have := c1.isLt; have := c2.isLt; have := c3.isLt
  have := c4.isLt; have := c5.isLt; have := c6.isLt; have := c7.isLt
  simp only [Nat.reducePow] at *
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> omega

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive
