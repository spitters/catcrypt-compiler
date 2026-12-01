/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelSpec

@[expose] public section

set_option autoImplicit false

/-!
# Karatsuba at machine level, for every crossover

`karaRun k` is a product run over the linked one-limb kernels: on `n` limbs it is the row
driver over the linked `addmul_1` when `n ≤ max k 3` or `n` is odd, and otherwise one level
(`MpnKaratsubaLevelSpec.lvlRun`) whose three sub-products are `karaRun k` on `n / 2` and
`n / 2 + 1` limbs, with its scratch on the stack below their frames. The crossover `k` is a
parameter; no benchmark enters. Odd sizes above the crossover take the basecase (the level
splits equal halves).

## Main results

* `recFrame`, `recFrame_ge`: the stack frame of `karaRun k` on `n` limbs, at least `208` bytes.
* `ProdSpecAt.mono`: the specification at one size transfers along runs that imply each other
  at that size.
* `karaRun_spec`: **for every crossover `k`**, `karaRun k` meets `ProdSpecF` with the frames
  `recFrame k`: from every state with a `PLayout`, the `2n` result words are `mulBaseD` of the
  operands, `%rsp` and the callee-saved registers are restored, and every byte outside the frame
  and the result words is kept.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRec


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


open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelSpec

/-- The stack frame of `karaRun k` on `n` limbs. -/
def recFrame (k : Nat) (n : Nat) : Nat :=
  if h : n ≤ max k 3 ∨ n % 2 = 1 then 208
  else lvlFrame (max (recFrame k (n / 2)) (recFrame k (n / 2 + 1))) (n / 2)
termination_by n
decreasing_by all_goals omega

theorem recFrame_ge (k : Nat) : ∀ n, 208 ≤ recFrame k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [recFrame]
    split
    · exact le_rfl
    · rename_i h
      have := ih (n / 2) (by omega)
      simp only [lvlFrame]
      omega

/-- The run of `karaRun k` on `n` limbs. -/
def recRunN (k : Nat) (n : Nat) (RP UP VP : BitVec 64) (s s' : AState) : Prop :=
  if h : n ≤ max k 3 ∨ n % 2 = 1 then RowsRun1 RP UP VP n n s s'
  else lvlRun (fun RP' UP' VP' n' t t' => if _h' : n' < n then recRunN k n' RP' UP' VP' t t' else False)
    (max (recFrame k (n / 2)) (recFrame k (n / 2 + 1))) RP UP VP n s s'
termination_by n
decreasing_by omega

/-- **Karatsuba over the linked one-limb kernels, crossover `k`.** -/
def karaRun (k : Nat) : RunT := fun RP UP VP n s s' => recRunN k n RP UP VP s s'

/-- The specification at one size transfers along runs that imply each other at that size. -/
theorem ProdSpecAt.mono {R1 R2 : RunT} {F n : Nat}
    (h : ∀ RP UP VP s s', R1 RP UP VP n s s' → R2 RP UP VP n s s') (h1 : ProdSpecAt R1 F n) :
    ProdSpecAt R2 F n := by
  intro s RP UP VP hL hz
  obtain ⟨s', r, rest⟩ := h1 s RP UP VP hL hz
  exact ⟨s', h _ _ _ _ _ r, rest⟩

/-- **Karatsuba at machine level is the basecase product, for every crossover `k`.** -/
theorem karaRun_spec (k : Nat) : ProdSpecF (karaRun k) (recFrame k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hb : n ≤ max k 3 ∨ n % 2 = 1
    · have hR : ∀ RP UP VP s s', rowsRun RP UP VP n s s' → karaRun k RP UP VP n s s' := by
        intro RP UP VP s s' r
        show recRunN k n RP UP VP s s'
        rw [recRunN, dite_eq_left hb]
        exact r
      exact ProdSpecAt.mono hR (rowsRun_specF (recFrame k) n)
    · set m := n / 2 with hm
      have hn : n = 2 * m := by omega
      have hm2 : 2 ≤ m := by omega
      set G := max (recFrame k m) (recFrame k (m + 1)) with hG
      set sub : RunT := fun RP' UP' VP' n' t t' =>
        if h' : n' < n then recRunN k n' RP' UP' VP' t t' else False with hsub
      have hPm : ProdSpecAt sub (recFrame k m) m :=
        ProdSpecAt.mono (fun RP UP VP s s' r => by
          show (if h' : m < n then recRunN k m RP UP VP s s' else False)
          rw [dite_eq_left (by omega)]
          exact r) (ih m (by omega))
      have hPm1 : ProdSpecAt sub (recFrame k (m + 1)) (m + 1) :=
        ProdSpecAt.mono (fun RP UP VP s s' r => by
          show (if h' : m + 1 < n then recRunN k (m + 1) RP UP VP s s' else False)
          rw [dite_eq_left (by omega)]
          exact r) (ih (m + 1) (by omega))
      have hF : recFrame k n = lvlFrame G m := by
        rw [recFrame, dite_eq_right hb]
      intro s RP UP VP hL hz
      rw [hF] at hL ⊢
      rw [hn] at hL hz
      obtain ⟨s', r, w, sp, cs, kp⟩ := lvlRun_spec sub (recFrame k) G m hm2 hPm hPm1
        (recFrame_ge k m) (recFrame_ge k (m + 1)) (le_max_left _ _) (le_max_right _ _) s RP UP VP
        hL hz
      refine ⟨s', ?_, by rw [hn]; exact w, sp, cs, by rw [hn]; exact kp⟩
      show recRunN k n RP UP VP s s'
      rw [recRunN, dite_eq_right hb]
      rw [← hn] at r
      exact r

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRec
