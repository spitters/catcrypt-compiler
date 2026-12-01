/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOdd
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRec

@[expose] public section

set_option autoImplicit false

/-!
# Karatsuba at machine level at every size, for every crossover

`MpnKaratsubaRec.karaRun k` takes the basecase at odd sizes above the crossover. `karaRunA k`
splits them as well: on `n` limbs it is the row driver over the linked `addmul_1` when
`n ≤ max k 3`; at an odd `n = 2m + 1` above the crossover it is the odd step
`MpnKaratsubaOdd.oddRun` over `karaRunA k` on `2m` limbs (the low halves, then two `addmul_1`
rows); at an even `n = 2m` above the crossover it is one Karatsuba level
(`MpnKaratsubaLevelSpec.lvlRun`) whose three sub-products are `karaRunA k` on `m` and
`m + 1` limbs. The crossover `k` is a parameter; no benchmark enters.

## Main results

* `recFrameA`, `recFrameA_ge`: the stack frame of `karaRunA k` on `n` limbs, at least `208`
  bytes.
* `karaRunA_spec`: **for every crossover `k`**, `karaRunA k` meets `ProdSpecF` with the frames
  `recFrameA k`: from every state with a `PLayout`, the `2n` result words are `mulBaseD` of the
  operands, `%rsp` and the callee-saved registers are restored, and every byte outside the frame
  and the result words is kept.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRecAll

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame (RowsRun1)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelSpec
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOdd (oddRun oddRun_spec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRec (ProdSpecAt.mono)

/-- The stack frame of `karaRunA k` on `n` limbs. -/
def recFrameA (k : Nat) (n : Nat) : Nat :=
  if n ≤ max k 3 then 208
  else if n % 2 = 1 then recFrameA k (n - 1)
  else lvlFrame (max (recFrameA k (n / 2)) (recFrameA k (n / 2 + 1))) (n / 2)
termination_by n
decreasing_by all_goals omega

theorem recFrameA_ge (k : Nat) : ∀ n, 208 ≤ recFrameA k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [recFrameA]
    split
    · exact le_rfl
    · split
      · exact ih (n - 1) (by omega)
      · have := ih (n / 2) (by omega)
        simp only [lvlFrame]
        omega

/-- The run of `karaRunA k` on `n` limbs. -/
def recRunA (k : Nat) (n : Nat) (RP UP VP : BitVec 64) (s s' : AState) : Prop :=
  if n ≤ max k 3 then RowsRun1 RP UP VP n n s s'
  else if n % 2 = 1 then
    oddRun (fun RP' UP' VP' n' t t' => if _h' : n' < n then recRunA k n' RP' UP' VP' t t' else False)
      RP UP VP n s s'
  else lvlRun (fun RP' UP' VP' n' t t' => if _h' : n' < n then recRunA k n' RP' UP' VP' t t' else False)
    (max (recFrameA k (n / 2)) (recFrameA k (n / 2 + 1))) RP UP VP n s s'
termination_by n
decreasing_by all_goals omega

/-- **Karatsuba over the linked one-limb kernels at every size, crossover `k`.** -/
def karaRunA (k : Nat) : RunT := fun RP UP VP n s s' => recRunA k n RP UP VP s s'

/-- **Karatsuba at machine level is the basecase product at every size, for every crossover
    `k`.** -/
theorem karaRunA_spec (k : Nat) : ProdSpecF (karaRunA k) (recFrameA k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    set sub : RunT := fun RP' UP' VP' n' t t' =>
      if h' : n' < n then recRunA k n' RP' UP' VP' t t' else False with hsub
    have hsubP : ∀ n', n' < n → ProdSpecAt sub (recFrameA k n') n' := fun n' hn' =>
      ProdSpecAt.mono (fun RP UP VP s s' r => by
        show (if h' : n' < n then recRunA k n' RP UP VP s s' else False)
        rw [dite_eq_left hn']
        exact r) (ih n' hn')
    by_cases hb : n ≤ max k 3
    · have hR : ∀ RP UP VP s s', rowsRun RP UP VP n s s' → karaRunA k RP UP VP n s s' := by
        intro RP UP VP s s' r
        show recRunA k n RP UP VP s s'
        rw [recRunA, ite_eq_left hb]
        exact r
      exact ProdSpecAt.mono hR (rowsRun_specF (recFrameA k) n)
    · by_cases ho : n % 2 = 1
      · set m := n / 2 with hm
        have hn : n = 2 * m + 1 := by omega
        have hF : recFrameA k n = recFrameA k (2 * m) := by
          rw [recFrameA, ite_eq_right hb, ite_eq_left ho]
          congr 1
          omega
        have hR : ∀ RP UP VP s s', oddRun sub RP UP VP n s s' → karaRunA k RP UP VP n s s' := by
          intro RP UP VP s s' r
          show recRunA k n RP UP VP s s'
          rw [recRunA, ite_eq_right hb, ite_eq_left ho]
          exact r
        apply ProdSpecAt.mono hR
        rw [hF, hn]
        exact oddRun_spec sub (recFrameA k (2 * m)) (recFrameA k (2 * m)) m
          (recFrameA_ge k _) le_rfl (hsubP (2 * m) (by omega))
      · set m := n / 2 with hm
        have hn : n = 2 * m := by omega
        have hm2 : 2 ≤ m := by omega
        set G := max (recFrameA k m) (recFrameA k (m + 1)) with hG
        have hF : recFrameA k n = lvlFrame G m := by
          rw [recFrameA, ite_eq_right hb, ite_eq_right ho]
        intro s RP UP VP hL hz
        rw [hF] at hL ⊢
        rw [hn] at hL hz
        obtain ⟨s', r, w, sp, cs, kp⟩ := lvlRun_spec sub (recFrameA k) G m hm2
          (hsubP m (by omega)) (hsubP (m + 1) (by omega))
          (recFrameA_ge k m) (recFrameA_ge k (m + 1)) (le_max_left _ _) (le_max_right _ _) s RP UP
          VP hL hz
        refine ⟨s', ?_, by rw [hn]; exact w, sp, cs, by rw [hn]; exact kp⟩
        show recRunA k n RP UP VP s s'
        rw [recRunA, ite_eq_right hb, ite_eq_right ho]
        rw [← hn] at r
        exact r

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRecAll
