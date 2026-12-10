/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Loop.Unfold
public import CatCryptCore.Quantum.EffectWP
public import CatCrypt.Quantum.QHLTotal
public import CatCryptCore.ForMathlib.MatrixPosSemidef

@[expose] public section

set_option autoImplicit false

/-!
# The quantum while loop

The loop `while M do C`, for a guard instrument `M : QComp d Bool` (outcome
`true` continues, `false` exits) and a body `C : QComp d Unit`, is the element
of `QComp d Unit` whose branch is the sum of the loop series

```
⟦while M do C⟧(ρ) = ∑ₖ S(Tᵏ ρ),   T = C ∘ M_true,   S = M_false
```

(Ying, *Foundations of Quantum Programming*, Prop. 3.3.1; Selinger 2004). The
bounded unfoldings `unfold M C n` of `Loop/Unfold.lean` are its partial sums,
so the loop is their limit, and it is the least prefixed point of
`loopStep M C` in the Löwner order on `QComp d Unit`. A guard given by
measurement operators is `measureOps`.

## Main definitions

* `qwhile M C` — the loop `while M do C : QComp d Unit`;
* `LoewnerLE X Y` — the Löwner order on `QComp d Unit`: `Y(ρ) - X(ρ)` is PSD
  for every PSD `ρ`;
* `qHoarePartialU P X Q` — partial correctness of `X : QComp d Unit`: the
  probability of `P` on the input is at most the probability of `Q` on the
  output plus the probability of non-termination;
* `qPartial_iff_qHoarePartialU` — `qHoarePartialU` is the triple `qPartial` at a
  constant postcondition.

## Main results

* `tendsto_unfold_branch` — `W_n(ρ) → ⟦while⟧(ρ)` for every `ρ`;
* `loopStep_qwhile` — the fixed-point equation
  `while = M; (true ↦ C; while, false ↦ return)`;
* `unfold_mono`, `unfold_le_qwhile` — the unfoldings increase in the Löwner
  order and are bounded by the loop;
* `qwhile_le_of_prefixed` — the loop is below every prefixed point of
  `loopStep M C`;
* `wpQComp_mono_loewner` — `wpQComp` is monotone in the Löwner order on
  programs;
* `tendsto_wpQComp_unfold` — `wp(W_n, Q) → wp(while, Q)`;
* `wpQComp_unfold_le_qwhile`, `wpQComp_qwhile_le_of_forall` — `wp(while, Q)`
  is the least upper bound of the increasing sequence `wp(W_n, Q)` in the
  Löwner order on effects;
* `qwhile_partial` — the invariant rule for partial correctness: from
  `P ⊑ wpPartial(M, true ↦ R, false ↦ Q)` and `{R} C {P}` (partial),
  `{P} while M do C {Q}` (partial).
-/

open scoped Matrix ComplexOrder MatrixOrder Topology
open Matrix Classical Filter

noncomputable section

namespace CatCrypt.Quantum.Loop

open EffectWP
open QHL (Effect)

variable {d : ℕ}

/-! ## The loop -/

/-- The branch of `while M do C`: `ρ ↦ ∑ₖ S(Tᵏ ρ)`. -/
def whileMap (M : QComp d Bool) (C : QComp d Unit) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun ρ := ∑' k, term M C k ρ
  map_add' ρ σ := by
    simp only [map_add]
    exact (summable_term M C ρ).tsum_add (summable_term M C σ)
  map_smul' c ρ := by
    simp only [map_smul, RingHom.id_apply]
    exact (summable_term M C ρ).tsum_const_smul c

/-- The quantum while loop `while M do C`. -/
def qwhile (M : QComp d Bool) (C : QComp d Unit) : QComp d Unit where
  branch _ := whileMap M C
  branch_psd _ ρ hρ := tsum_posSemidef (fun k => term_psd M C k hρ) (summable_term M C ρ)
  branch_summable _ := (hasSum_fintype _).summable
  branch_stp ρ hρ := by
    rw [tsum_fintype, Fintype.sum_unique]
    exact tsum_trace_term_le M C hρ

theorem qwhile_branch (M : QComp d Bool) (C : QComp d Unit) (u : Unit)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (qwhile M C).branch u ρ = ∑' k, term M C k ρ := rfl

/-- The loop is the limit of its bounded unfoldings. -/
theorem tendsto_unfold_branch (M : QComp d Bool) (C : QComp d Unit) (u : Unit)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun n => (unfold M C n).branch u ρ) atTop
      (𝓝 ((qwhile M C).branch u ρ)) := by
  simp_rw [unfold_branch]
  exact (summable_term M C ρ).hasSum.tendsto_sum_nat

/-- **Fixed-point equation**: `while M do C = M; (true ↦ C; while M do C,
    false ↦ return)`. -/
theorem loopStep_qwhile (M : QComp d Bool) (C : QComp d Unit) :
    loopStep M C (qwhile M C) = qwhile M C := by
  apply QComp.ext_fun
  intro u ρ
  rw [loopStep_branch, qwhile_branch, qwhile_branch,
    (summable_term M C ρ).tsum_eq_zero_add]
  simp_rw [term_succ_apply, term_zero_apply]
  exact add_comm _ _

/-! ## The Löwner order on programs -/

/-- The Löwner order on `QComp d Unit`: `X ⊑ Y` iff `Y(ρ) - X(ρ)` is PSD for
    every PSD `ρ`. -/
def LoewnerLE (X Y : QComp d Unit) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
    (Y.branch () ρ - X.branch () ρ).PosSemidef

/-- The bounded unfoldings increase in the Löwner order. -/
theorem unfold_mono (M : QComp d Bool) (C : QComp d Unit) {m n : ℕ} (h : m ≤ n) :
    LoewnerLE (unfold M C m) (unfold M C n) := by
  intro ρ hρ
  rw [unfold_branch, unfold_branch, ← Finset.sum_range_add_sum_Ico _ h,
    add_sub_cancel_left]
  exact posSemidef_sum _ fun k _ => term_psd M C k hρ

/-- Every bounded unfolding is below the loop. -/
theorem unfold_le_qwhile (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) :
    LoewnerLE (unfold M C n) (qwhile M C) := by
  intro ρ hρ
  rw [unfold_branch, qwhile_branch,
    ← (summable_term M C ρ).sum_add_tsum_nat_add n, add_sub_cancel_left]
  exact tsum_posSemidef (fun k => term_psd M C (k + n) hρ)
    ((summable_term M C ρ).comp_injective (add_left_injective n))

/-- Every prefixed point `loopStep M C X ⊑ X` dominates every bounded
    unfolding. -/
theorem unfold_le_of_prefixed (M : QComp d Bool) (C : QComp d Unit)
    {X : QComp d Unit} (hX : LoewnerLE (loopStep M C X) X) (n : ℕ) :
    LoewnerLE (unfold M C n) X := by
  induction n with
  | zero =>
    intro ρ hρ
    rw [unfold_branch, Finset.sum_range_zero, sub_zero]
    exact X.branch_psd () ρ hρ
  | succ n ih =>
    intro ρ hρ
    have h1 := hX ρ hρ
    have h2 := ih (contMap M C ρ) (contMap_psd M C hρ)
    rw [loopStep_branch] at h1
    rw [unfold_succ, loopStep_branch]
    have heq : X.branch () ρ - ((unfold M C n).branch () (contMap M C ρ) + exitMap M ρ)
        = (X.branch () ρ - (X.branch () (contMap M C ρ) + exitMap M ρ))
          + (X.branch () (contMap M C ρ) - (unfold M C n).branch () (contMap M C ρ)) := by
      abel
    rw [heq]
    exact h1.add h2

/-- **Least prefixed point**: the loop is below every prefixed point of
    `loopStep M C`, in particular below every fixed point. -/
theorem qwhile_le_of_prefixed (M : QComp d Bool) (C : QComp d Unit)
    {X : QComp d Unit} (hX : LoewnerLE (loopStep M C X) X) :
    LoewnerLE (qwhile M C) X := by
  intro ρ hρ
  have hlim : Tendsto (fun n => X.branch () ρ - (unfold M C n).branch () ρ) atTop
      (𝓝 (X.branch () ρ - (qwhile M C).branch () ρ)) :=
    tendsto_const_nhds.sub (tendsto_unfold_branch M C () ρ)
  exact isClosed_posSemidef.mem_of_tendsto hlim
    (Eventually.of_forall fun n => unfold_le_of_prefixed M C hX n ρ hρ)

/-! ## Weakest preconditions of the loop -/

/-- `wpQComp` is monotone in the Löwner order on programs. -/
theorem wpQComp_mono_loewner {X Y : QComp d Unit} (h : LoewnerLE X Y)
    (Q : Unit → Effect d) : wpQComp X Q ≤ wpQComp Y Q := by
  show ((wpQComp Y Q).val - (wpQComp X Q).val).PosSemidef
  refine posSemidef_of_trace_mul_psd_nonneg
    ((wpQComp Y Q).psd.isHermitian.sub (wpQComp X Q).psd.isHermitian) fun B hB => ?_
  rw [sub_mul, trace_sub, wpQComp_adequacy, wpQComp_adequacy, Fintype.sum_unique,
    Fintype.sum_unique, ← trace_sub, ← mul_sub]
  exact trace_psd_mul_psd_nonneg _ _ (Q default).psd (h B hB)

/-- An entry of `wp(X, Q)` is the expectation of `Q` on the output of `X`
    from a matrix unit. -/
theorem wpQComp_val_apply (X : QComp d Unit) (Q : Unit → Effect d)
    (i j : Fin d) :
    (wpQComp X Q).val i j = ((Q ()).val * X.branch () (matUnit j i)).trace := by
  rw [← trace_mul_matUnit (wpQComp X Q).val i j, wpQComp_adequacy, Fintype.sum_unique]

/-- The weakest preconditions of the bounded unfoldings increase. -/
theorem wpQComp_unfold_mono (M : QComp d Bool) (C : QComp d Unit)
    (Q : Unit → Effect d) {m n : ℕ} (h : m ≤ n) :
    wpQComp (unfold M C m) Q ≤ wpQComp (unfold M C n) Q :=
  wpQComp_mono_loewner (unfold_mono M C h) Q

/-- The weakest precondition of every bounded unfolding is below that of the
    loop. -/
theorem wpQComp_unfold_le_qwhile (M : QComp d Bool) (C : QComp d Unit)
    (Q : Unit → Effect d) (n : ℕ) :
    wpQComp (unfold M C n) Q ≤ wpQComp (qwhile M C) Q :=
  wpQComp_mono_loewner (unfold_le_qwhile M C n) Q

/-- `wp(while M do C, Q)` is the limit of `wp(W_n, Q)`. -/
theorem tendsto_wpQComp_unfold (M : QComp d Bool) (C : QComp d Unit)
    (Q : Unit → Effect d) :
    Tendsto (fun n => (wpQComp (unfold M C n) Q).val) atTop
      (𝓝 (wpQComp (qwhile M C) Q).val) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  simp only [wpQComp_val_apply]
  exact ((continuous_const.mul continuous_id).matrix_trace.tendsto _).comp
    (tendsto_unfold_branch M C () (matUnit j i))

/-- `wp(while M do C, Q)` is below every upper bound of the `wp(W_n, Q)`; with
    `wpQComp_unfold_le_qwhile` it is their least upper bound in the Löwner
    order. -/
theorem wpQComp_qwhile_le_of_forall (M : QComp d Bool) (C : QComp d Unit)
    (Q : Unit → Effect d) {E : Effect d}
    (h : ∀ n, wpQComp (unfold M C n) Q ≤ E) :
    wpQComp (qwhile M C) Q ≤ E := by
  show (E.val - (wpQComp (qwhile M C) Q).val).PosSemidef
  have hlim : Tendsto (fun n => E.val - (wpQComp (unfold M C n) Q).val) atTop
      (𝓝 (E.val - (wpQComp (qwhile M C) Q).val)) :=
    tendsto_const_nhds.sub (tendsto_wpQComp_unfold M C Q)
  exact isClosed_posSemidef.mem_of_tendsto hlim (Eventually.of_forall h)

/-- **Adequacy** for the loop: the pairing of `wp(W_n, Q)` with a state tends
    to the expectation of `Q` on the loop's output. -/
theorem tendsto_wpQComp_unfold_trace (M : QComp d Bool) (C : QComp d Unit)
    (Q : Unit → Effect d) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun n => ((wpQComp (unfold M C n) Q).val * ρ).trace) atTop
      (𝓝 ((Q ()).val * (qwhile M C).branch () ρ).trace) := by
  simp only [wpQComp_adequacy, Fintype.sum_unique]
  exact ((continuous_const.mul continuous_id).matrix_trace.tendsto _).comp
    (tendsto_unfold_branch M C () ρ)

/-! ## The invariant rule for partial correctness -/

/-- Partial correctness of a `Unit`-valued program: for every PSD `ρ`, the
    probability of `P` on `ρ` is at most the probability of `Q` on the output
    plus the trace lost to non-termination. -/
def qHoarePartialU (P : Effect d) (X : QComp d Unit) (Q : Effect d) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
    (P.val * ρ).trace.re ≤
      (Q.val * X.branch () ρ).trace.re + (ρ.trace.re - (X.branch () ρ).trace.re)

/-- The partial-correctness triple of a `Unit`-valued instrument at a constant
    postcondition is `qHoarePartialU`. -/
theorem qPartial_iff_qHoarePartialU {d : ℕ} {P Q : Effect d} {C : QComp d Unit} :
    QHLTotal.qPartial P C (fun _ => Q) ↔ qHoarePartialU P C Q := by
  refine forall₂_congr fun ρ _ => ?_
  rw [tsum_fintype, tsum_fintype, Fintype.sum_unique, Fintype.sum_unique]

/-- Löwner monotonicity of the pairing with a PSD matrix. -/
theorem trace_re_mul_le_of_loewner {A B ρ : Matrix (Fin d) (Fin d) ℂ}
    (hAB : (B - A).PosSemidef) (hρ : ρ.PosSemidef) :
    (A * ρ).trace.re ≤ (B * ρ).trace.re := by
  have h := (Complex.nonneg_iff.mp (trace_psd_mul_psd_nonneg (B - A) ρ hAB hρ)).1
  rw [sub_mul, trace_sub, Complex.sub_re] at h
  linarith

/-- The pairing of an effect with a PSD matrix lies between `0` and the
    trace. -/
theorem trace_re_effect_mul_mem (P : Effect d) {σ : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosSemidef) :
    0 ≤ (P.val * σ).trace.re ∧ (P.val * σ).trace.re ≤ σ.trace.re := by
  constructor
  · have h := trace_re_mul_le_of_loewner (A := 0) (B := P.val) (by simpa using P.psd) hσ
    simpa using h
  · have h := trace_re_mul_le_of_loewner P.le_one hσ
    rwa [one_mul] at h

/-- The guard hypothesis of the invariant rule, paired with a state. -/
theorem trace_re_guard_le (M : QComp d Bool) {P Q R : Effect d}
    (hguard : P ≤ wpQCompPartial M (fun b => cond b R Q))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (P.val * ρ).trace.re ≤ (Q.val * exitMap M ρ).trace.re
      + (R.val * M.branch true ρ).trace.re
      + (ρ.trace.re - (M.branch true ρ).trace.re - (exitMap M ρ).trace.re) := by
  have h := trace_re_mul_le_of_loewner hguard hρ
  rw [wpQCompPartial_adequacy, Fintype.sum_bool, Fintype.sum_bool] at h
  simp only [Bool.cond_true, Bool.cond_false, Complex.add_re, Complex.sub_re] at h
  simp only [exitMap]
  linarith

/-- The invariant rule holds for every bounded unfolding. -/
theorem unfold_partial (M : QComp d Bool) (C : QComp d Unit) {P Q R : Effect d}
    (hguard : P ≤ wpQCompPartial M (fun b => cond b R Q))
    (hbody : qHoarePartialU R C P) (n : ℕ) :
    qHoarePartialU P (unfold M C n) Q := by
  induction n with
  | zero =>
    intro ρ hρ
    rw [unfold_branch, Finset.sum_range_zero, mul_zero, trace_zero, Complex.zero_re,
      sub_zero, zero_add]
    have h := trace_re_mul_le_of_loewner P.le_one hρ
    rwa [one_mul] at h
  | succ n ih =>
    intro ρ hρ
    have h1 := trace_re_guard_le M hguard hρ
    have h2 := hbody (M.branch true ρ) (M.branch_psd true ρ hρ)
    have h3 := ih (contMap M C ρ) (contMap_psd M C hρ)
    rw [unfold_succ, loopStep_branch, mul_add, trace_add, trace_add, Complex.add_re,
      Complex.add_re]
    simp only [contMap, LinearMap.comp_apply] at h2 h3 ⊢
    linarith

/-- **Invariant rule for partial correctness** (Ying, ch. 4): if
    `P ⊑ wpPartial(M, true ↦ R, false ↦ Q)` and `{R} C {P}` holds partially,
    then `{P} while M do C {Q}` holds partially. -/
theorem qwhile_partial (M : QComp d Bool) (C : QComp d Unit) {P Q R : Effect d}
    (hguard : P ≤ wpQCompPartial M (fun b => cond b R Q))
    (hbody : qHoarePartialU R C P) :
    qHoarePartialU P (qwhile M C) Q := by
  intro ρ hρ
  have hcont : Continuous fun W : Matrix (Fin d) (Fin d) ℂ =>
      (Q.val * W).trace.re + (ρ.trace.re - W.trace.re) :=
    (Complex.continuous_re.comp (continuous_const.mul continuous_id).matrix_trace).add
      (continuous_const.sub (Complex.continuous_re.comp continuous_id.matrix_trace))
  exact ge_of_tendsto' ((hcont.tendsto _).comp (tendsto_unfold_branch M C () ρ))
    (fun n => unfold_partial M C hguard hbody n ρ hρ)

end CatCrypt.Quantum.Loop
