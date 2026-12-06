/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Loop.While
public import CatCrypt.Quantum.QHLTotal

@[expose] public section

set_option autoImplicit false

/-!
# Total correctness of the quantum while loop

The rule for total correctness of `while M do C` (Ying, *Foundations of
Quantum Programming*, §4.2): an invariant `P` that the guard and the body
preserve in the total (weakest-precondition) sense, together with termination
of the loop, gives the total-correctness triple `{P} while M do C {Q}`.

Termination is the hypothesis `qwhileTerminates M C`: for every PSD input `ρ`,
the trace `tr(Tⁿ ρ)` of the state still inside the loop after `n` guarded
passes through the body tends to `0`, where `T = C ∘ M_true`. A ranking
function establishes it: a function `f`, nonnegative on PSD matrices, with
`f(T ρ) + ε · tr(T ρ) ≤ f(ρ)` for some `ε > 0`.

## Main definitions

* `qwhileTerminates M C` — the probability of remaining in the loop after `n`
  iterations tends to `0` on every input;
* `IsRanking M C f ε` — `f` is a ranking function for the loop with
  decrease `ε`.

## Main results

* `qwhile_total_unfold` — the invariant inequality after `n` iterations:
  `tr(P ρ) ≤ tr(Q W_n(ρ)) + tr(P Tⁿ ρ)`;
* `qwhile_total` — the total-correctness rule for the loop: from
  `P ⪯ wp(M, true ↦ R, false ↦ Q)`, `{R} C {P}` (total) and termination,
  `{P} while M do C {Q}` (total);
* `qwhileTerminates_of_isRanking` — a ranking function gives termination;
* `qwhile_total_of_isRanking` — the rule with a ranking function in place of
  the termination hypothesis.
-/

open scoped Matrix ComplexOrder MatrixOrder Topology
open Matrix Classical Filter

noncomputable section

namespace CatCrypt.Quantum.Loop

open EffectWP QHLTotal
open QHL (Effect)

variable {d : ℕ}

/-! ## Termination -/

/-- The loop `while M do C` terminates: for every PSD input `ρ`, the trace of
    `Tⁿ ρ`, the unnormalised state after `n` guarded passes through the body,
    tends to `0`. -/
def qwhileTerminates (M : QComp d Bool) (C : QComp d Unit) : Prop :=
  ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
    Tendsto (fun n => ((contMap M C ^ n) ρ).trace.re) atTop (𝓝 0)

/-- `f` is a ranking function for `while M do C` with decrease `ε`: `f` is
    nonnegative on PSD matrices and one guarded pass through the body lowers
    it by at least `ε` times the trace remaining in the loop. -/
structure IsRanking (M : QComp d Bool) (C : QComp d Unit)
    (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (ε : ℝ) : Prop where
  pos : 0 < ε
  nonneg : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef → 0 ≤ f ρ
  decrease : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef →
    f (contMap M C ρ) + ε * (contMap M C ρ).trace.re ≤ f ρ

/-- A ranking function bounds the total trace that passes through the body:
    `ε · ∑_{k<n} tr(T^{k+1} ρ) ≤ f(ρ)`. -/
theorem IsRanking.sum_range_trace_le {M : QComp d Bool} {C : QComp d Unit}
    {f : Matrix (Fin d) (Fin d) ℂ → ℝ} {ε : ℝ} (hf : IsRanking M C f ε)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) (n : ℕ) :
    ε * ∑ k ∈ Finset.range n, ((contMap M C ^ (k + 1)) ρ).trace.re
      + f ((contMap M C ^ n) ρ) ≤ f ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hf.decrease _ (contMap_pow_psd M C n hρ)
    rw [Finset.sum_range_succ, contMap_pow_succ_apply]
    rw [← contMap_pow_succ_apply] at h ⊢
    linarith

/-- **Ranking functions give termination**: a loop with a ranking function
    terminates. -/
theorem qwhileTerminates_of_isRanking {M : QComp d Bool} {C : QComp d Unit}
    {f : Matrix (Fin d) (Fin d) ℂ → ℝ} {ε : ℝ} (hf : IsRanking M C f ε) :
    qwhileTerminates M C := by
  intro ρ hρ
  have hsum : Summable fun k => ((contMap M C ^ (k + 1)) ρ).trace.re := by
    refine summable_of_sum_range_le (c := f ρ / ε)
      (fun k => trace_re_nonneg_of_psd (contMap_pow_psd M C (k + 1) hρ)) fun n => ?_
    rw [le_div_iff₀ hf.pos, mul_comm]
    have h := hf.sum_range_trace_le hρ n
    have h0 := hf.nonneg _ (contMap_pow_psd M C n hρ)
    linarith
  exact (tendsto_add_atTop_iff_nat 1).mp hsum.tendsto_atTop_zero

/-! ## The total-correctness rule -/

/-- One iteration of the invariant: the guard and the body give
    `tr(P ρ) ≤ tr(Q S ρ) + tr(P T ρ)`. -/
theorem trace_re_step_total (M : QComp d Bool) (C : QComp d Unit) {P Q R : Effect d}
    (hguard : P ≤ wpQComp M (fun b => cond b R Q))
    (hbody : qTotal R C (fun _ => P))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (P.val * ρ).trace.re ≤
      (Q.val * exitMap M ρ).trace.re + (P.val * contMap M C ρ).trace.re := by
  have h1 := effect_le_iff_trace_re.mp hguard ρ hρ
  rw [wpQComp_adequacy, Fintype.sum_bool] at h1
  simp only [Bool.cond_true, Bool.cond_false, Complex.add_re] at h1
  have h2 := hbody (M.branch true ρ) (M.branch_psd true ρ hρ)
  rw [tsum_fintype, Fintype.sum_unique] at h2
  simp only [exitMap, contMap, LinearMap.comp_apply]
  linarith

/-- The invariant after `n` iterations:
    `tr(P ρ) ≤ tr(Q W_n(ρ)) + tr(P Tⁿ ρ)`. -/
theorem qwhile_total_unfold (M : QComp d Bool) (C : QComp d Unit) {P Q R : Effect d}
    (hguard : P ≤ wpQComp M (fun b => cond b R Q))
    (hbody : qTotal R C (fun _ => P)) (n : ℕ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (P.val * ρ).trace.re ≤
      (Q.val * (unfold M C n).branch () ρ).trace.re
        + (P.val * (contMap M C ^ n) ρ).trace.re := by
  induction n generalizing ρ with
  | zero =>
    rw [unfold_branch, Finset.sum_range_zero, mul_zero, trace_zero, Complex.zero_re,
      zero_add, pow_zero, Module.End.one_apply]
  | succ n ih =>
    have h1 := trace_re_step_total M C hguard hbody hρ
    have h2 := ih (contMap_psd M C hρ)
    rw [unfold_succ, loopStep_branch, mul_add, trace_add, Complex.add_re, pow_succ,
      Module.End.mul_apply]
    linarith

/-- **Total-correctness rule for the while loop** (Ying, *Foundations of
    Quantum Programming*, §4.2): if `P ⪯ wp(M, true ↦ R, false ↦ Q)`,
    `{R} C {P}` holds totally and the loop terminates, then
    `{P} while M do C {Q}` holds totally. -/
theorem qwhile_total (M : QComp d Bool) (C : QComp d Unit) {P Q R : Effect d}
    (hguard : P ≤ wpQComp M (fun b => cond b R Q))
    (hbody : qTotal R C (fun _ => P)) (hterm : qwhileTerminates M C) :
    qTotal P (qwhile M C) (fun _ => Q) := by
  intro ρ hρ
  rw [tsum_fintype, Fintype.sum_unique]
  have hQ : Tendsto (fun n => (Q.val * (unfold M C n).branch () ρ).trace.re) atTop
      (𝓝 (Q.val * (qwhile M C).branch default ρ).trace.re) :=
    ((Complex.continuous_re.comp (continuous_const.mul continuous_id).matrix_trace).tendsto
      _).comp (tendsto_unfold_branch M C () ρ)
  have hP : Tendsto (fun n => (P.val * (contMap M C ^ n) ρ).trace.re) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hterm ρ hρ)
      (fun n => (trace_re_effect_mul_mem P (contMap_pow_psd M C n hρ)).1)
      (fun n => (trace_re_effect_mul_mem P (contMap_pow_psd M C n hρ)).2)
  have hlim := hQ.add hP
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun n => qwhile_total_unfold M C hguard hbody n hρ

/-- The total-correctness rule with a ranking function as the termination
    argument. -/
theorem qwhile_total_of_isRanking (M : QComp d Bool) (C : QComp d Unit)
    {P Q R : Effect d} {f : Matrix (Fin d) (Fin d) ℂ → ℝ} {ε : ℝ}
    (hguard : P ≤ wpQComp M (fun b => cond b R Q))
    (hbody : qTotal R C (fun _ => P)) (hf : IsRanking M C f ε) :
    qTotal P (qwhile M C) (fun _ => Q) :=
  qwhile_total M C hguard hbody (qwhileTerminates_of_isRanking hf)

end CatCrypt.Quantum.Loop
