/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.Instrument
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Bounded unfoldings of the quantum while loop

The quantum while loop `while M do C` of Ying (*Foundations of Quantum
Programming*, ch. 3) is guarded by a two-outcome instrument `M : QComp d Bool`
(outcome `true`: run the body, outcome `false`: exit) and has body
`C : QComp d Unit`. Writing `T = C ∘ M_true` for one guarded pass through the
body and `S = M_false` for the exit branch, the `n`-th bounded unfolding is

```
W₀ = fail,   W_{n+1} = M; (true ↦ C; W_n, false ↦ return),
```

and its single branch is the partial sum `W_n(ρ) = ∑_{k<n} S(Tᵏ ρ)`.

## Main definitions

* `contMap M C` — the map `T = C ∘ M_true`;
* `exitMap M` — the map `S = M_false`;
* `term M C k` — the `k`-th term `S ∘ Tᵏ` of the loop series;
* `loopStep M C X` — the program `M; (true ↦ C; X, false ↦ return)`;
* `unfold M C n` — the `n`-th bounded unfolding `W_n`.

## Main results

* `contMap_pow_succ_apply` — `T^{n+1} ρ = T (Tⁿ ρ)`;
* `unfold_branch` — `W_n(ρ) = ∑_{k<n} S(Tᵏ ρ)`;
* `sum_range_trace_term_le` — for a PSD `ρ`, the partial sums of the traces
  of the loop series are bounded by `tr ρ`;
* `summable_term` — the loop series `∑ₖ S(Tᵏ ρ)` is summable for every matrix
  `ρ` (for PSD `ρ` by the trace bound, in general because PSD matrices span
  all matrices, `CStarAlgebra.span_nonneg`).
-/

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Classical

noncomputable section

namespace CatCrypt.Quantum.Loop

variable {d : ℕ}

/-! ## The maps of one loop iteration -/

/-- One guarded pass through the body: `T = C ∘ M_true`. -/
def contMap (M : QComp d Bool) (C : QComp d Unit) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  C.branch () ∘ₗ M.branch true

/-- The exit branch of the guard: `S = M_false`. -/
def exitMap (M : QComp d Bool) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  M.branch false

/-- The `k`-th term of the loop series: `S ∘ Tᵏ`, the run that passes the
    body exactly `k` times and then exits. -/
def term (M : QComp d Bool) (C : QComp d Unit) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
  exitMap M ∘ₗ contMap M C ^ k

theorem term_succ_apply (M : QComp d Bool) (C : QComp d Unit) (k : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    term M C (k + 1) ρ = term M C k (contMap M C ρ) := by
  simp only [term, LinearMap.comp_apply, pow_succ, Module.End.mul_apply]

theorem term_zero_apply (M : QComp d Bool) (C : QComp d Unit)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    term M C 0 ρ = exitMap M ρ := by
  simp [term]

/-! ## Positivity and trace bounds -/

/-- A `Unit`-valued instrument does not increase the trace of a PSD input. -/
theorem trace_re_branch_unit_le (C : QComp d Unit) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) : (C.branch () ρ).trace.re ≤ ρ.trace.re := by
  have h := C.branch_stp ρ hρ
  rwa [tsum_fintype, Fintype.sum_unique] at h

/-- The two branches of a `Bool`-valued instrument together do not increase
    the trace of a PSD input. -/
theorem trace_re_branch_bool_le (M : QComp d Bool) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) :
    (M.branch true ρ).trace.re + (M.branch false ρ).trace.re ≤ ρ.trace.re := by
  have h := M.branch_stp ρ hρ
  rw [tsum_fintype, Fintype.sum_bool, Complex.add_re] at h
  exact h

theorem contMap_psd (M : QComp d Bool) (C : QComp d Unit)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (contMap M C ρ).PosSemidef :=
  C.branch_psd () _ (M.branch_psd true ρ hρ)

theorem contMap_pow_psd (M : QComp d Bool) (C : QComp d Unit) (k : ℕ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    ((contMap M C ^ k) ρ).PosSemidef := by
  induction k generalizing ρ with
  | zero => simpa using hρ
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    exact ih (contMap_psd M C hρ)

theorem contMap_pow_succ_apply (M : QComp d Bool) (C : QComp d Unit) (n : ℕ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (contMap M C ^ (n + 1)) ρ = contMap M C ((contMap M C ^ n) ρ) := by
  rw [pow_succ', Module.End.mul_apply]

theorem term_psd (M : QComp d Bool) (C : QComp d Unit) (k : ℕ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (term M C k ρ).PosSemidef :=
  M.branch_psd false _ (contMap_pow_psd M C k hρ)

/-- The traces of the first `n` terms of the loop series sum to at most
    `tr ρ` for a PSD `ρ`. -/
theorem sum_range_trace_term_le (M : QComp d Bool) (C : QComp d Unit) (n : ℕ)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    ∑ k ∈ Finset.range n, (term M C k ρ).trace.re ≤ ρ.trace.re := by
  induction n generalizing ρ with
  | zero => simpa using trace_re_nonneg_of_psd hρ
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp_rw [term_succ_apply, term_zero_apply]
    have h1 := ih (contMap_psd M C hρ)
    have h2 := trace_re_branch_unit_le C (M.branch true ρ) (M.branch_psd true ρ hρ)
    have h3 := trace_re_branch_bool_le M ρ hρ
    simp only [contMap, exitMap, LinearMap.comp_apply] at h1 ⊢
    linarith

/-! ## Summability of the loop series -/

theorem summable_trace_term_of_psd (M : QComp d Bool) (C : QComp d Unit)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    Summable (fun k => (term M C k ρ).trace.re) :=
  summable_of_sum_range_le (fun k => trace_re_nonneg_of_psd (term_psd M C k hρ))
    (fun n => sum_range_trace_term_le M C n hρ)

theorem summable_term_of_psd (M : QComp d Bool) (C : QComp d Unit)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    Summable (fun k => term M C k ρ) :=
  psd_summable_of_trace_summable (fun k => term_psd M C k hρ)
    (summable_trace_term_of_psd M C hρ)

/-- The loop series `∑ₖ S(Tᵏ ρ)` is summable for every matrix `ρ`. -/
theorem summable_term (M : QComp d Bool) (C : QComp d Unit)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Summable (fun k => term M C k ρ) := by
  have hρ : ρ ∈ Submodule.span ℂ {a : Matrix (Fin d) (Fin d) ℂ | 0 ≤ a} := by
    rw [CStarAlgebra.span_nonneg]; exact Submodule.mem_top
  induction hρ using Submodule.span_induction with
  | mem x hx => exact summable_term_of_psd M C (Matrix.nonneg_iff_posSemidef.mp hx)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using hx.add hy
  | smul a x _ hx => simpa only [map_smul] using hx.const_smul a

/-- The trace of the sum of the loop series is at most `tr ρ` for a PSD `ρ`. -/
theorem tsum_trace_term_le (M : QComp d Bool) (C : QComp d Unit)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (∑' k, term M C k ρ).trace.re ≤ ρ.trace.re := by
  rw [trace_tsum (summable_term M C ρ),
    Complex.re_tsum (trace_summable (summable_term M C ρ))]
  exact Real.tsum_le_of_sum_range_le
    (fun k => trace_re_nonneg_of_psd (term_psd M C k hρ))
    (fun n => sum_range_trace_term_le M C n hρ)

/-! ## The bounded unfoldings as programs -/

/-- One unrolling of the loop around a continuation `X`:
    `M; (true ↦ C; X, false ↦ return)`. -/
def loopStep (M : QComp d Bool) (C : QComp d Unit) (X : QComp d Unit) :
    QComp d Unit :=
  QComp.qbind M (fun b => cond b (QComp.qbind C (fun _ => X)) (QComp.qpure ()))

/-- The single branch of `loopStep`: `X(T ρ) + S ρ`. -/
theorem loopStep_branch (M : QComp d Bool) (C : QComp d Unit) (X : QComp d Unit)
    (u : Unit) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (loopStep M C X).branch u ρ = X.branch () (contMap M C ρ) + exitMap M ρ := by
  show (∑' b : Bool, (cond b (QComp.qbind C (fun _ => X)) (QComp.qpure ())).branch u
      (M.branch b ρ)) = _
  rw [tsum_fintype, Fintype.sum_bool]
  show (∑' v : Unit, X.branch u (C.branch v (M.branch true ρ)))
      + (QComp.qpure () : QComp d Unit).branch u (M.branch false ρ) = _
  rw [tsum_fintype, Fintype.sum_unique]
  simp [QComp.qpure, contMap, exitMap]

/-- The `n`-th bounded unfolding `W_n` of `while M do C`:
    `W₀ = fail` and `W_{n+1} = loopStep M C W_n`. -/
def unfold (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) : QComp d Unit :=
  (loopStep M C)^[n] QComp.qfail

theorem unfold_zero (M : QComp d Bool) (C : QComp d Unit) :
    unfold M C 0 = QComp.qfail := rfl

theorem unfold_succ (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) :
    unfold M C (n + 1) = loopStep M C (unfold M C n) :=
  Function.iterate_succ_apply' _ _ _

/-- The branch of the `n`-th unfolding is the `n`-th partial sum of the loop
    series: `W_n(ρ) = ∑_{k<n} S(Tᵏ ρ)`. -/
theorem unfold_branch (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) (u : Unit)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (unfold M C n).branch u ρ = ∑ k ∈ Finset.range n, term M C k ρ := by
  induction n generalizing ρ with
  | zero => simp [unfold_zero, QComp.qfail]
  | succ n ih =>
    rw [unfold_succ, loopStep_branch, ih, Finset.sum_range_succ']
    simp_rw [term_succ_apply, term_zero_apply]

end CatCrypt.Quantum.Loop
