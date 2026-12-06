/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Loop.Total
public import CatCryptCore.ForMathlib.SubmultiplicativeSummable
public import CatCryptCore.ForMathlib.MatrixPolarization

@[expose] public section

set_option autoImplicit false

/-!
# Completeness of ranking functions for the quantum while loop

In finite dimension, a terminating loop `while M do C` has a ranking function:
`f(ρ) = ∑_k tr(T^{k+1} ρ)` with decrease `1`, where `T = C ∘ M_true`. Together
with `qwhileTerminates_of_isRanking`, termination and the existence of a ranking
function are equivalent.

The series converges geometrically. Termination gives `Tⁿ ρ → 0` for PSD `ρ`
(a PSD matrix is bounded entrywise by its trace); every matrix unit is a
combination of four PSD matrices (polarization), so `Tⁿ X → 0` for every `X`.
The sequence `aₙ = ∑_{i,j} ‖Tⁿ E_{ij}‖` bounds `‖Tⁿ X‖ / ‖X‖`, is
submultiplicative and tends to `0`, hence is summable.

## Main results

* `tendsto_contMap_pow_apply_zero` — under termination, `Tⁿ X → 0` for every
  matrix `X`;
* `summable_trace_contMap_pow` — under termination, `∑_k tr(T^{k+1} ρ)`
  converges for every `ρ`;
* `isRanking_of_qwhileTerminates` — a terminating loop has a ranking function;
* `qwhileTerminates_iff_exists_isRanking` — termination is equivalent to the
  existence of a ranking function.
-/

open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise
open Matrix Classical Filter

noncomputable section

namespace CatCrypt.Quantum.Loop

variable {d : ℕ}

/-! ## Termination gives geometric decay -/

/-- Under termination, `Tⁿ X → 0` for every matrix `X`. -/
theorem tendsto_contMap_pow_apply_zero {M : QComp d Bool} {C : QComp d Unit}
    (h : qwhileTerminates M C) (X : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun n => (contMap M C ^ n) X) atTop (𝓝 0) := by
  let S : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) :=
    { carrier := {Y | Tendsto (fun n => (contMap M C ^ n) Y) atTop (𝓝 0)}
      add_mem' := fun {Y Z} hY hZ => by
        simpa [map_add] using hY.add hZ
      zero_mem' := by simp
      smul_mem' := fun c Y hY => by
        simpa [map_smul] using hY.const_smul c }
  have hpsd : ∀ ρ : Matrix (Fin d) (Fin d) ℂ, ρ.PosSemidef → ρ ∈ S := fun ρ hρ =>
    squeeze_zero_norm (fun n => psd_norm_le_trace (contMap_pow_psd M C n hρ)) (h ρ hρ)
  have hvv : ∀ u v : Fin d → ℂ, vecMulVec u (star v) ∈ S := by
    intro u v
    rw [vecMulVec_star_eq_polarization]
    refine S.smul_mem _ (S.sub_mem (S.sub_mem (S.add_mem ?_ (S.smul_mem _ ?_)) ?_)
      (S.smul_mem _ ?_)) <;> exact hpsd _ (posSemidef_vecMulVec_self_star _)
  have hsingle : ∀ i j : Fin d, single i j (1 : ℂ) ∈ S := by
    intro i j
    have := hvv (Pi.single i 1) (Pi.single j 1)
    have hstar : star (Pi.single j (1 : ℂ) : Fin d → ℂ) = Pi.single j 1 := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rwa [hstar, ← single_eq_single_vecMulVec_single] at this
  have hX : X = ∑ i, ∑ j, X i j • single i j (1 : ℂ) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp [smul_single]
  have : X ∈ S := by
    rw [hX]
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hsingle i j)
  exact this

/-- The sequence `aₙ = ∑_{i,j} ‖Tⁿ E_{ij}‖` that bounds the powers of `T`. -/
def contPowBound (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, ‖(contMap M C ^ n) (single i j (1 : ℂ))‖

theorem contPowBound_nonneg (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) :
    0 ≤ contPowBound M C n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- `‖Tⁿ X‖ ≤ ‖X‖ · aₙ`. -/
theorem norm_contMap_pow_apply_le (M : QComp d Bool) (C : QComp d Unit) (n : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖(contMap M C ^ n) X‖ ≤ ‖X‖ * contPowBound M C n :=
  norm_linearMap_apply_le_sum_single _ X

/-- The bound is submultiplicative: `a_{m+n} ≤ a_m · a_n`. -/
theorem contPowBound_add_le (M : QComp d Bool) (C : QComp d Unit) (m n : ℕ) :
    contPowBound M C (m + n) ≤ contPowBound M C m * contPowBound M C n := by
  unfold contPowBound
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pow_add, Module.End.mul_apply, mul_comm]
  exact norm_contMap_pow_apply_le M C m _

/-- Under termination, the bound `aₙ` is summable. -/
theorem summable_contPowBound {M : QComp d Bool} {C : QComp d Unit}
    (h : qwhileTerminates M C) : Summable (contPowBound M C) := by
  refine summable_of_le_mul_of_tendsto_zero (contPowBound_nonneg M C)
    (contPowBound_add_le M C) ?_
  have : Tendsto (contPowBound M C) atTop
      (𝓝 (∑ _i : Fin d, ∑ _j : Fin d, ‖(0 : Matrix (Fin d) (Fin d) ℂ)‖)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_contMap_pow_apply_zero h _).norm
  simpa using this

/-- Under termination, `∑_k tr(T^{k+1} ρ)` converges for every `ρ`. -/
theorem summable_trace_contMap_pow {M : QComp d Bool} {C : QComp d Unit}
    (h : qwhileTerminates M C) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Summable fun k => ((contMap M C ^ (k + 1)) ρ).trace.re := by
  have hs : Summable fun k => (d : ℝ) * (‖ρ‖ * contPowBound M C (k + 1)) :=
    (((summable_nat_add_iff 1).mpr (summable_contPowBound h)).mul_left _).mul_left _
  refine Summable.of_norm_bounded hs fun k => ?_
  calc ‖((contMap M C ^ (k + 1)) ρ).trace.re‖ ≤ ‖((contMap M C ^ (k + 1)) ρ).trace‖ := by
        rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    _ ≤ d * ‖(contMap M C ^ (k + 1)) ρ‖ := norm_trace_le_mul_norm _
    _ ≤ d * (‖ρ‖ * contPowBound M C (k + 1)) :=
        mul_le_mul_of_nonneg_left (norm_contMap_pow_apply_le M C _ ρ) (Nat.cast_nonneg _)

/-! ## The ranking function -/

/-- The ranking function of a terminating loop: the total trace
    `∑_k tr(T^{k+1} ρ)` that passes through the body. -/
def rankingOf (M : QComp d Bool) (C : QComp d Unit) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑' k, ((contMap M C ^ (k + 1)) ρ).trace.re

/-- **Completeness of ranking functions**: in finite dimension, a terminating
    loop has a ranking function with decrease `1`. -/
theorem isRanking_of_qwhileTerminates {M : QComp d Bool} {C : QComp d Unit}
    (h : qwhileTerminates M C) : IsRanking M C (rankingOf M C) 1 where
  pos := one_pos
  nonneg ρ hρ := tsum_nonneg fun k => trace_re_nonneg_of_psd (contMap_pow_psd M C (k + 1) hρ)
  decrease ρ _ := by
    have hsplit := (summable_trace_contMap_pow h ρ).tsum_eq_zero_add
    have hshift : ∀ k, (contMap M C ^ (k + 1 + 1)) ρ = (contMap M C ^ (k + 1)) (contMap M C ρ) :=
      fun k => by rw [pow_succ, Module.End.mul_apply]
    simp only [rankingOf, hshift, zero_add, pow_one] at hsplit ⊢
    linarith

/-- **Termination iff ranking function**: in finite dimension, the loop
    `while M do C` terminates exactly when it has a ranking function. -/
theorem qwhileTerminates_iff_exists_isRanking {M : QComp d Bool} {C : QComp d Unit} :
    qwhileTerminates M C ↔
      ∃ (f : Matrix (Fin d) (Fin d) ℂ → ℝ) (ε : ℝ), IsRanking M C f ε :=
  ⟨fun h => ⟨_, _, isRanking_of_qwhileTerminates h⟩,
    fun ⟨_, _, hf⟩ => qwhileTerminates_of_isRanking hf⟩

end CatCrypt.Quantum.Loop
