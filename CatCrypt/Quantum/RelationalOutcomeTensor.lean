/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.RelationalOutcomeRules
public import CatCrypt.Quantum.TensorRule
public import CatCryptCore.Quantum.ClassicalEmbed
import Mathlib.Tactic.Linter.Style

/-!
# Tensor and sampling rules of the outcome-relational judgement

Two rules of `qRHoareOut` that combine outcomes of different programs. The tensor rule runs
two pairs of programs side by side on independent inputs: the outcome pairs of the tensored
instruments are coupled along the tensor of the two outcome relations, with witnesses the
middle-swapped Kronecker products of the witnesses of the factors. The sampling rule relates
a classical sample on the left to a measurement on the right (Unruh's `rnd` rule with a
coupling of the outcome laws): when the measurement outcome on every coupled input is
independent of the left system and has law `ν`, any coupling `π` of the sampled law with `ν`
gives the witnesses `(π a b / ν b) · (1 ⊗ M b) σ (1 ⊗ M b)ᴴ`.

## Main results

* `qRHoareOut_tensor` — independent pairs of programs on product inputs.
* `qRHoareOut_sample_measure` — a classical sample against a measurement.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.RelationalOutcome

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.PartialTrace CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.TensorRule CatCrypt.Quantum.RelationalRules CatCrypt.Prob

variable {d₁ d₂ e₁ e₂ : ℕ} {α β γ δ : Type}

/-! ## Independent pairs of programs -/

/-- **Tensor rule.** Two judgements on independent coupled inputs give, for the tensored
    instruments on the product inputs, witnesses for every pair of joint outcomes supported in
    the tensor of the two outcome relations, with the branch outputs of the tensored
    instruments as marginals. -/
@[deprecated "qRHoareOut_tensor_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qRHoareOut_tensor [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {P : Proj (d₁ * d₂)} {P' : Proj (e₁ * e₂)}
    {Q : α → β → Proj (d₁ * d₂)} {Q' : γ → δ → Proj (e₁ * e₂)}
    {C₁ : QComp d₁ α} {C₂ : QComp d₂ β} {D₁ : QComp e₁ γ} {D₂ : QComp e₂ δ}
    (hC₁ : ∀ a, IsCPMap (C₁.branch a)) (hC₂ : ∀ b, IsCPMap (C₂.branch b))
    (hD₁ : ∀ c, IsCPMap (D₁.branch c)) (hD₂ : ∀ e, IsCPMap (D₂.branch e))
    (hC : qRHoareOut P C₁ C₂ Q) (hD : qRHoareOut P' D₁ D₂ Q')
    {ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    {τ₁ : Matrix (Fin e₁) (Fin e₁) ℂ} {τ₂ : Matrix (Fin e₂) (Fin e₂) ℂ}
    (hρ : QCoupling P ρ₁ ρ₂) (hτ : QCoupling P' τ₁ τ₂) :
    ∃ σ : α × γ → β × δ → Matrix (Fin ((d₁ * e₁) * (d₂ * e₂))) (Fin ((d₁ * e₁) * (d₂ * e₂))) ℂ,
      (∀ x y, (σ x y).PosSemidef ∧ SuppLE (σ x y) (tensorProj (Q x.1 y.1) (Q' x.2 y.2))) ∧
      (∀ x, ∑ y, partialTrace₂ (σ x y) = (C₁.tensor D₁ hC₁ hD₁).branch x (ρ₁ ⊗ₖ τ₁)) ∧
      (∀ y, ∑ x, partialTrace₁ (σ x y) = (C₂.tensor D₂ hC₂ hD₂).branch y (ρ₂ ⊗ₖ τ₂)) := by
  obtain ⟨κ, hκ, hκ₁, hκ₂⟩ := hC hρ
  obtain ⟨ω, hω, hω₁, hω₂⟩ := hD hτ
  refine ⟨fun x y => (κ x.1 y.1 ⊗ₖ ω x.2 y.2).submatrix (middleSwap d₁ e₁ d₂ e₂)
    (middleSwap d₁ e₁ d₂ e₂), fun x y => ⟨?_, ?_⟩, fun x => ?_, fun y => ?_⟩
  · exact (QHL.kronecker_posSemidef (hκ x.1 y.1).1 (hω x.2 y.2).1).submatrix _
  · have hP : (Q x.1 y.1).val * κ x.1 y.1 * (Q x.1 y.1).val = κ x.1 y.1 := (hκ x.1 y.1).2
    have hQ : (Q' x.2 y.2).val * ω x.2 y.2 * (Q' x.2 y.2).val = ω x.2 y.2 := (hω x.2 y.2).2
    show (((Q x.1 y.1).val ⊗ₖ (Q' x.2 y.2).val).submatrix (middleSwap d₁ e₁ d₂ e₂)
          (middleSwap d₁ e₁ d₂ e₂))
        * ((κ x.1 y.1 ⊗ₖ ω x.2 y.2).submatrix (middleSwap d₁ e₁ d₂ e₂)
          (middleSwap d₁ e₁ d₂ e₂))
        * (((Q x.1 y.1).val ⊗ₖ (Q' x.2 y.2).val).submatrix (middleSwap d₁ e₁ d₂ e₂)
          (middleSwap d₁ e₁ d₂ e₂))
      = (κ x.1 y.1 ⊗ₖ ω x.2 y.2).submatrix (middleSwap d₁ e₁ d₂ e₂) (middleSwap d₁ e₁ d₂ e₂)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      kronecker_mul_kronecker, kronecker_mul_kronecker, hP, hQ]
  · obtain ⟨a, c⟩ := x
    rw [QComp.tensor_branch_kronecker, ← hκ₁ a, ← hω₁ c, Fintype.sum_prod_type]
    simp only [partialTrace₂_kronecker_middleSwap]
    simp only [kronecker_finset_sum_right, kronecker_finset_sum_left]
  · obtain ⟨b, e⟩ := y
    rw [QComp.tensor_branch_kronecker, ← hκ₂ b, ← hω₂ e, Fintype.sum_prod_type]
    simp only [partialTrace₁_kronecker_middleSwap]
    simp only [kronecker_finset_sum_right, kronecker_finset_sum_left]

/-! ## A classical sample against a measurement -/

/-- Support containment is preserved by scalar multiples. -/
theorem SuppLE.smul {n : ℕ} {σ : Matrix (Fin n) (Fin n) ℂ} {P : Proj n} (h : SuppLE σ P)
    (c : ℂ) : SuppLE (c • σ) P := by
  unfold SuppLE at *
  rw [Matrix.mul_smul, Matrix.smul_mul, h]

/-- **Sampling against measurement.** The left program samples `a` from `μ`, the right program
    measures with the Kraus operators `M`. If on every state supported in `P` the right
    measurement is independent of the left system with outcome law `ν`, and `π` is a coupling
    of the two laws, then the postcondition at `(a, b)` with `π a b ≠ 0` must contain the
    image of the precondition under `1 ⊗ M b`. -/
theorem qRHoareOut_sample_measure [Fintype α] [Fintype β] (μ : SDistr α)
    (M : β → Matrix (Fin d₂) (Fin d₂) ℂ) (hM : ∑ b, (M b)ᴴ * M b = 1)
    {P : Proj (d₁ * d₂)} {Q : α → β → Proj (d₁ * d₂)} (ν : β → ℝ) (π : α → β → ℝ)
    (hπ : ∀ a b, 0 ≤ π a b) (hπ₁ : ∀ a, ∑ b, π a b = (μ (some a)).toReal)
    (hπ₂ : ∀ b, ∑ a, π a b = ν b)
    (hind : ∀ σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ, σ.PosSemidef → SuppLE σ P → ∀ b,
      partialTrace₂ (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * σ
        * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b)ᴴ) = (ν b : ℂ) • partialTrace₂ σ)
    (hQ : ∀ a b, π a b ≠ 0 → (Q a b).val * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * P.val
      = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * P.val) :
    qRHoareOut P (classicalEmbed (d := d₁) μ) (QComp.ofKraus M hM) Q := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ⟩ := hc
  set K : β → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
    fun b => ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * σ
      * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b)ᴴ with hK
  have hν : ∀ b, 0 ≤ ν b := fun b => (hπ₂ b) ▸ Finset.sum_nonneg fun a _ => hπ a b
  have hπ0 : ∀ a b, ν b = 0 → π a b = 0 := fun a b h0 =>
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hπ a b).mp ((hπ₂ b).trans h0) a
      (Finset.mem_univ a)
  have hdiv : ∀ a b, π a b / ν b * ν b = π a b := by
    intro a b
    by_cases h0 : ν b = 0
    · rw [h0, hπ0 a b h0]; simp
    · exact div_mul_cancel₀ _ h0
  have hKpsd : ∀ b, (K b).PosSemidef := fun b => hσ.psd.mul_mul_conjTranspose_same _
  refine ⟨fun a b => ((π a b / ν b : ℝ) : ℂ) • K b, fun a b => ⟨?_, ?_⟩, fun a => ?_,
    fun b => ?_⟩
  · exact (hKpsd b).smul (Complex.zero_le_real.mpr (div_nonneg (hπ a b) (hν b)))
  · by_cases h : π a b = 0
    · simp [h, SuppLE.zero]
    · exact SuppLE.smul (suppLE_conj hσ.supp hσ.psd.isHermitian (hQ a b h)) _
  · simp only [map_smul, hK, hind σ hσ.psd hσ.supp, hσ.marg_fst, smul_smul]
    rw [← Finset.sum_smul]
    have : ∑ b, ((π a b / ν b : ℝ) : ℂ) * (ν b : ℂ) = ((μ (some a)).toReal : ℂ) := by
      rw [← hπ₁ a, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [← Complex.ofReal_mul, hdiv]
    rw [this]
    rfl
  · simp only [map_smul, hK, partialTrace₁_kronecker_conj_of_isometry (U := 1) (by simp),
      hσ.marg_snd]
    rw [← Finset.sum_smul, QComp.ofKraus_branch, ← Complex.ofReal_sum, ← Finset.sum_div, hπ₂ b]
    by_cases h0 : ν b = 0
    · have hz : K b = 0 := by
        have htr : (K b).trace = 0 := by
          rw [← trace_partialTrace₂, hK, hind σ hσ.psd hσ.supp, h0]
          simp
        exact (hKpsd b).trace_eq_zero_iff.mp htr
      have hz' : M b * ρ₂ * (M b)ᴴ = 0 := by
        have := congrArg partialTrace₁ hz
        rwa [hK, partialTrace₁_kronecker_conj_of_isometry (U := 1) (by simp), hσ.marg_snd,
          map_zero] at this
      rw [hz', smul_zero]
    · rw [div_self h0, Complex.ofReal_one, one_smul]

end CatCrypt.Quantum.RelationalOutcome
