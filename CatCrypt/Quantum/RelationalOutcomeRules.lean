/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.RelationalOutcome
public import CatCryptCore.Quantum.RelationalRules
public import CatCrypt.Quantum.InstrumentTensor

/-!
# Rules of the relational judgement with an outcome relation

Program rules of `qRHoareOut`: the two-sided and one-sided unitary rules, inherited from the
diagonal judgement; the one-sided rule for an instrument on the left against the trivial
program on the right, whose witnesses are the local actions of the branches on the coupling
witness; and the tensor rule for independent pairs of programs on product inputs.

## Main results

* `qRHoareOut_unitary`, `qRHoareOut_unitary_left`, `qRHoareOut_unitary_right` — the unitary
  rules.
* `partialTrace₂_localOp₁_branch` — the first marginal of a local action is the branch
  applied to the first marginal.
* `sum_partialTrace₁_localOp₁_branch` — a trace-preserving local action leaves the second
  marginal unchanged.
* `qRHoareOut_left_qpure` — the one-sided rule for a trace-preserving instrument on the left.
* `qRHoareOut_ofKraus_left_supp` — the case rule for a Kraus instrument on the left with
  support side conditions.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.RelationalOutcome

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.PartialTrace CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.RelationalRules

variable {d₁ d₂ : ℕ} {α : Type}

/-! ## Unitary rules -/

/-- **Two-sided unitary rule.** -/
theorem qRHoareOut_unitary (P : Proj (d₁ * d₂)) (U₁ : Matrix.unitaryGroup (Fin d₁) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin d₂) ℂ) :
    qRHoareOut P (UnitaryChannel.unitaryChannel U₁) (UnitaryChannel.unitaryChannel U₂)
      (fun _ _ => P.conj ((U₁ : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (U₂ : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self U₁)
          (unitaryGroup_conjTranspose_mul_self U₂))) := by
  simpa using qRHoare_iff_qRHoareOut_diag.mp (qRHoare_unitary P U₁ U₂)

/-- **One-sided unitary rule (left).** -/
theorem qRHoareOut_unitary_left (P : Proj (d₁ * d₂)) (U : Matrix.unitaryGroup (Fin d₁) ℂ) :
    qRHoareOut P (UnitaryChannel.unitaryChannel U) (QComp.qpure ())
      (fun _ _ => P.conj ((U : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (unitaryGroup_conjTranspose_mul_self U)
          (by simp))) := by
  simpa using qRHoare_iff_qRHoareOut_diag.mp (qRHoare_unitary_left P U)

/-- **One-sided unitary rule (right).** -/
theorem qRHoareOut_unitary_right (P : Proj (d₁ * d₂)) (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    qRHoareOut P (QComp.qpure ()) (UnitaryChannel.unitaryChannel U)
      (fun _ _ => P.conj ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (U : Matrix (Fin d₂) (Fin d₂) ℂ))
        (kronecker_conjTranspose_mul_self (by simp)
          (unitaryGroup_conjTranspose_mul_self U))) := by
  simpa using qRHoare_iff_qRHoareOut_diag.mp (qRHoare_unitary_right P U)

/-! ## One-sided instruments -/

/-- The entries of a local action on the first register. -/
theorem localOp₁_branch_apply (C : QComp d₁ α) (hcp : ∀ a, IsCPMap (C.branch a)) (a : α)
    (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (i₁ j₁ : Fin d₁) (i₂ j₂ : Fin d₂) :
    (localOp₁ C hcp).branch a σ (finProdEquiv d₁ d₂ (i₁, i₂)) (finProdEquiv d₁ d₂ (j₁, j₂))
      = C.branch a (extractBlock σ i₂ j₂) i₁ j₁ := by
  simp [localOp₁, localOp₁_fun, Matrix.of_apply]

/-- The first marginal of a local action is the branch applied to the first marginal. -/
theorem partialTrace₂_localOp₁_branch (C : QComp d₁ α) (hcp : ∀ a, IsCPMap (C.branch a))
    (a : α) (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    partialTrace₂ ((localOp₁ C hcp).branch a σ) = C.branch a (partialTrace₂ σ) := by
  have hblk : partialTrace₂ σ = ∑ k : Fin d₂, extractBlock σ k k := by
    ext i₁ j₁
    simp [partialTrace₂_apply, extractBlock_apply, Matrix.sum_apply]
  ext i₁ j₁
  rw [partialTrace₂_apply, hblk, map_sum, Matrix.sum_apply]
  simp only [localOp₁_branch_apply]

/-- A trace-preserving local action leaves the second marginal unchanged. -/
theorem sum_partialTrace₁_localOp₁_branch [Fintype α] (C : QComp d₁ α)
    (hcp : ∀ a, IsCPMap (C.branch a))
    (htp : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, ∑ a, (C.branch a X).trace = X.trace)
    (σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    ∑ a, partialTrace₁ ((localOp₁ C hcp).branch a σ) = partialTrace₁ σ := by
  ext i₂ j₂
  rw [Matrix.sum_apply]
  simp only [partialTrace₁_apply, localOp₁_branch_apply]
  have h := htp (extractBlock σ i₂ j₂)
  simp only [Matrix.trace, Matrix.diag, extractBlock_apply] at h
  exact h

/-- **One-sided rule for an instrument on the left.** For a trace-preserving instrument `C`
    whose local action carries every state supported in `P` into `Q a` at outcome `a`, the
    judgement relates `C` to the trivial program. -/
@[deprecated "qRHoareOut_left_qpure_cp states it over CPComp without the CP hypothesis"
  (since := "2026-12-02")]
theorem qRHoareOut_left_qpure [Fintype α] (C : QComp d₁ α) (hcp : ∀ a, IsCPMap (C.branch a))
    (htp : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, ∑ a, (C.branch a X).trace = X.trace)
    {P : Proj (d₁ * d₂)} {Q : α → Unit → Proj (d₁ * d₂)}
    (hQ : ∀ σ : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ, σ.PosSemidef → SuppLE σ P →
      ∀ a, SuppLE ((localOp₁ C hcp).branch a σ) (Q a ())) :
    qRHoareOut P C (QComp.qpure () : QComp d₂ Unit) Q := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨fun a _ => (localOp₁ C hcp).branch a σ,
    fun a _ => ⟨(localOp₁ C hcp).branch_psd a σ hσ.psd, hQ σ hσ.psd hσ.supp a⟩,
    fun a => ?_, fun _ => ?_⟩
  · rw [Fintype.sum_unique, partialTrace₂_localOp₁_branch, hσ.marg_fst]
  · rw [sum_partialTrace₁_localOp₁_branch C hcp htp, hσ.marg_snd]
    simp [QComp.qpure]

/-- **Case rule for support predicates.** A Kraus instrument on the left against the trivial
    program on the right: at outcome `a` the postcondition `Q a ()` must contain the image of
    the precondition under `M a ⊗ 1`. -/
theorem qRHoareOut_ofKraus_left_supp [Fintype α] (M : α → Matrix (Fin d₁) (Fin d₁) ℂ)
    (hM : ∑ a, (M a)ᴴ * M a = 1) {P : Proj (d₁ * d₂)} {Q : α → Unit → Proj (d₁ * d₂)}
    (hQ : ∀ a, (Q a ()).val * (M a ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
      = (M a ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val) :
    qRHoareOut P (QComp.ofKraus M hM) (QComp.qpure () : QComp d₂ Unit) Q := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨fun a _ => (M a ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * σ
      * (M a ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ,
    fun a _ => ⟨hσ.psd.mul_mul_conjTranspose_same _,
      suppLE_conj hσ.supp hσ.psd.isHermitian (hQ a)⟩, fun a => ?_, fun _ => ?_⟩
  · rw [Fintype.sum_unique, partialTrace₂_kronecker_conj_of_isometry _ _ (by simp),
      hσ.marg_fst, QComp.ofKraus_branch]
  · rw [sum_partialTrace₁_kronecker_conj M 1 1 hM σ, hσ.marg_snd]
    simp [QComp.qpure]

end CatCrypt.Quantum.RelationalOutcome
