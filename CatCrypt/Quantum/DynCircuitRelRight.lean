/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitRel

/-!
# Reset rules and right-hand gate and measurement rules for dynamic circuits

Rules of `qRHoareOut` at the syntax of dynamic circuits that `DynCircuitRel` does not give: the
case rule for a Kraus instrument on the right against the trivial program on the left, the gate
and measurement rules with the circuit on the right, and the reset rules on either side. A reset
of qubit `i` is its measurement followed by `X` on outcome `|1⟩`; its two Kraus operators are
the projector `P₀` and `X P₁`, and the side condition asks the postcondition to contain the image
of the precondition under each of them, tensored with the identity on the other side.

## Main results

* `DCircuitRel.qRHoareOut_ofKraus_right_supp` — the case rule for a Kraus instrument on the
  right.
* `DCircuitRel.qRHoareOut_gate_right`, `qRHoareOut_measure_right` — gate and measurement on the
  right.
* `DCircuitRel.qRHoareOut_assign_right` — the classical assignment on the right.
* `DCircuitRel.qRHoareOut_reset_left`, `qRHoareOut_reset_right` — reset on either side.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.DCircuitRel

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.RelationalOutcome
open CatCrypt.Quantum.RelationalRules CatCrypt.Quantum.QCircuit CatCrypt.Quantum.TensorProduct
open CatCrypt.Quantum.PartialTrace

variable {n m d₁ : ℕ}

/-! ## A Kraus instrument on the right -/

/-- **Case rule for support predicates (right).** A Kraus instrument on the right against the
    trivial program on the left: at outcome `b` the postcondition `Q () b` must contain the
    image of the precondition under `1 ⊗ M b`. -/
theorem qRHoareOut_ofKraus_right_supp {d₂ : ℕ} {β : Type} [Fintype β]
    (M : β → Matrix (Fin d₂) (Fin d₂) ℂ) (hM : ∑ b, (M b)ᴴ * M b = 1)
    {P : Proj (d₁ * d₂)} {Q : Unit → β → Proj (d₁ * d₂)}
    (hQ : ∀ b, (Q () b).val * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * P.val
      = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * P.val) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit) (QComp.ofKraus M hM) Q := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨fun _ b => ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b) * σ
      * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ M b)ᴴ,
    fun _ b => ⟨hσ.psd.mul_mul_conjTranspose_same _,
      suppLE_conj hσ.supp hσ.psd.isHermitian (hQ b)⟩, fun _ => ?_, fun b => ?_⟩
  · rw [sum_partialTrace₂_kronecker_conj 1 1 M hM σ, hσ.marg_fst]
    simp [QComp.qpure]
  · rw [Fintype.sum_unique, partialTrace₁_kronecker_conj_of_isometry (U := 1) (by simp),
      hσ.marg_snd, QComp.ofKraus_branch]

/-! ## Gates and measurements on the right -/

/-- **Gate (right).** -/
theorem qRHoareOut_gate_right {P : Proj (d₁ * 2 ^ n)} {Q : Unit → CReg m → Proj (d₁ * 2 ^ n)}
    (g : Gate n) (s : CReg m)
    (hQ : (Q () s).val * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ gateEmbedding g) * P.val
      = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ gateEmbedding g) * P.val) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit)
      ((DCircuit.gate g : DCircuit n m).denoteCP s).toQComp Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind, cpGate_toQComp, CPComp.toQComp_qpure]
  rw [denoteGateU_eq_ofKraus, qpure_unit_eq_qbind]
  exact qRHoareOut_qbind (Q := fun _ _ => Q () s)
    (qRHoareOut_ofKraus_right_supp _ _ fun _ => hQ)
    fun _ _ => qRHoareOut_qpure () s (Proj.Le.refl _)

/-- **Measurement (right), support case rule.** -/
theorem qRHoareOut_measure_right {P : Proj (d₁ * 2 ^ n)}
    {Q : Unit → CReg m → Proj (d₁ * 2 ^ n)} (i : Fin n) (b : Fin m) (s : CReg m)
    (hQ : ∀ r : Bool, (Q () (Function.update s b r)).val
        * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op r) * P.val
      = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op r) * P.val) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit)
      ((DCircuit.measure i b : DCircuit n m).denoteCP s).toQComp Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind, cpMeasQubit_toQComp, CPComp.toQComp_qpure]
  rw [measQubit_eq_ofKraus, qpure_unit_eq_qbind]
  exact qRHoareOut_qbind (Q := fun _ r => Q () (Function.update s b r))
    (qRHoareOut_ofKraus_right_supp _ _ hQ)
    fun _ r => qRHoareOut_qpure () _ (Proj.Le.refl _)

/-- **Assignment (right).** -/
theorem qRHoareOut_assign_right {P : Proj (d₁ * 2 ^ n)}
    {Q : Unit → CReg m → Proj (d₁ * 2 ^ n)} (f : CReg m → CReg m) (s : CReg m)
    (hP : P.Le (Q () (f s))) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit)
      ((DCircuit.assign f : DCircuit n m).denoteCP s).toQComp Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qpure]
  exact qRHoareOut_qpure () (f s) hP

/-! ## Reset -/

/-- **Reset (left).** At outcome `|0⟩` the postcondition contains the image of the precondition
    under `P₀ ⊗ 1`, at outcome `|1⟩` under `X P₁ ⊗ 1`. -/
theorem qRHoareOut_reset_left {d₂ : ℕ} {P : Proj (2 ^ n * d₂)}
    {Q : CReg m → Unit → Proj (2 ^ n * d₂)} (i : Fin n) (s : CReg m)
    (h₀ : (Q s ()).val * ((QPL.QPL.measQubitPM i).op false ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
        * P.val
      = ((QPL.QPL.measQubitPM i).op false ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val)
    (h₁ : (Q s ()).val * ((gateEmbedding (.X i) * (QPL.QPL.measQubitPM i).op true)
          ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
      = ((gateEmbedding (.X i) * (QPL.QPL.measQubitPM i).op true)
          ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val) :
    qRHoareOut P ((DCircuit.reset i : DCircuit n m).denoteCP s).toQComp
      (QComp.qpure () : QComp d₂ Unit) Q := by
  classical
  set W : Matrix (Fin (2 ^ n * d₂)) (Fin (2 ^ n * d₂)) ℂ :=
    gateEmbedding (.X i) ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ) with hW
  have hWW : Wᴴ * W = 1 :=
    kronecker_conjTranspose_mul_self (GateUnitarity.gateEmbedding_conjTranspose_mul _) (by simp)
  have hWW' : W * Wᴴ = 1 := by
    rw [hW, TensorProduct.conjTranspose_kronecker, kronecker_mul_kronecker, conjTranspose_one,
      Matrix.mul_one, GateUnitarity.gateEmbedding_mul_conjTranspose, kronecker_one_one]
  have hWh : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWW'
  set R : Bool → Unit → Proj (2 ^ n * d₂) :=
    fun r _ => if r then (Q s ()).conj Wᴴ hWh else Q s () with hR
  simp only [DCircuit.denoteCP, DCircuit.cpReset, CPComp.toQComp_qbind, cpMeasQubit_toQComp,
    CPComp.toQComp_qpure]
  rw [measQubit_eq_ofKraus, qpure_unit_eq_qbind]
  refine qRHoareOut_qbind (Q := fun _ _ => Q s ()) ?_
    fun _ _ => qRHoareOut_qpure s () (Proj.Le.refl _)
  rw [qpure_unit_eq_qbind]
  refine qRHoareOut_qbind (Q := R) (qRHoareOut_ofKraus_left_supp _ _ fun r => ?_) fun r _ => ?_
  · cases r
    · simpa [hR] using h₀
    · have hk : W * ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
          = (gateEmbedding (.X i) * (QPL.QPL.measQubitPM i).op true)
              ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ) := by
        rw [hW, kronecker_mul_kronecker, Matrix.mul_one]
      show Wᴴ * (Q s ()).val * Wᴴᴴ
          * ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
        = ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
      rw [conjTranspose_conjTranspose]
      calc Wᴴ * (Q s ()).val * W
            * ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
          = Wᴴ * ((Q s ()).val
            * (W * ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)))
              * P.val) := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (W * ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))
              * P.val) := by rw [hk, h₁]
        _ = ((QPL.QPL.measQubitPM i).op true ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  · cases r
    · simp only [Bool.false_eq_true, ite_false, CPComp.toQComp_qpure, hR]
      exact qRHoareOut_qpure () () (Proj.Le.refl _)
    · simp only [ite_true, cpGate_toQComp, hR]
      rw [denoteGateU_eq_ofKraus]
      refine qRHoareOut_ofKraus_left_supp _ _ fun _ => ?_
      show (Q s ()).val * W * (Wᴴ * (Q s ()).val * Wᴴᴴ) = W * (Wᴴ * (Q s ()).val * Wᴴᴴ)
      rw [conjTranspose_conjTranspose]
      calc (Q s ()).val * W * (Wᴴ * (Q s ()).val * W)
          = (Q s ()).val * (W * Wᴴ) * (Q s ()).val * W := by simp only [Matrix.mul_assoc]
        _ = (W * Wᴴ) * (Q s ()).val * W := by
          rw [hWW', Matrix.mul_one, (Q s ()).idem, Matrix.one_mul]
        _ = W * (Wᴴ * (Q s ()).val * W) := by simp only [Matrix.mul_assoc]

/-- **Reset (right).** At outcome `|0⟩` the postcondition contains the image of the
    precondition under `1 ⊗ P₀`, at outcome `|1⟩` under `1 ⊗ X P₁`. -/
theorem qRHoareOut_reset_right {P : Proj (d₁ * 2 ^ n)}
    {Q : Unit → CReg m → Proj (d₁ * 2 ^ n)} (i : Fin n) (s : CReg m)
    (h₀ : (Q () s).val * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op false)
        * P.val
      = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op false) * P.val)
    (h₁ : (Q () s).val * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ)
          ⊗ₖ (gateEmbedding (.X i) * (QPL.QPL.measQubitPM i).op true)) * P.val
      = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ)
          ⊗ₖ (gateEmbedding (.X i) * (QPL.QPL.measQubitPM i).op true)) * P.val) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit)
      ((DCircuit.reset i : DCircuit n m).denoteCP s).toQComp Q := by
  classical
  set W : Matrix (Fin (d₁ * 2 ^ n)) (Fin (d₁ * 2 ^ n)) ℂ :=
    (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ gateEmbedding (.X i) with hW
  have hWW : Wᴴ * W = 1 :=
    kronecker_conjTranspose_mul_self (by simp) (GateUnitarity.gateEmbedding_conjTranspose_mul _)
  have hWW' : W * Wᴴ = 1 := by
    rw [hW, TensorProduct.conjTranspose_kronecker, kronecker_mul_kronecker, conjTranspose_one,
      Matrix.mul_one, GateUnitarity.gateEmbedding_mul_conjTranspose, kronecker_one_one]
  have hWh : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hWW'
  set R : Unit → Bool → Proj (d₁ * 2 ^ n) :=
    fun _ r => if r then (Q () s).conj Wᴴ hWh else Q () s with hR
  simp only [DCircuit.denoteCP, DCircuit.cpReset, CPComp.toQComp_qbind, cpMeasQubit_toQComp,
    CPComp.toQComp_qpure]
  rw [measQubit_eq_ofKraus, qpure_unit_eq_qbind]
  refine qRHoareOut_qbind (Q := fun _ _ => Q () s) ?_
    fun _ _ => qRHoareOut_qpure () s (Proj.Le.refl _)
  rw [qpure_unit_eq_qbind]
  refine qRHoareOut_qbind (Q := R) (qRHoareOut_ofKraus_right_supp _ _ fun r => ?_) fun _ r => ?_
  · cases r
    · simpa [hR] using h₀
    · have hk : W * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true)
          = (1 : Matrix (Fin d₁) (Fin d₁) ℂ)
              ⊗ₖ (gateEmbedding (.X i) * (QPL.QPL.measQubitPM i).op true) := by
        rw [hW, kronecker_mul_kronecker, Matrix.mul_one]
      show Wᴴ * (Q () s).val * Wᴴᴴ
          * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true) * P.val
        = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true) * P.val
      rw [conjTranspose_conjTranspose]
      calc Wᴴ * (Q () s).val * W
            * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true) * P.val
          = Wᴴ * ((Q () s).val
            * (W * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true))
              * P.val) := by simp only [Matrix.mul_assoc]
        _ = Wᴴ * (W * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true)
              * P.val) := by rw [hk, h₁]
        _ = ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (QPL.QPL.measQubitPM i).op true) * P.val := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  · cases r
    · simp only [Bool.false_eq_true, ite_false, CPComp.toQComp_qpure, hR]
      exact qRHoareOut_qpure () () (Proj.Le.refl _)
    · simp only [ite_true, cpGate_toQComp, hR]
      rw [denoteGateU_eq_ofKraus]
      refine qRHoareOut_ofKraus_right_supp _ _ fun _ => ?_
      show (Q () s).val * W * (Wᴴ * (Q () s).val * Wᴴᴴ) = W * (Wᴴ * (Q () s).val * Wᴴᴴ)
      rw [conjTranspose_conjTranspose]
      calc (Q () s).val * W * (Wᴴ * (Q () s).val * W)
          = (Q () s).val * (W * Wᴴ) * (Q () s).val * W := by simp only [Matrix.mul_assoc]
        _ = (W * Wᴴ) * (Q () s).val * W := by
          rw [hWW', Matrix.mul_one, (Q () s).idem, Matrix.one_mul]
        _ = W * (Wᴴ * (Q () s).val * W) := by simp only [Matrix.mul_assoc]

end CatCrypt.Quantum.DCircuitRel
