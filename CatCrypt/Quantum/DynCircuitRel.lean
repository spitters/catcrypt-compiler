/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitWP
public import CatCrypt.Quantum.RelationalOutcomeRules

/-!
# Relational rules for dynamic circuits

Rules of the outcome-relational judgement `qRHoareOut` at the syntax of dynamic circuits,
stated on the instruments `(c.denoteCP s).toQComp` from a classical register `s`. The
one-sided rules relate a circuit on the left to the trivial program on the right: the empty
circuit, a gate and a measurement with support side conditions (the postcondition must contain
the image of the precondition under the gate or the measurement projector, tensored with the
identity), a classical assignment, a sequence through an intermediate relation indexed by the
intermediate register, and a branch on a classical bit. The two-sided rules relate two circuits
run in lock step: a sequence, a gate on each side, and an assignment on each side. The loop
`whileBit` has no rule here.

## Main results

* `DCircuitRel.qRHoareOut_skip_left`, `qRHoareOut_gate_left`, `qRHoareOut_measure_left`,
  `qRHoareOut_seq_left`, `qRHoareOut_ifBit_left` — the one-sided rules.
* `DCircuitRel.qRHoareOut_assign_left` — the classical assignment on the left.
* `DCircuitRel.qRHoareOut_seq`, `qRHoareOut_gate_gate`, `qRHoareOut_assign_assign` — the
  two-sided rules.
* `DCircuitRel.qRHoareOut_skip_right`, `qRHoareOut_seq_right`, `qRHoareOut_ifBit_right` — the
  structural rules with the circuit on the right.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix

noncomputable section

namespace CatCrypt.Quantum.DCircuitRel

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.RelationalOutcome
open CatCrypt.Quantum.RelationalRules CatCrypt.Quantum.QCircuit CatCrypt.Quantum.TensorProduct

variable {n m d₂ : ℕ}

/-- The trivial program as its own continuation. -/
theorem qpure_unit_eq_qbind :
    (QComp.qpure () : QComp d₂ Unit) = QComp.qbind (QComp.qpure ()) fun _ => QComp.qpure () :=
  (QComp.qpure_qbind _ _).symm

/-- The gate instrument as a one-element Kraus instrument. -/
theorem denoteGateU_eq_ofKraus (g : Gate n) :
    GateUnitarity.denoteGateU g = QComp.ofKraus (fun _ : Unit => gateEmbedding g)
      (by rw [Fintype.sum_unique]
          exact unitaryGroup_conjTranspose_mul_self (GateUnitarity.gateEmbedding_unitaryGroup g)) :=
  unitaryChannel_eq_ofKraus (GateUnitarity.gateEmbedding_unitaryGroup g)

/-- The qubit measurement as the Kraus instrument of its projectors. -/
theorem measQubit_eq_ofKraus (i : Fin n) :
    QPL.QPL.measQubit i = QComp.ofKraus (fun b => (QPL.QPL.measQubitPM i).op b)
      (QPL.QPL.measQubitPM i).toMeasurementOps.completeness :=
  QComp.ext_fun fun _ _ => rfl

/-! ## One-sided rules -/

/-- **Empty circuit (left).** -/
theorem qRHoareOut_skip_left {P : Proj (2 ^ n * d₂)} {Q : CReg m → Unit → Proj (2 ^ n * d₂)}
    (s : CReg m) (hP : P.Le (Q s ())) :
    qRHoareOut P ((DCircuit.skip : DCircuit n m).denoteCP s).toQComp
      (QComp.qpure () : QComp d₂ Unit) Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qpure]
  exact qRHoareOut_qpure s () hP

/-- **Sequence (left).** -/
theorem qRHoareOut_seq_left {P : Proj (2 ^ n * d₂)} {R Q : CReg m → Unit → Proj (2 ^ n * d₂)}
    {c₁ c₂ : DCircuit n m} {s : CReg m}
    (h₁ : qRHoareOut P (c₁.denoteCP s).toQComp (QComp.qpure () : QComp d₂ Unit) R)
    (h₂ : ∀ t, qRHoareOut (R t ()) (c₂.denoteCP t).toQComp (QComp.qpure () : QComp d₂ Unit) Q) :
    qRHoareOut P ((DCircuit.seq c₁ c₂).denoteCP s).toQComp (QComp.qpure () : QComp d₂ Unit) Q := by
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind]
  rw [qpure_unit_eq_qbind]
  exact qRHoareOut_qbind h₁ fun t _ => h₂ t

/-- **Gate (left).** The postcondition at the unchanged register contains the image of the
    precondition under the gate on the left. -/
theorem qRHoareOut_gate_left {P : Proj (2 ^ n * d₂)} {Q : CReg m → Unit → Proj (2 ^ n * d₂)}
    (g : Gate n) (s : CReg m)
    (hQ : (Q s ()).val * (gateEmbedding g ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
      = (gateEmbedding g ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val) :
    qRHoareOut P ((DCircuit.gate g : DCircuit n m).denoteCP s).toQComp
      (QComp.qpure () : QComp d₂ Unit) Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind, cpGate_toQComp, CPComp.toQComp_qpure]
  rw [denoteGateU_eq_ofKraus, qpure_unit_eq_qbind]
  exact qRHoareOut_qbind (Q := fun _ _ => Q s ())
    (qRHoareOut_ofKraus_left_supp _ _ fun _ => hQ)
    fun _ _ => qRHoareOut_qpure s () (Proj.Le.refl _)

/-- **Measurement (left), support case rule.** At outcome `r`, written into bit `b`, the
    postcondition contains the image of the precondition under the projector of qubit `i` onto
    `|r⟩`. -/
theorem qRHoareOut_measure_left {P : Proj (2 ^ n * d₂)} {Q : CReg m → Unit → Proj (2 ^ n * d₂)}
    (i : Fin n) (b : Fin m) (s : CReg m)
    (hQ : ∀ r : Bool, (Q (Function.update s b r) ()).val
        * ((QPL.QPL.measQubitPM i).op r ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val
      = ((QPL.QPL.measQubitPM i).op r ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * P.val) :
    qRHoareOut P ((DCircuit.measure i b : DCircuit n m).denoteCP s).toQComp
      (QComp.qpure () : QComp d₂ Unit) Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind, cpMeasQubit_toQComp, CPComp.toQComp_qpure]
  rw [measQubit_eq_ofKraus, qpure_unit_eq_qbind]
  exact qRHoareOut_qbind (Q := fun r _ => Q (Function.update s b r) ())
    (qRHoareOut_ofKraus_left_supp _ _ hQ)
    fun r _ => qRHoareOut_qpure _ () (Proj.Le.refl _)

/-- **Branch on a classical bit (left).** -/
theorem qRHoareOut_ifBit_left {β : Type} [Fintype β] {P : Proj (2 ^ n * d₂)}
    {Q : CReg m → β → Proj (2 ^ n * d₂)} {R : QComp d₂ β} (b : Fin m) (c₁ c₂ : DCircuit n m)
    (s : CReg m) (h₁ : s b = true → qRHoareOut P (c₁.denoteCP s).toQComp R Q)
    (h₂ : s b = false → qRHoareOut P (c₂.denoteCP s).toQComp R Q) :
    qRHoareOut P ((DCircuit.ifBit b c₁ c₂).denoteCP s).toQComp R Q := by
  cases hb : s b
  · simpa only [DCircuit.denoteCP, hb, Bool.false_eq_true, ite_false] using h₂ hb
  · simpa only [DCircuit.denoteCP, hb, ite_true] using h₁ hb

/-- **Assignment (left).** The postcondition at the assigned register `f s` contains the
    precondition. -/
theorem qRHoareOut_assign_left {P : Proj (2 ^ n * d₂)} {Q : CReg m → Unit → Proj (2 ^ n * d₂)}
    (f : CReg m → CReg m) (s : CReg m) (hP : P.Le (Q (f s) ())) :
    qRHoareOut P ((DCircuit.assign f : DCircuit n m).denoteCP s).toQComp
      (QComp.qpure () : QComp d₂ Unit) Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qpure]
  exact qRHoareOut_qpure (f s) () hP

/-! ## Two-sided rules -/

/-- **Sequence (two-sided).** -/
theorem qRHoareOut_seq {m' : ℕ} {d : ℕ} {P : Proj (2 ^ n * 2 ^ d)}
    {R Q : CReg m → CReg m' → Proj (2 ^ n * 2 ^ d)} {c₁ c₂ : DCircuit n m}
    {c₁' c₂' : DCircuit d m'} {s : CReg m} {s' : CReg m'}
    (h₁ : qRHoareOut P (c₁.denoteCP s).toQComp (c₁'.denoteCP s').toQComp R)
    (h₂ : ∀ t t', qRHoareOut (R t t') (c₂.denoteCP t).toQComp (c₂'.denoteCP t').toQComp Q) :
    qRHoareOut P ((DCircuit.seq c₁ c₂).denoteCP s).toQComp
      ((DCircuit.seq c₁' c₂').denoteCP s').toQComp Q := by
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind]
  exact qRHoareOut_qbind h₁ h₂

/-- **A gate on each side.** The postcondition at the unchanged registers contains the image of
    the precondition under the two gates. -/
theorem qRHoareOut_gate_gate {m' : ℕ} {d : ℕ} {P : Proj (2 ^ n * 2 ^ d)}
    {Q : CReg m → CReg m' → Proj (2 ^ n * 2 ^ d)} (g : Gate n) (g' : Gate d)
    (s : CReg m) (s' : CReg m')
    (hQ : (P.conj (gateEmbedding g ⊗ₖ gateEmbedding g')
        (kronecker_conjTranspose_mul_self
          (unitaryGroup_conjTranspose_mul_self (GateUnitarity.gateEmbedding_unitaryGroup g))
          (unitaryGroup_conjTranspose_mul_self
            (GateUnitarity.gateEmbedding_unitaryGroup g')))).Le (Q s s')) :
    qRHoareOut P ((DCircuit.gate g : DCircuit n m).denoteCP s).toQComp
      ((DCircuit.gate g' : DCircuit d m').denoteCP s').toQComp Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind, cpGate_toQComp, CPComp.toQComp_qpure]
  exact qRHoareOut_qbind
    (qRHoareOut_unitary P (GateUnitarity.gateEmbedding_unitaryGroup g)
      (GateUnitarity.gateEmbedding_unitaryGroup g'))
    fun _ _ => qRHoareOut_qpure s s' hQ

/-- **An assignment on each side.** The postcondition at the two assigned registers contains
    the precondition. -/
theorem qRHoareOut_assign_assign {m' : ℕ} {d : ℕ} {P : Proj (2 ^ n * 2 ^ d)}
    {Q : CReg m → CReg m' → Proj (2 ^ n * 2 ^ d)} (f : CReg m → CReg m) (f' : CReg m' → CReg m')
    (s : CReg m) (s' : CReg m') (hP : P.Le (Q (f s) (f' s'))) :
    qRHoareOut P ((DCircuit.assign f : DCircuit n m).denoteCP s).toQComp
      ((DCircuit.assign f' : DCircuit d m').denoteCP s').toQComp Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qpure]
  exact qRHoareOut_qpure (f s) (f' s') hP

/-! ## Right-hand rules -/

/-- **Empty circuit (right).** -/
theorem qRHoareOut_skip_right {d₁ : ℕ} {P : Proj (d₁ * 2 ^ n)}
    {Q : Unit → CReg m → Proj (d₁ * 2 ^ n)} (s : CReg m) (hP : P.Le (Q () s)) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit)
      ((DCircuit.skip : DCircuit n m).denoteCP s).toQComp Q := by
  classical
  simp only [DCircuit.denoteCP, CPComp.toQComp_qpure]
  exact qRHoareOut_qpure () s hP

/-- **Sequence (right).** -/
theorem qRHoareOut_seq_right {d₁ : ℕ} {P : Proj (d₁ * 2 ^ n)}
    {R Q : Unit → CReg m → Proj (d₁ * 2 ^ n)} {c₁ c₂ : DCircuit n m} {s : CReg m}
    (h₁ : qRHoareOut P (QComp.qpure () : QComp d₁ Unit) (c₁.denoteCP s).toQComp R)
    (h₂ : ∀ t, qRHoareOut (R () t) (QComp.qpure () : QComp d₁ Unit) (c₂.denoteCP t).toQComp Q) :
    qRHoareOut P (QComp.qpure () : QComp d₁ Unit) ((DCircuit.seq c₁ c₂).denoteCP s).toQComp Q := by
  simp only [DCircuit.denoteCP, CPComp.toQComp_qbind]
  rw [qpure_unit_eq_qbind]
  exact qRHoareOut_qbind h₁ fun _ t => h₂ t

/-- **Branch on a classical bit (right).** -/
theorem qRHoareOut_ifBit_right {d₁ : ℕ} {γ : Type} [Fintype γ] {P : Proj (d₁ * 2 ^ n)}
    {Q : γ → CReg m → Proj (d₁ * 2 ^ n)} {L : QComp d₁ γ} (b : Fin m) (c₁ c₂ : DCircuit n m)
    (s : CReg m) (h₁ : s b = true → qRHoareOut P L (c₁.denoteCP s).toQComp Q)
    (h₂ : s b = false → qRHoareOut P L (c₂.denoteCP s).toQComp Q) :
    qRHoareOut P L ((DCircuit.ifBit b c₁ c₂).denoteCP s).toQComp Q := by
  cases hb : s b
  · simpa only [DCircuit.denoteCP, hb, Bool.false_eq_true, ite_false] using h₂ hb
  · simpa only [DCircuit.denoteCP, hb, ite_true] using h₁ hb

end CatCrypt.Quantum.DCircuitRel

namespace CatCrypt.Quantum.QValue

/-! ## Branches of pure instruments

The branch of a pure instrument and of an instrument followed by a pure relabelling of its
outcomes. -/

open Classical in
/-- The branch of a pure instrument is the identity at its value and zero elsewhere. -/
theorem qpure_branch_eq {α : Type} {d : ℕ} (a b : α) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (QComp.qpure a : QComp d α).branch b ρ = if b = a then ρ else 0 := by
  simp only [QComp.qpure]
  split_ifs <;> simp

open Classical in
/-- The branch of an instrument of unit outcome followed by a constant result. -/
theorem branch_qbind_const {α : Type} {d : ℕ} (C : CPComp d Unit) (c y : α)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (C.qbind fun _ => CPComp.qpure c).toQComp.branch y ρ =
      if y = c then C.toQComp.branch () ρ else 0 := by
  simp only [CPComp.toQComp_qbind, RelationalWP.qbind_branch_eq_sum, Fintype.sum_unique,
    CPComp.toQComp_qpure, qpure_branch_eq]

open Classical in
/-- The branch of a Boolean-outcome instrument followed by an injective relabelling of its
    outcomes, at the label of an outcome. -/
theorem branch_qbind_pure_inj {α : Type} {d : ℕ} (C : CPComp d Bool) (g : Bool → α)
    (hg : Function.Injective g) (x : Bool) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (C.qbind fun x => CPComp.qpure (g x)).toQComp.branch (g x) ρ = C.toQComp.branch x ρ := by
  simp only [CPComp.toQComp_qbind, RelationalWP.qbind_branch_eq_sum, CPComp.toQComp_qpure,
    qpure_branch_eq, Fintype.sum_bool]
  cases x <;> simp [hg.eq_iff]

open Classical in
/-- The branch of a Boolean-outcome instrument followed by a relabelling of its outcomes, at a
    label of no outcome, is zero. -/
theorem branch_qbind_pure_none {α : Type} {d : ℕ} (C : CPComp d Bool) (g : Bool → α) (y : α)
    (hy : ∀ x, y ≠ g x) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (C.qbind fun x => CPComp.qpure (g x)).toQComp.branch y ρ = 0 := by
  simp only [CPComp.toQComp_qbind, RelationalWP.qbind_branch_eq_sum, CPComp.toQComp_qpure,
    qpure_branch_eq, Fintype.sum_bool]
  simp [hy]

end CatCrypt.Quantum.QValue
