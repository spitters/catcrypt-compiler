/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphCircuit
public import CatCrypt.Quantum.Optimization.ZXBridge

/-!
# The circuit translation is faithful

`circuitToGraph` sends a circuit to a graph-like ZX graph, and the two step
theorems say what each primitive does to the denotation. Folding them over a
circuit gives

    graphDenote (circuitToGraph c) = circuitScalar c • circuitUnitaryN c

with `circuitScalar` an explicit nonzero product: `(√2)⁻¹` for each
non-degenerate `CNOT` or `CZ`, whose cross edge is the construction's only
unpaired Hadamard edge, and `-i` for each `Y`, whose block is `X · Z`.

The payoff is `unitaryDenote_eq_of_graphEquiv`: two circuits whose graphs agree
up to a nonzero scalar have the same unitary channel. It holds at every arity,
where the tree route of `ZXBridge` is restricted to `m + 3` wires.

## Main results

* `graphDenote_circuitToGraph`: the translation of a circuit denotes that
  circuit's unitary, up to the explicit nonzero scalar `circuitScalar`.
* `unitaryDenote_eq_of_graphEquiv`: two circuits whose graphs agree up to a
  nonzero scalar have the same unitary channel, at every arity.
* `gateBlock_denote`: each gate's block denotes that gate, up to `gateScalar`.
* `graphDenote_buildCircuit`: folding a circuit into any builder multiplies its
  unitary onto that builder's denotation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.ZXBridge CatCrypt.Quantum.GateUnitarity

variable {n : ℕ}

/-! ## The scalar a translation costs -/

/-- The scalar a gate's block costs. Only the two-qubit gates and `Y` cost
    anything. -/
noncomputable def gateScalar : Gate n → ℂ
  | .Y _ => -Complex.I
  | .CNOT c t => if c = t then 1 else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | .CZ c t => if c = t then 1 else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  | _ => 1

/-- The scalar a circuit's translation costs. -/
noncomputable def circuitScalar : Circuit n → ℂ
  | .empty => 1
  | .gate g c => circuitScalar c * gateScalar g
  | .seq c₁ c₂ => circuitScalar c₁ * circuitScalar c₂

lemma gateScalar_ne_zero (g : Gate n) : gateScalar g ≠ 0 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    positivity
  cases g with
  | Y q => exact neg_ne_zero.2 Complex.I_ne_zero
  | CNOT c t =>
    show (if c = t then (1 : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠ 0
    split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero hsq
  | CZ c t =>
    show (if c = t then (1 : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠ 0
    split_ifs
    · exact one_ne_zero
    · exact inv_ne_zero hsq
  | _ => exact one_ne_zero

lemma circuitScalar_ne_zero (c : Circuit n) : circuitScalar c ≠ 0 := by
  induction c with
  | empty => exact one_ne_zero
  | gate g c ih => exact mul_ne_zero ih (gateScalar_ne_zero g)
  | seq c₁ c₂ ih₁ ih₂ => exact mul_ne_zero ih₁ ih₂

/-! ## Each block denotes its gate -/

/-- **Every gate's block denotes that gate, up to `gateScalar`.** -/
lemma gateBlock_denote (g : Gate n) (B : Builder n) :
    graphDenote (toGraph (gateBlock g B)) =
      gateScalar g • (gateEmbedding g * graphDenote (toGraph B)) := by
  obtain ⟨hH, hRz, hZ, hS, hT, hTdg, hX⟩ := gateBlock_denote_unary B
  cases g with
  | H q => rw [show gateScalar (Gate.H q) = 1 from rfl, one_smul]; exact hH q
  | X q => rw [show gateScalar (Gate.X q) = 1 from rfl, one_smul]; exact hX q
  | Z q => rw [show gateScalar (Gate.Z q) = 1 from rfl, one_smul]; exact hZ q
  | S q => rw [show gateScalar (Gate.S q) = 1 from rfl, one_smul]; exact hS q
  | T q => rw [show gateScalar (Gate.T q) = 1 from rfl, one_smul]; exact hT q
  | Tdg q => rw [show gateScalar (Gate.Tdg q) = 1 from rfl, one_smul]; exact hTdg q
  | Rz q θ => rw [show gateScalar (Gate.Rz q θ) = 1 from rfl, one_smul]; exact hRz q θ
  | RzQ q a =>
    rw [show gateScalar (Gate.RzQ q a) = 1 from rfl, one_smul]; exact hRz q (PiLin.toReal a)
  | Y q => exact gateBlock_denote_Y B q
  | CNOT c t =>
    show _ = (if c = t then (1 : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • _
    by_cases h : c = t
    · subst h
      rw [ite_eq_left rfl, one_smul]
      exact gateBlock_denote_CNOT_self B c
    · rw [ite_eq_right h]
      exact gateBlock_denote_CNOT B c t h
  | CZ c t =>
    show _ = (if c = t then (1 : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • _
    by_cases h : c = t
    · subst h
      rw [ite_eq_left rfl, one_smul]
      exact gateBlock_denote_CZ_self B c
    · rw [ite_eq_right h]
      exact gateBlock_denote_CZ B c t h

/-! ## The fold -/

/-- Folding a circuit into any builder multiplies its unitary onto that
    builder's denotation. -/
theorem graphDenote_buildCircuit (c : Circuit n) (B : Builder n) :
    graphDenote (toGraph (buildCircuit c B)) =
      circuitScalar c • (circuitUnitaryN c * graphDenote (toGraph B)) := by
  induction c generalizing B with
  | empty =>
    show graphDenote (toGraph B) = (1 : ℂ) • ((1 : Matrix _ _ ℂ) * _)
    rw [one_smul, one_mul]
  | gate g c ih =>
    show graphDenote (toGraph (buildCircuit c (gateBlock g B))) =
      (circuitScalar c * gateScalar g) • ((circuitUnitaryN c * gateEmbedding g) * _)
    rw [ih (gateBlock g B), gateBlock_denote g B, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc]
  | seq c₁ c₂ ih₁ ih₂ =>
    show graphDenote (toGraph (buildCircuit c₂ (buildCircuit c₁ B))) =
      (circuitScalar c₁ * circuitScalar c₂) •
        ((circuitUnitaryN c₂ * circuitUnitaryN c₁) * _)
    rw [ih₂ (buildCircuit c₁ B), ih₁ B, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      mul_comm (circuitScalar c₂)]

/-- **The circuit translation is faithful.** -/
theorem graphDenote_circuitToGraph (c : Circuit n) :
    graphDenote (circuitToGraph c) = circuitScalar c • circuitUnitaryN c := by
  rw [circuitToGraph, graphDenote_buildCircuit, graphDenote_seed, Matrix.mul_one]

/-! ## The payoff -/

/-- **Two circuits whose graphs agree up to a nonzero scalar have the same
    unitary channel**, at every arity. -/
theorem unitaryDenote_eq_of_graphEquiv (c₁ c₂ : Circuit n) (d : ℂ)
    (h : graphDenote (circuitToGraph c₁) = d • graphDenote (circuitToGraph c₂)) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  refine unitaryDenote_eq_of_circuitUnitaryN_smul c₁ c₂
    ((circuitScalar c₁)⁻¹ * (d * circuitScalar c₂)) ?_
  rw [graphDenote_circuitToGraph, graphDenote_circuitToGraph, smul_smul] at h
  have h' : circuitScalar c₁ • circuitUnitaryN c₁ =
      circuitScalar c₁ • (((circuitScalar c₁)⁻¹ * (d * circuitScalar c₂)) •
        circuitUnitaryN c₂) := by
    rw [h, smul_smul]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ (circuitScalar_ne_zero c₁), one_mul]
  exact smul_right_injective _ (circuitScalar_ne_zero c₁) h'

end CatCrypt.Quantum.ZXGraph.Builder
