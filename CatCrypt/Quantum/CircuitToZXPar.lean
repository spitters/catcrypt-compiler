/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.CircuitPar
public import CatCrypt.Quantum.Optimization.ZXBridge

/-!
# The circuit-to-ZX translation on parallel composition

The translation `circuitToZX` of a circuit on `n` wires denotes, up to a nonzero scalar,
the matrix `circuitUnitary c` whose conjugation channel is `unitaryDenote c`, at every
wire count `n`. The translation is monoidal: it sends the parallel composition of circuits to
the tensor product of ZX diagrams, up to ZX equivalence.

## Main results

* `embedGateZX_gateEmbedding_two` — the per-gate bridge on two wires.
* `embedGateZX_gateEmbedding` — the per-gate bridge on `n` wires.
* `circuitToZX_denote_circuitUnitary` — the circuit bridge on `n` wires.
* `unitaryDenote_eq_of_circuitToZX_equiv` — ZX equivalence of the translations
  implies equality of `unitaryDenote`.
* `circuitToZX_par` — the translation of `Circuit.par c₁ c₂` is ZX equivalent to the
  tensor of the translations of `c₁` and `c₂`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.Optimization.ZXBridge CatCrypt.Quantum.Optimization.RoutingPerm
open CatCrypt.Quantum.Optimization.PhaseInvariance

noncomputable section

namespace CatCrypt.Quantum.CircuitToZX

/-- A one-wire diagram tensored with a wire below it denotes the embedding of its
    matrix on qubit `0` of two. -/
private theorem tensor_wire_right_denote (d : ZXDiagram 1 1) :
    (ZXDiagram.tensor d .wire).denote = embedGate1 2 0 d.denote := by
  have h := eq_of_heq (embedSingleZX_denote (n := 2) (i := 0) d (by omega))
  have h2 := embedSingleZX_eq_embedGate1 (n := 2) 0 d
  rw [← h2]
  change _ = (embedSingleZX 2 0 d).denote
  rw [h]
  change tensorMatrix d.denote (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) = _
  ext i j
  have hi : i.val < 4 := i.isLt
  have hj : j.val < 4 := j.isLt
  simp [tensorMatrix_apply, Matrix.one_apply, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

/-- A wire tensored with a one-wire diagram below it denotes the embedding of its
    matrix on qubit `1` of two. -/
private theorem tensor_wire_left_denote (d : ZXDiagram 1 1) :
    (ZXDiagram.tensor .wire d).denote = embedGate1 2 1 d.denote := by
  have h := eq_of_heq (embedSingleZX_denote (n := 2) (i := 1) d (by omega))
  have h2 := embedSingleZX_eq_embedGate1 (n := 2) 1 d
  rw [← h2]
  change _ = (embedSingleZX 2 1 d).denote
  rw [h]
  change tensorMatrix (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) d.denote = _
  ext i j
  simp [tensorMatrix_apply, Matrix.one_apply, Nat.mod_one]

/-- A two-wire diagram denotes the embedding of its matrix on qubits `0, 1` of two. -/
private theorem denote_eq_embedGate2_two (d : ZXDiagram 2 2) :
    d.denote = embedGate2 2 0 1 d.denote (by decide) := by
  have h := eq_of_heq (embedAdjZX_denote (n := 2) (i := 0) d (by omega))
  have h2 := embedAdjZX_eq_embedGate2 (n := 2) 0 1 d rfl
  rw [← h2]
  change _ = (embedAdjZX 2 0 d).denote
  rw [h]
  ext i j
  have hi : i.val < 4 := i.isLt
  have hj : j.val < 4 := j.isLt
  simp [tensorMatrix_apply, Matrix.one_apply, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj, Nat.mod_one]

/-- A one-qubit diagram placed on qubit `i` of two denotes a nonzero scalar times the
    embedding of the gate matrix it denotes up to that scalar. -/
private theorem single_two_bridge (i : Fin 2) (d : ZXDiagram 1 1)
    (G : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (hc : c ≠ 0) (h : d.denote = c • G) :
    ∃ e : ℂ, e ≠ 0 ∧
      (if i.val = 0 then ZXDiagram.tensor d .wire else ZXDiagram.tensor .wire d).denote
        = e • embedGate1 2 i G := by
  refine ⟨c, hc, ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ite_true]
    rw [tensor_wire_right_denote, h, embedGate1_smul]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false]
    rw [tensor_wire_left_denote, h, embedGate1_smul]

/-- Two parallel wires denote the identity. -/
private theorem tensor_wire_wire_denote :
    (ZXDiagram.tensor (.wire : ZXDiagram 1 1) .wire).denote = 1 :=
  tensorMatrix_one_one

/-- The two-wire CZ diagram (two wires on a repeated qubit, `czZX` otherwise) denotes a
    nonzero scalar times the embedding of `CZ c t`. -/
private theorem czArm_two_bridge (c t : Fin 2) :
    ∃ e : ℂ, e ≠ 0 ∧
      (if c = t then ZXDiagram.tensor .wire .wire else czZX).denote
        = e • gateEmbedding (Gate.CZ c t) := by
  by_cases hct : c = t
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [ite_eq_left hct, tensor_wire_wire_denote, one_smul]
    simp only [gateEmbedding, dite_eq_left hct]
  · refine ⟨Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹,
      mul_ne_zero Complex.I_ne_zero (inv_ne_zero sqrt2_ne_zero), ?_⟩
    rw [ite_eq_right hct]
    simp only [gateEmbedding, dite_eq_right hct]
    fin_cases c <;> fin_cases t
    · exact absurd rfl hct
    · rw [denote_eq_embedGate2_two, czZX_denote, czMatrix_eq_czGate, embedGate2_smul]
      rfl
    · rw [denote_eq_embedGate2_two, czZX_denote, czMatrix_eq_czGate, embedGate2_smul,
        Optimization.SwapConj.embedGate2_swap_pair (by decide) QCircuit.czGate, swap_czGate_swap]
      rfl
    · exact absurd rfl hct

/-- On two wires, the ZX translation of a gate denotes a nonzero scalar times its
    `gateEmbedding`. -/
theorem embedGateZX_gateEmbedding_two (g : Gate 2) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX g).denote = c • gateEmbedding g := by
  have hs : ((↑(Real.sqrt 2) : ℂ)⁻¹) ≠ 0 := inv_ne_zero sqrt2_ne_zero
  cases g with
  | H i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.H 0)
    exact single_two_bridge i _ _ c hc h
  | X i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.X 0)
    exact single_two_bridge i _ _ c hc h
  | Y i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.Y 0)
    exact single_two_bridge i _ _ c hc h
  | Z i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.Z 0)
    exact single_two_bridge i _ _ c hc h
  | T i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.T 0)
    exact single_two_bridge i _ _ c hc h
  | Tdg i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.Tdg 0)
    exact single_two_bridge i _ _ c hc h
  | S i =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.S 0)
    exact single_two_bridge i _ _ c hc h
  | Rz i θ =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.Rz 0 θ)
    exact single_two_bridge i _ _ c hc h
  | RzQ i a =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv (.RzQ 0 a)
    exact single_two_bridge i _ _ c hc h
  | CNOT c t =>
    fin_cases c <;> fin_cases t
    · refine ⟨1, one_ne_zero, ?_⟩
      change (ZXDiagram.tensor (.wire : ZXDiagram 1 1) .wire).denote = _
      rw [tensor_wire_wire_denote, one_smul]
      rfl
    · refine ⟨_, hs, ?_⟩
      change cnotZX.denote = _
      rw [denote_eq_embedGate2_two, cnotZX_denote, embedGate2_smul]
      rfl
    · refine ⟨_, hs, ?_⟩
      change swapCnotZX.denote = _
      rw [denote_eq_embedGate2_two, swapCnotZX_denote, embedGate2_smul,
        Optimization.SwapConj.embedGate2_swap_pair (i := 1) (j := 0) (by decide) cnotReversed,
        swap_cnotReversed_swap]
      rfl
    · refine ⟨1, one_ne_zero, ?_⟩
      change (ZXDiagram.tensor (.wire : ZXDiagram 1 1) .wire).denote = _
      rw [tensor_wire_wire_denote, one_smul]
      rfl
  | CZ c t => exact czArm_two_bridge c t

/-- The ZX translation of a gate denotes a nonzero scalar times its `gateEmbedding`. -/
theorem embedGateZX_gateEmbedding {n : ℕ} (g : Gate n) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX g).denote = c • gateEmbedding g := by
  match n, g with
  | 0, g => cases g <;> exact Fin.elim0 (by assumption)
  | 1, g =>
    obtain ⟨c, hc, h⟩ := gateToZX1_denote_smul_equiv g
    exact ⟨c, hc, by rw [gateEmbedding_one_eq]; exact h⟩
  | 2, g => exact embedGateZX_gateEmbedding_two g
  | m + 3, g => exact Optimization.ZXBridge.embedGateZX_gateEmbedding g

/-- The ZX translation of a circuit denotes a nonzero scalar times `circuitUnitary c`,
    the unitary whose conjugation channel is `unitaryDenote c`. -/
theorem circuitToZX_denote_circuitUnitary {n : ℕ} (c : Circuit n) :
    ∃ d : ℂ, d ≠ 0 ∧
      (circuitToZX c).denote = d • ((circuitUnitary c : Matrix.unitaryGroup _ ℂ) :
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  induction c with
  | empty => exact ⟨1, one_ne_zero, by rw [circuitToZX_empty, wireN_denote, one_smul]; rfl⟩
  | gate g c ih =>
    obtain ⟨d, hd, hc⟩ := ih
    obtain ⟨e, he, hg⟩ := CircuitToZX.embedGateZX_gateEmbedding g
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    change (circuitToZX c).denote * (embedGateZX g).denote
        = (d * e) • ((circuitUnitary c : Matrix _ _ ℂ) * gateEmbedding g)
    rw [hc, hg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, hc₁⟩ := ih₁
    obtain ⟨d₂, hd₂, hc₂⟩ := ih₂
    refine ⟨d₂ * d₁, mul_ne_zero hd₂ hd₁, ?_⟩
    change (circuitToZX c₂).denote * (circuitToZX c₁).denote
        = (d₂ * d₁) • ((circuitUnitary c₂).val * (circuitUnitary c₁).val)
    rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- ZX equivalence of the translations of two circuits implies equality of their
    unitary channel semantics. -/
theorem unitaryDenote_eq_of_circuitToZX_equiv {n : ℕ}
    (c₁ c₂ : Circuit n) (h : circuitToZX c₁ ≃zx circuitToZX c₂) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  obtain ⟨s, _, hden⟩ := h
  obtain ⟨d₁, hd₁, h₁⟩ := circuitToZX_denote_circuitUnitary c₁
  obtain ⟨d₂, _, h₂⟩ := circuitToZX_denote_circuitUnitary c₂
  have hkey : (circuitUnitary c₁).val = (d₁⁻¹ * (s * d₂)) • (circuitUnitary c₂).val := by
    rw [← smul_smul, ← smul_smul, ← h₂, ← hden, h₁, smul_smul, inv_mul_cancel₀ hd₁, one_smul]
  have hu : (d₁⁻¹ * (s * d₂)) * (starRingEnd ℂ) (d₁⁻¹ * (s * d₂)) = 1 :=
    mul_conj_eq_one_of_unitary_smul _ (circuitUnitary c₁).2 (circuitUnitary c₂).2 hkey
  rw [unitaryDenote_eq_channel, unitaryDenote_eq_channel]
  apply unitaryChannel_eq_of_conjugate
  rw [hkey, conjugate_smul_unit _ hu]

/-- The ZX translation of `Circuit.par c₁ c₂` is ZX equivalent to the tensor of the
    translations of `c₁` and `c₂`. -/
theorem circuitToZX_par {m k : ℕ} (c₁ : Circuit m) (c₂ : Circuit k) :
    circuitToZX (c₁.par c₂) ≃zx ZXDiagram.tensor (circuitToZX c₁) (circuitToZX c₂) := by
  obtain ⟨d, hd, h⟩ := circuitToZX_denote_circuitUnitary (c₁.par c₂)
  obtain ⟨d₁, hd₁, h₁⟩ := circuitToZX_denote_circuitUnitary c₁
  obtain ⟨d₂, hd₂, h₂⟩ := circuitToZX_denote_circuitUnitary c₂
  have h12 : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
  refine ⟨d * (d₁ * d₂)⁻¹, mul_ne_zero hd (inv_ne_zero h12), ?_⟩
  rw [h, circuitUnitary_par, tensorUnitary_val]
  change _ = _ • tensorMatrix (circuitToZX c₁).denote (circuitToZX c₂).denote
  rw [h₁, h₂, tensorMatrix_smul_left, tensorMatrix_smul_right, smul_smul, smul_smul]
  congr 1
  field_simp

end CatCrypt.Quantum.CircuitToZX
