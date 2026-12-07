/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.GottesmanKnill

/-!
# Deciding Gottesman–Knill conjugations

Equality of signed Pauli strings is decided field by field: the phase in `ZMod 4` and the bit
vectors `x z : Fin n → ZMod 2`. With this instance, `decide` evaluates
`PauliStr.conjCircuit` on a concrete circuit, and `gottesman_knill` turns the result into the
matrix identity `U_C P U_C† = Q.mat`.

The examples are Clifford triples of the graph-state examples of Heisenberg-Logic
(Cho, Rand et al.), with the controlled-`Z` gate written as `H_t CNOT(c, t) H_t`:

* `conj_cz_X0`: `CZ` maps `X ⊗ I` to `X ⊗ Z`;
* `graphState3_gen0`, `graphState3_gen1`, `graphState3_gen2`: the circuit that prepares the
  graph state of the path `0 - 1 - 2` (Hadamard on each qubit, then `CZ(0,1)` and `CZ(1,2)`)
  maps `Z_v` to the stabilizer generator `X_v Z_{N(v)}`.

## Main definitions

* `instDecidableEqPauliStr` — decidable equality of Pauli strings.

## Main results

* `PauliStr.ext_iff` — two Pauli strings are equal iff their phases and bit vectors are.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix)

namespace CatCrypt.Quantum.GottesmanKnill

variable {n : ℕ}

/-- Two Pauli strings are equal iff their phases and their `X` and `Z` bit vectors are. -/
theorem PauliStr.ext_iff {P Q : PauliStr n} :
    P = Q ↔ P.ph = Q.ph ∧ P.x = Q.x ∧ P.z = Q.z := by
  cases P; cases Q; simp

/-- Equality of Pauli strings, decided field by field. -/
instance instDecidableEqPauliStr : DecidableEq (PauliStr n) :=
  fun _ _ => decidable_of_iff _ PauliStr.ext_iff.symm

/-! ## A controlled-`Z` triple -/

/-- The controlled-`Z` gate on qubits `c` and `t` as `H_t CNOT(c, t) H_t`. -/
def czGates (c t : Fin n) : List (Gate n) := [.H t, .CNOT c t, .H t]

/-- `CZ` maps `X ⊗ I` to `X ⊗ Z`. -/
theorem conj_cz_X0 :
    listMatrix (czGates (0 : Fin 2) 1) * (⟨0, ![1, 0], ![0, 0]⟩ : PauliStr 2).mat
        * (listMatrix (czGates (0 : Fin 2) 1))ᴴ
      = (⟨0, ![1, 0], ![0, 1]⟩ : PauliStr 2).mat := by
  have h : (⟨0, ![1, 0], ![0, 0]⟩ : PauliStr 2).conjCircuit (czGates 0 1)
      = ⟨0, ![1, 0], ![0, 1]⟩ := by decide
  rw [gottesman_knill _ _ (by simp [czGates, IsHSC]), h]

/-! ## The graph state of the path on three qubits -/

/-- The circuit preparing the graph state of the path `0 - 1 - 2` from `|000⟩`: a Hadamard
gate on each qubit, then `CZ(0,1)` and `CZ(1,2)`. -/
def graphState3 : List (Gate 3) := [.H 0, .H 1, .H 2] ++ czGates 0 1 ++ czGates 1 2

/-- The graph-state circuit consists of `H` and `CNOT` gates. -/
theorem graphState3_isHSC : ∀ g ∈ graphState3, IsHSC g := by
  simp [graphState3, czGates, IsHSC]

/-- The graph-state circuit maps `Z₀` to `X₀ Z₁`. -/
theorem graphState3_gen0 :
    listMatrix graphState3 * (⟨0, ![0, 0, 0], ![1, 0, 0]⟩ : PauliStr 3).mat
        * (listMatrix graphState3)ᴴ
      = (⟨0, ![1, 0, 0], ![0, 1, 0]⟩ : PauliStr 3).mat := by
  have h : (⟨0, ![0, 0, 0], ![1, 0, 0]⟩ : PauliStr 3).conjCircuit graphState3
      = ⟨0, ![1, 0, 0], ![0, 1, 0]⟩ := by decide
  rw [gottesman_knill _ _ graphState3_isHSC, h]

/-- The graph-state circuit maps `Z₁` to `Z₀ X₁ Z₂`. -/
theorem graphState3_gen1 :
    listMatrix graphState3 * (⟨0, ![0, 0, 0], ![0, 1, 0]⟩ : PauliStr 3).mat
        * (listMatrix graphState3)ᴴ
      = (⟨0, ![0, 1, 0], ![1, 0, 1]⟩ : PauliStr 3).mat := by
  have h : (⟨0, ![0, 0, 0], ![0, 1, 0]⟩ : PauliStr 3).conjCircuit graphState3
      = ⟨0, ![0, 1, 0], ![1, 0, 1]⟩ := by decide
  rw [gottesman_knill _ _ graphState3_isHSC, h]

/-- The graph-state circuit maps `Z₂` to `Z₁ X₂`. -/
theorem graphState3_gen2 :
    listMatrix graphState3 * (⟨0, ![0, 0, 0], ![0, 0, 1]⟩ : PauliStr 3).mat
        * (listMatrix graphState3)ᴴ
      = (⟨0, ![0, 0, 1], ![0, 1, 0]⟩ : PauliStr 3).mat := by
  have h : (⟨0, ![0, 0, 0], ![0, 0, 1]⟩ : PauliStr 3).conjCircuit graphState3
      = ⟨0, ![0, 0, 1], ![0, 1, 0]⟩ := by decide
  rw [gottesman_knill _ _ graphState3_isHSC, h]

end CatCrypt.Quantum.GottesmanKnill
