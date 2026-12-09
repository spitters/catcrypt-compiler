/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.CommuteCancel
public import CatCrypt.Quantum.ControlledGates
public import CatCrypt.Quantum.Optimization.QPass

/-!
# The CZ basis

Rewriting of `CNOT` into `H; CZ; H` as a verified pass.

## Main definitions

* `cxToCz`, `czBasisGates` — the rewriting of one gate and of a gate list.
* `toCZBasis` — the pass on circuits.
* `czBasisCancel` — `toCZBasis` followed by `commuteCancel`.

## Main results

* `listM_czBasisGates` — the rewriting preserves the matrix of a gate list. A degenerate
  `CNOT c c` embeds as the identity, as does `H c; CZ c c; H c`, so the theorem needs no
  hypothesis `c ≠ t`.
* `noCNOT_czBasisGates` — the output contains no `CNOT`.
* `length_czBasisGates`, `gateCount_toCZBasis` — the length grows by twice the number of
  `CNOT`s, hence at most threefold.
* `czBasisCancel_example` — two `CNOT`s with a common target become four gates.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.CZBasis

open scoped Matrix
open CatCrypt.Quantum (QPass)
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.Optimization.CommuteCancel
open CatCrypt.Quantum.Optimization.MatrixSound
open CatCrypt.Quantum.Optimization.RoutingPerm (circuitUnitary)

variable {n : ℕ}

/-- A `CNOT` becomes `H t; CZ c t; H t`; every other gate is unchanged. -/
def cxToCz : Gate n → List (Gate n)
  | .CNOT c t => [.H t, .CZ c t, .H t]
  | g => [g]

/-- The rewriting of a gate list. -/
def czBasisGates (l : List (Gate n)) : List (Gate n) := l.flatMap cxToCz

/-- Whether a gate is a `CNOT`. -/
def isCnot : Gate n → Bool
  | .CNOT _ _ => true
  | _ => false

/-- The number of `CNOT`s in a gate list. -/
def cnotCount (l : List (Gate n)) : ℕ := l.countP isCnot

noncomputable section

/-- The matrix of the rewriting of one gate. -/
theorem listM_cxToCz (g : Gate n) : listM (cxToCz g) = gateEmbedding g := by
  cases g
  case CNOT c t =>
    by_cases h : c = t
    · subst h
      simp [cxToCz, listM_cons, listM_nil, gateEmbedding,
        ControlledGates.embedGate1_hadamard_mul_self]
    · simp only [cxToCz, listM_cons, listM_nil, gateEmbedding, h, dite_false, one_mul]
      rw [ControlledGates.hadamard_czGate_hadamard h]
  all_goals simp [cxToCz, listM_single]

/-- The rewriting preserves the matrix of a gate list. -/
theorem listM_czBasisGates (l : List (Gate n)) : listM (czBasisGates l) = listM l := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [czBasisGates, List.flatMap_cons, listM_append, ← czBasisGates, ih, listM_cxToCz,
      listM_cons]

/-- The output of the rewriting contains no `CNOT`. -/
theorem noCNOT_czBasisGates (l : List (Gate n)) : ∀ g ∈ czBasisGates l, isCnot g = false := by
  induction l with
  | nil => simp [czBasisGates]
  | cons g l ih =>
    intro x hx
    rw [czBasisGates, List.flatMap_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · cases g <;> simp only [cxToCz, List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        grind [isCnot]
    · exact ih x hx

/-- The output of the rewriting has no `CNOT`, counted. -/
theorem cnotCount_czBasisGates (l : List (Gate n)) : cnotCount (czBasisGates l) = 0 := by
  unfold cnotCount
  rw [List.countP_eq_zero]
  intro g hg
  simp [noCNOT_czBasisGates l g hg]

/-- The rewriting lengthens the list by two gates per `CNOT`. -/
theorem length_czBasisGates (l : List (Gate n)) :
    (czBasisGates l).length = l.length + 2 * cnotCount l := by
  induction l with
  | nil => simp [czBasisGates, cnotCount]
  | cons g l ih =>
    rw [czBasisGates, List.flatMap_cons, List.length_append, ← czBasisGates, ih]
    cases g <;> simp [cxToCz, cnotCount, List.countP_cons, isCnot] <;> omega

/-- The rewriting at most triples the gate count. -/
theorem length_czBasisGates_le (l : List (Gate n)) :
    (czBasisGates l).length ≤ 3 * l.length := by
  have h : cnotCount l ≤ l.length := List.countP_le_length
  rw [length_czBasisGates]
  omega

/-- The pass on circuits: rewrite the gate list of the circuit. -/
def czBasisCircuit (c : Circuit n) : Circuit n :=
  Circuit.ofList (czBasisGates (circuitToList c))

/-- The rewriting of a circuit preserves its unitary. -/
theorem czBasisCircuit_matrixCorrect : MatrixCorrect (czBasisCircuit : Circuit n → Circuit n) := by
  intro c
  have hl : listU (czBasisGates (circuitToList c)) = listU (circuitToList c) :=
    Subtype.ext (listM_czBasisGates _)
  unfold czBasisCircuit
  rw [circuitUnitary_ofList_eq_listU, hl, ← circuitUnitary_ofList_eq_listU,
    circuitUnitary_ofList_circuitToList c]

/-- The rewriting of `CNOT` into the CZ basis as a verified pass. -/
def toCZBasis : QPass n where
  transform := czBasisCircuit
  correct := fun c => unitaryDenote_eq_of_circuitUnitary_eq (czBasisCircuit_matrixCorrect c).symm

/-- The gate count of the rewritten circuit is the input's plus twice its number of
    `CNOT`s. -/
theorem gateCount_toCZBasis (c : Circuit n) :
    (toCZBasis.transform c).gateCount = c.gateCount + 2 * cnotCount (circuitToList c) := by
  change (Circuit.ofList (czBasisGates (circuitToList c))).gateCount = _
  rw [gateCount_ofList, length_czBasisGates, circuitToList_length]

/-- The rewritten circuit has at most three times the gates of the input. -/
theorem gateCount_toCZBasis_le (c : Circuit n) :
    (toCZBasis.transform c).gateCount ≤ 3 * c.gateCount := by
  change (Circuit.ofList (czBasisGates (circuitToList c))).gateCount ≤ _
  rw [gateCount_ofList, ← circuitToList_length]
  exact length_czBasisGates_le _

/-- `commuteCancel` as a `QPass`. -/
def commuteCancelPass : QPass n where
  transform := commuteCancel
  correct := fun c => (unitaryDenote_commuteCancel c).symm

/-- Rewrite into the CZ basis, then cancel adjacent inverse gates. -/
def czBasisCancel : QPass n := toCZBasis.compose commuteCancelPass

end

/-- Two `CNOT`s with a common target become four gates: the `H` gates between the two
    `CZ`s cancel. The proof evaluates both sides; it is a test, not a bridge between two
    definitions. -/
theorem czBasisCancel_example :
    circuitToList (czBasisCancel.transform
        (Circuit.ofList ([Gate.CNOT 0 2, Gate.CNOT 1 2] : List (Gate 3))))
      = [Gate.H 2, Gate.CZ 0 2, Gate.CZ 1 2, Gate.H 2] := by
  rfl

end CatCrypt.Quantum.Optimization.CZBasis
