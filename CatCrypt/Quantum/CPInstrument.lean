/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.CPInstrument
public import CatCrypt.Quantum.InstrumentTensor
public import CatCrypt.Quantum.GateUnitarity
public import CatCrypt.Crypto.Bridges.IrisBridge.QuantumSep

/-!
# Circuits denote completely positive instruments

`CPComp` and its monad structure are re-exported from
`CatCryptCore.Quantum.CPInstrument`. This module adds the unitary denotation of a
circuit as a `CPComp`.

## Main results

* `unitaryDenote_branch_isCPMap` — every branch of a circuit's unitary denotation
  is completely positive.
* `cpUnitaryDenote` — that denotation as a `CPComp`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder ENNReal
open Matrix

noncomputable section

namespace CatCrypt.Quantum

open CatCrypt.Crypto.UCMonad.DiamondDominates (qbind_branch_isCPMap)

/-! ## Circuits denote completely positive instruments -/

section Circuit

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.UnitaryChannel

variable {n : ℕ}

/-- Each branch of a gate's unitary denotation is conjugation by the gate's
unitary embedding, hence completely positive. -/
theorem denoteGateU_branch_isCPMap (g : Gate n) (u : Unit) :
    IsCPMap ((denoteGateU g).branch u) :=
  isCPMap_conj (gateEmbedding g) _ fun _ => rfl

/-- Every branch of the unitary denotation of a circuit is completely
positive. -/
theorem unitaryDenote_branch_isCPMap (c : Circuit n) (u : Unit) :
    IsCPMap ((unitaryDenote c).branch u) := by
  induction c generalizing u with
  | empty => exact qpure_branch_isCPMap () u
  | gate g c ih =>
    exact qbind_branch_isCPMap _ _ (denoteGateU_branch_isCPMap g)
      (fun _ => ih) u
  | seq c₁ c₂ ih₁ ih₂ =>
    exact qbind_branch_isCPMap _ _ ih₁ (fun _ => ih₂) u

/-- The unitary denotation of a circuit as a completely positive
instrument. -/
def cpUnitaryDenote (c : Circuit n) : CPComp (2 ^ n) Unit :=
  CPComp.mk' (unitaryDenote c) (unitaryDenote_branch_isCPMap c)

@[simp]
theorem cpUnitaryDenote_toQComp (c : Circuit n) :
    (cpUnitaryDenote c).toQComp = unitaryDenote c :=
  CPComp.toQComp_mk' _ _

end Circuit

end CatCrypt.Quantum

end
