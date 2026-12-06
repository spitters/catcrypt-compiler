/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPL
public import CatCrypt.Quantum.GateUnitarity
public import CatCrypt.Quantum.Optimization.UnitarySoundCapstone

/-!
# QPL lowering under the unitary-channel semantics

The QPL → Circuit lowering `QPL.toCircuit` is stated here against
`GateUnitarity.unitaryDenote`, the circuit semantics that sends a gate `g` to
the unitary channel `ρ ↦ U ρ U†` for `U = gateEmbedding g`.

`QPL.toCircuit` takes a proof that its argument is measurement-free, and
`XQPL.isMeasFree` is `False` on both `.meas` and `.fail`, so a lowered program
consists of `.ret` and `.gate` nodes only. `QPL.unitaryDenote` interprets that
fragment directly: `.gate g k` becomes the unitary channel of `g` bound to the
interpretation of `k`.

## Main definitions

* `QPL.unitaryDenote` — unitary-channel semantics of a measurement-free QPL
  program.

## Main theorems

* `QPL.toCircuit_unitaryDenote` — the lowering preserves `unitaryDenote`.
* `QPL.fullOptimize_toCircuit_unitaryDenote` — the composite of the lowering
  with `fullOptimize` at any optimization level preserves `unitaryDenote`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

open CatCrypt.Quantum CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QPLToCircuit CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.Optimization.FullOptimizer

noncomputable section

namespace CatCrypt.Quantum.QPL

namespace QPL

variable {n : ℕ}

/-! ## Unitary semantics of measurement-free QPL programs -/

/-- Unitary-channel semantics of a measurement-free QPL program.

    * `.ret a` denotes `QComp.qpure ()`.
    * `.gate g k` denotes `GateUnitarity.denoteGateU g` bound to the
      denotation of `k`, i.e. the channel `ρ ↦ U ρ U†` for `U = gateEmbedding g`
      followed by the rest of the program.

    The `.meas` and `.fail` cases are excluded by `XQPL.isMeasFree`, which is
    `False` on both. -/
def unitaryDenote : (p : QPL n Unit) → p.isMeasFree → QComp (2 ^ n) Unit
  | .ret _, _ => QComp.qpure ()
  | .gate g k, h =>
      QComp.qbind (GateUnitarity.denoteGateU g) (fun _ => (QPL.unitaryDenote k) h)
  | .fail, h => absurd h id

@[simp]
theorem unitaryDenote_ret (a : Unit) (h : (XQPL.ret a : QPL n Unit).isMeasFree) :
    (QPL.unitaryDenote (XQPL.ret a : QPL n Unit)) h = QComp.qpure () := by
  cases a; rfl

@[simp]
theorem unitaryDenote_gate (g : Gate n) (k : QPL n Unit)
    (h : (XQPL.gate g k).isMeasFree) :
    (QPL.unitaryDenote (XQPL.gate g k)) h =
      QComp.qbind (GateUnitarity.denoteGateU g) (fun _ => k.unitaryDenote h) :=
  rfl

/-- A one-gate program denotes the unitary channel of that gate. -/
theorem unitaryDenote_gate_ret (g : Gate n)
    (h : (XQPL.gate g (XQPL.ret ())).isMeasFree) :
    (QPL.unitaryDenote (XQPL.gate g (XQPL.ret ()))) h = GateUnitarity.denoteGateU g := by
  rw [unitaryDenote_gate]
  have hf : (fun (_ : Unit) => (QPL.unitaryDenote (XQPL.ret () : QPL n Unit)) h) =
      QComp.qpure := funext fun () => rfl
  rw [hf, QComp.qbind_qpure]

/-- The Bell-pair preparation program denotes the unitary channel of the product
    `U_CNOT · U_H` of the two gate embeddings. -/
theorem prepareBell_unitaryDenote :
    prepareBell.unitaryDenote prepareBell_isMeasFree =
      unitaryChannel (GateUnitarity.gateEmbedding_unitaryGroup (Gate.CNOT 0 1) *
        GateUnitarity.gateEmbedding_unitaryGroup (Gate.H 0)) := by
  show QComp.qbind (GateUnitarity.denoteGateU (Gate.H 0))
      (fun _ => (QPL.unitaryDenote (XQPL.gate (Gate.CNOT 0 1) (XQPL.ret ())))
        prepareBell_isMeasFree) = _
  simp only [unitaryDenote_gate_ret _ prepareBell_isMeasFree]
  exact GateUnitarity.denoteGateU_compose _ _

/-! ## Shape of the lowering -/

/-- `toCircuit` sends `.ret` to the empty circuit. -/
theorem toCircuit_ret (a : Unit) (h : (XQPL.ret a : QPL n Unit).isMeasFree) :
    (QPL.toCircuit (XQPL.ret a : QPL n Unit)) h = Circuit.empty := by
  cases a; rfl

/-- `toCircuit` sends `.gate g k` to the single-gate circuit for `g` in sequence
    with the lowering of `k`. -/
theorem toCircuit_gate (g : Gate n) (k : QPL n Unit)
    (h : (XQPL.gate g k).isMeasFree) :
    (QPL.toCircuit (XQPL.gate g k)) h = Circuit.seq (Circuit.single g) (k.toCircuit h) :=
  rfl

/-! ## Lowering preserves the unitary semantics -/

/-- The QPL → Circuit lowering preserves the unitary-channel semantics: the
    circuit `p.toCircuit h` denotes the same channel as the source program `p`. -/
theorem toCircuit_unitaryDenote (p : QPL n Unit) (h : p.isMeasFree) :
    GateUnitarity.unitaryDenote (p.toCircuit h) = p.unitaryDenote h := by
  induction p with
  | custom e => exact e.elim
  | ret a => cases a; rfl
  | gate g k ih =>
    rw [toCircuit_gate, GateUnitarity.unitaryDenote_seq,
      GateUnitarity.unitaryDenote_single, unitaryDenote_gate]
    congr 1
    funext _
    exact ih h
  | meas i kt kf => exact absurd h (by simp [XQPL.isMeasFree])
  | fail => exact absurd h id

/-! ## Composition with the circuit optimizer -/

/-- Source-to-optimized-circuit preservation: lowering a measurement-free QPL
    program and then running `fullOptimize` at any level yields a circuit whose
    unitary-channel semantics is that of the source program. -/
theorem fullOptimize_toCircuit_unitaryDenote (level : OptLevel)
    (p : QPL n Unit) (h : p.isMeasFree) :
    GateUnitarity.unitaryDenote (fullOptimize level (p.toCircuit h)) =
      p.unitaryDenote h := by
  have hopt : GateUnitarity.unitaryDenote (p.toCircuit h) =
      GateUnitarity.unitaryDenote (fullOptimize level (p.toCircuit h)) :=
    Optimization.UnitarySoundCapstone.fullOptimize_unitaryCorrect level _
  exact hopt.symm.trans (toCircuit_unitaryDenote p h)

end QPL

end CatCrypt.Quantum.QPL

end

/-- info: 'CatCrypt.Quantum.QPL.QPL.toCircuit_unitaryDenote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CatCrypt.Quantum.QPL.QPL.toCircuit_unitaryDenote

/--
info: 'CatCrypt.Quantum.QPL.QPL.fullOptimize_toCircuit_unitaryDenote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CatCrypt.Quantum.QPL.QPL.fullOptimize_toCircuit_unitaryDenote

/-- info: 'CatCrypt.Quantum.QPL.QPL.prepareBell_unitaryDenote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CatCrypt.Quantum.QPL.QPL.prepareBell_unitaryDenote
