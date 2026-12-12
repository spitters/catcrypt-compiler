/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrunchRound
public import CatCrypt.Quantum.Optimization.PhasePolyQ

/-!
# Phase folding in front of a stage of the Qrunch round

A stage of the round `QrunchRound.round` is a map `Circuit n → Resynth n`. `foldStage stage`
runs `stage` on the phase-folded circuit `PhasePolyQ.phasePolyQPass c`: every diagonal rotation
(`T`, `T†`, `S`, `Z`, `RzQ` at a rational multiple of `π`) is carried backwards as the phase
of a parity through CNOTs, rotations and gates on other wires, and added to the earlier rotation
of the same parity. Rotations of one parity that a CNOT pair separates are merged, which the
commutation passes of Level 2 do not do.

The pass keeps the unitary of the circuit (`circuitUnitary_phasePolyQPass`), so a stage that
satisfies its bound satisfies it behind the pass, with the same phase and bound
(`stageBound_foldStage`). The pass changes diagonal rotations only: the gates of its output that
are not diagonal rotations are those of its input, in order (`filter_notRot_phasePolyQPass`),
so the CNOT count is unchanged (`cnotCount_phasePolyQPass`).

## Main definitions

* `notRot` — a gate is not a diagonal rotation.
* `foldStage` — a stage behind the phase-folding pass.

## Main results

* `circuitUnitary_phasePolyQPass` — the pass keeps the unitary matrix.
* `stageBound_foldStage` — `StageBound` transfers to the stage behind the pass.
* `filter_notRot_phasePolyQPass` — the pass keeps the gates that are not diagonal rotations.
* `cnotCount_phasePolyQPass` — the pass keeps the CNOT count.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.RzQGates
open CatCrypt.Quantum.Optimization.PhasePolyQ
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.Optimization (RoutingPerm.circuitUnitary)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount isCNOT)
open CatCrypt.Quantum.QrunchRound (StageBound)

namespace CatCrypt.Quantum.QrunchPhaseFold

variable {n : ℕ}

/-! ## The pass keeps the unitary, and a stage behind it its bound -/

/-- The phase-folding pass keeps the unitary matrix of the circuit. -/
theorem circuitUnitary_phasePolyQPass (c : Circuit n) :
    RoutingPerm.circuitUnitary (phasePolyQPass c) = RoutingPerm.circuitUnitary c := by
  rw [phasePolyQPass, emitRotsQ_circuitUnitary, foldPhases_circuitUnitary]
  exact Optimization.MatrixSound.circuitUnitary_ofList_circuitToList c

/-- The stage `stage` behind the phase-folding pass `phasePolyQPass`. -/
def foldStage (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  stage (phasePolyQPass c)

/-- A stage that satisfies its bound satisfies it behind the phase-folding pass. -/
theorem stageBound_foldStage {stage : Circuit n → Resynth n} (hS : StageBound stage) :
    StageBound (foldStage stage) := by
  intro c
  have h := hS (phasePolyQPass c)
  rw [circuitUnitary_phasePolyQPass] at h
  exact h

/-! ## The pass changes diagonal rotations only -/

/-- Whether a gate is not a diagonal rotation `T`, `T†`, `S`, `Z`, `Rz`, `RzQ`. -/
def notRot (g : Gate n) : Bool := (rotWire g).isNone

/-- A gate that the pass reads as a rotation is a diagonal rotation. -/
theorem notRot_of_isRzGateQ {g : Gate n} {q : Fin n} {a : AngleQ}
    (h : isRzGateQ g = some (q, a)) : notRot g = false := by
  cases g <;> simp_all [isRzGateQ, notRot, rotWire]

/-- A CNOT is not a diagonal rotation. -/
theorem notRot_of_isCNOT {g : Gate n} (h : isCNOT g = true) : notRot g = true := by
  cases g <;> simp_all [isCNOT, notRot, rotWire]

/-- Absorbing a rotation keeps the gates that are not diagonal rotations. -/
theorem filter_notRot_absorbBits : ∀ (acc : List (Gate n)) (r : ℕ) (a : AngleQ)
    (acc' : List (Gate n)), absorbBits r a acc = some acc' →
      acc'.filter notRot = acc.filter notRot := by
  intro acc
  induction acc with
  | nil =>
    intro r a acc' h
    simp [absorbBits] at h
  | cons g rest ih =>
    intro r a acc' h
    have key : ∀ r', Option.map (fun x => g :: x) (absorbBits r' a rest) = some acc' →
        acc'.filter notRot = (g :: rest).filter notRot := by
      intro r' h'
      obtain ⟨acc'', h₁, rfl⟩ := Option.map_eq_some_iff.1 h'
      simp only [List.filter_cons, ih r' a acc'' h₁]
    simp only [absorbBits] at h
    split at h
    · next q b hg =>
      split at h
      · obtain rfl := Option.some.inj h
        have h1 : notRot (Gate.RzQ q (PiLin.ofPi (b + a))) = false := rfl
        rw [List.filter_cons_of_neg (by simp [h1]),
          List.filter_cons_of_neg (by simp [notRot_of_isRzGateQ hg])]
      · exact key r h
    · split at h
      · exact key r h
      · split at h
        · exact key _ h
        · split at h
          · exact key r h
          · exact absurd h (by simp)

/-- One step of the fold keeps the gates that are not diagonal rotations. -/
theorem filter_notRot_foldStep (acc : List (Gate n)) (g : Gate n) :
    (foldStep acc g).filter notRot = (g :: acc).filter notRot := by
  unfold foldStep
  split
  · next q a hg =>
    cases h : absorbBits (2 ^ q.val) a acc with
    | none => rfl
    | some acc' =>
      rw [Option.getD_some, filter_notRot_absorbBits acc _ a acc' h,
        List.filter_cons_of_neg (by simp [notRot_of_isRzGateQ hg])]
  · rfl

/-- The fold keeps the gates that are not diagonal rotations, most recent first. -/
theorem filter_notRot_foldl_foldStep : ∀ (gs acc : List (Gate n)),
    (gs.foldl foldStep acc).filter notRot = (gs.reverse ++ acc).filter notRot := by
  intro gs
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [List.foldl_cons, ih, List.filter_append, filter_notRot_foldStep]
    simp

/-- Phase folding keeps the gates that are not diagonal rotations. -/
theorem filter_notRot_foldPhases (gs : List (Gate n)) :
    (foldPhases gs).filter notRot = gs.filter notRot := by
  rw [foldPhases, List.filter_reverse, filter_notRot_foldl_foldStep]
  simp

/-- The gates of a rational rotation are diagonal rotations. -/
theorem filter_notRot_rzqGatesTotal (q : Fin n) (a : AngleQ) :
    (rzqGatesTotal q a).filter notRot = [] := by
  unfold rzqGatesTotal rzqGates
  cases quarterTurns a with
  | none => rfl
  | some k =>
    simp only [Option.map_some, Option.getD_some, quarterGates]
    split_ifs <;> rfl

/-- Emitting a rotation keeps a gate that is not a diagonal rotation. -/
theorem filter_notRot_emitRotQ (g : Gate n) :
    (emitRotQ g).filter notRot = [g].filter notRot := by
  cases g with
  | RzQ q a =>
    simp only [emitRotQ]
    split
    · rw [filter_notRot_rzqGatesTotal]; rfl
    · rfl
  | _ => rfl

/-- Emitting the rotations keeps the gates that are not diagonal rotations. -/
theorem filter_notRot_emitRotsQ : ∀ gs : List (Gate n),
    (emitRotsQ gs).filter notRot = gs.filter notRot
  | [] => rfl
  | g :: gs => by
    rw [emitRotsQ, List.filter_append, filter_notRot_emitRotQ, filter_notRot_emitRotsQ gs]
    exact (List.filter_append [g] gs).symm

/-- **The pass changes diagonal rotations only**: the gates of the phase-folded circuit that are
not diagonal rotations are those of the circuit, in order. -/
theorem filter_notRot_phasePolyQPass (c : Circuit n) :
    (emitRotsQ (foldPhases (circuitToList c))).filter notRot =
      (circuitToList c).filter notRot := by
  rw [filter_notRot_emitRotsQ, filter_notRot_foldPhases]

/-- The CNOT count of a gate list is that of its gates that are not diagonal rotations. -/
theorem cnotCount_filter_notRot (l : List (Gate n)) :
    cnotCount (l.filter notRot) = cnotCount l := by
  unfold cnotCount
  rw [List.countP_filter]
  exact List.countP_congr fun g _ => by grind [notRot_of_isCNOT]

/-- **The pass keeps the CNOT count**: the gate list of the phase-folded circuit has as many
CNOTs as that of the circuit. -/
theorem cnotCount_phasePolyQPass (c : Circuit n) :
    cnotCount (emitRotsQ (foldPhases (circuitToList c))) = cnotCount (circuitToList c) := by
  rw [← cnotCount_filter_notRot, filter_notRot_phasePolyQPass, cnotCount_filter_notRot]

end CatCrypt.Quantum.QrunchPhaseFold
