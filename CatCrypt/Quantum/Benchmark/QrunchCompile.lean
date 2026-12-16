/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.ResynthLevel
public import CatCrypt.Quantum.QrunchPhaseFold
public import CatCrypt.Quantum.QrunchSwapAbsorb
public import CatCrypt.Quantum.Optimization.WinTable
public import CatCrypt.Quantum.Optimization.WinGather

/-!
# The compiler executable of the Qrunch bridge

`lake exe catq-compile` reads an OpenQASM 2 file as qelib1 statements
(`OpenQASMBytes.importQB`), raises each expanded Toffoli and controlled phase to its statement
(`QrunchRaise.raiseQ`), cancels its Toffoli and controlled-phase statements as blocks
(`QrunchBlock.blockCancelQ`), raises each `cx a b; cx b a; cx a b` to `swap a b` when it elides
swaps (`QrunchSwapRaise.raiseSwapWhen`), rewrites each `cx a b` followed, across statements it
commutes with, by `cx b a` into `swap a b; cx a b` (`QrunchSwapAbsorb.absorbSwapWhen`), elides
its `swap` statements into an output permutation (`SwapElide.elideQ`), snaps its angles
(`AngleSnap.snapQ`) and iterates the round
`QrunchRound.round` of the pipeline to a fixed point (`QrunchRound.compileQGates`). A round
lowers the statements
(`OpenQASMImport.lowerQ`), runs one level of the optimizer (`levelStage`): `1` and `2` are
`fullOptimize .Level1` and `fullOptimize .Level2` (`PassPipeline.levelPasses`), `2r` is the
resynthesis level `ResynthLevel.resynthAt`: Level 2, then the KAK pass and the ZYZ pass at the
fits of `QrunchFit`, then the three-wire pass `WinRunStage.runStage3`, which replaces each run
of a window on three wires by its phase-polynomial resynthesis (`PhasePoly3.ppCand3With`) when
the local ball checker bounds it and the pair and T-cost guards keep it. The three-wire pass
runs twice, on the gates gathered into windows (`WinGather.gatherStage`) and on the gates as
they are, and the round keeps the result with fewer CX, then fewer gates
(`WinGather.minStageOn`). At `2r` the round iteration runs three times, once at this stage,
once at the stage whose three-wire pass runs only on the gathered gates (`levelStageG`) and once
at the stage whose three-wire pass runs only on the gates as they are (`levelStageU`), and the
executable keeps the whole run whose output is best (`compileQGatesMin`, `minOut`). At `2`
and `2r` the
level runs on the phase-folded circuit
(`QrunchPhaseFoldX.foldStageX`, the fold `QrunchPhaseFoldX.foldPhasesX`, then
`PhasePolyQ.emitRotsQ`): rotations of one parity that CNOTs, `CZ` gates, or `X` and `Y` gates
on the parity separate are merged, the unitary is kept up to the phase of the fold
(`QrunchPhaseFoldX.stageBound_foldStageX`), and so are the CNOT count
(`QrunchPhaseFoldX.cnotCount_emitRotsQ_foldPhasesX`) and an upper bound on the T-cost
(`QrunchPhaseFoldX.tCostG_emitRotsQ_foldPhasesX`). It translates the result
to the Qrunch basis `{rx, ry, cx, p}`
(`QrunchBasis.toQelib`, then `QrunchFuse.fuseQ`, the backward commutation pass
`QrunchCommute.commuteQ`, the Pauli frame pass `QrunchFuse.pauliQ` and `fuseQ` again). The
iteration runs further rounds while a round lowers the CX count of its input, or keeps it and
lowers the statement count, at most `--rounds k` rounds (8 by default), and returns the best
iterate (`QrunchRound.better_runRounds`). The executable writes it with `printQelib`. It refuses
a file with several `qreg` declarations or with an operand of another register
(`registerError?`), and a gate statement whose operands repeat (`operandsDistinct`).

The answer line reports the phase that relates the qelib1 matrices of input and output, the
sum of the exact phases of the rounds (`QrunchRound.sumPhase`), the bound, the snap bound plus
the sum of the bounds of the rounds (`QrunchRound.sumEps`), and the output permutation. By the
compile theorem `QrunchRound.norm_compileQGates_sub_le` the qelib1 matrix of the input is within
the bound of the output permutation after the phase times the qelib1 matrix of the output, in
the `ℓ²` operator norm, at every level whose stage satisfies `QrunchRound.StageBound`: `2r`
with `--check` (`stageBound_levelStage_l2r`, `stageBound_levelStageG_l2r`,
`stageBound_levelStageU_l2r`) and `2`, with bound `0` for the rounds
(`stageBound_levelStage_l2`); for the best of the three runs at `2r` the bound holds
by `norm_compileQGatesMin_absorbSwapQ_sub_le`.

`catq-compile <in.qasm> <out.qasm> [level] [--check] [--no-elide] [--no-snap] [--rounds k]
[--cost cx-stmts|tcost-stmts|volume]` compiles one file (`2r` by default); `--no-elide` and
`--no-snap` turn off swap elision and angle snapping. `--cost tcost-stmts` (also `t`) and
`--cost volume` (`Objective.tFirst`) order the
iterates by the statement T-cost (`stmtTCost`) first
(`QrunchRound.BetterC`) and keeps the input when the first round raises its T-cost
(`QrunchRound.tCost_runRounds_le`), and at `2r` guards the fits by the T-cost
(`ResynthLevel.tGuardFit`, `ResynthLevel.tGuardZFit`): a block or run is replaced by its
template only when the template does not raise its T-cost (`ResynthLevel.tCostG_resynthT_out_le`);
`--cost cx-stmts` (also `cx`), the default, orders by the `cx` statements (`QrunchFuse.cxCount`),
then the statements, and runs the fits unguarded. At `2r`,
`--check` runs `resynthAt` at the checked fits and reports its bound;
without it `resynthAt` runs at the unchecked fits, which replace the same blocks and runs when
every fit passes the checker, and the bound is reported as `unchecked`. `--rounds 1` runs one
round. `catq-compile --serve` reads request lines from standard input and answers each with
one line, so a caller pays the start-up of the executable once.

`--win-table <file>` reads an untrusted table of replacements for the runs of three-wire windows
(`WinTable.parseTable`, format in `WinTable`) and runs the level `2r` with the three-wire pass
`WinTable.tableStage3` (`levelStageT`): a run is replaced by the candidate of
`PhasePoly3.ppCand3With true` or by its table entry, whichever has fewer CNOTs, each under the
guards of `runStage3`, and only when `checkLocal 3` bounds it under `epsGuard runEpsMax`
(`stageBound_levelStageT_l2r`, `stagePairs_levelStageT_l2r`); the gathered run uses
`levelStageTG` (`stageBound_levelStageTG_l2r`) and the ungathered run
`levelStageTU` (`stageBound_levelStageTU_l2r`). `--dump-windows <file>` writes
the runs of every round that the current sources do not shorten, with their keys
(`WinTable.dumpLines`), for a bridge that fills the table. A `--route` request does not read
these flags.

## Main definitions

* `Level` — the levels the executable runs: `1`, `2`, `2r`.
* `level2Stage` — the stage of Level 2 without phase folding.
* `levelStage` — the stage of a round at a level.
* `levelStageT` — the stage of a round at a level with a window table.
* `levelStageG`, `levelStageTG` — the stages of a round with the gathered three-wire pass.
* `levelStageU`, `levelStageTU` — the stages of a round with the ungathered three-wire pass.
* `minOut`, `compileQGatesMin` — the best of several whole runs.
* `operandsDistinct`, `registerError?` — the checks of the reader.
* `compileFile` — one file to the compiled program, its CNOT counts and times.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Benchmark.QrunchCompile

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount)
open CatCrypt.Quantum.Synthesis.KAKFloat (piLinF piF)
open CatCrypt.Quantum.Synthesis.QrunchFit (roundQ)
open CatCrypt.Quantum.Optimization.ResynthLevel

/-- A rational `q ≥ 0` as the decimal upper bound `⌈q·10¹⁸⌉e-18`. -/
def epsString (q : ℚ) : String := s!"{⌈q * 10 ^ 18⌉}e-18"

/-- A permutation of the qubits as `π 0,π 1,…,π (n-1)`, or `-` on no qubits. -/
def permString {n : ℕ} (σ : Equiv.Perm (Fin n)) : String :=
  if n = 0 then "-" else ",".intercalate ((List.finRange n).map fun q => toString (σ q).val)

/-- Force `f ()` between two clock reads: its value and the elapsed microseconds. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  pure (a, (t1 - t0) / 1000)

/-- The levels of the executable: `fullOptimize .Level1`, `fullOptimize .Level2` and the
resynthesis level `ResynthLevel.resynth`, the last two behind phase folding. -/
inductive Level where
  /-- `fullOptimize .Level1`. -/
  | l1
  /-- Phase folding, then `fullOptimize .Level2`. -/
  | l2
  /-- Phase folding, then the resynthesis level `resynth`: Level 2, then the checked KAK and
  ZYZ passes. -/
  | l2r
  deriving DecidableEq

/-- The level named by a request argument: `1`, `2` or `2r`. -/
def Level.ofString? : String → Option Level
  | "1" => some .l1
  | "2" => some .l2
  | "2r" => some .l2r
  | _ => none

/-- The fit pair of `resynthAt`: the checked fits of `resynth` when `check`, else the unchecked
fits `qrunchFitUnchecked`, `qrunchZFitUnchecked`, both under the T-cost guard `tSafe`
(`tGuardFit`, `tGuardZFit`). -/
def fits {n : ℕ} (check tSafe : Bool) :
    Synthesis.KAKPassSmall.BlockFit n Payload ×
      (Array Synthesis.ZYZPass.Axis → Synthesis.ZYZPass.ZFit n Payload) :=
  if check then
    (tGuardFit tSafe Synthesis.QrunchFit.qrunchFitChecked,
      fun ax => tGuardZFit tSafe (Synthesis.QrunchFit.qrunchZFitChecked ax))
  else
    (tGuardFit tSafe Synthesis.QrunchFit.qrunchFitUnchecked,
      fun ax => tGuardZFit tSafe (Synthesis.QrunchFit.qrunchZFitUnchecked ax))

/-- The stage of Level 2 without phase folding, as a `Resynth` record: the gates of
`fullOptimize .Level2` in every stage and no payload. -/
def level2Stage {n : ℕ} (c : Circuit n) : Resynth n :=
  let l := level2Gates c
  ⟨l, l, [], l, []⟩

/-- `level2Stage` satisfies the bound `0` at the phase `0`
(`fullOptimize_level2_circuitUnitary`). -/
theorem stageBound_level2Stage {n : ℕ} : QrunchRound.StageBound (level2Stage (n := n)) := by
  open scoped Matrix.Norms.L2Operator in
  intro c
  simp [level2Stage, Resynth.phase, Resynth.eps, Resynth.payloads, listMatrix_level2Gates]

/-- The stage of a round at a level, as a `Resynth` record: at `1` the gates of
`fullOptimize .Level1` in every stage and no payload; at `2` `level2Stage` and at `2r`
`resynthAt` at `fits check tSafe`, then the better (`WinGather.minStageOn`) of
`WinRunStage.runStage3 tSafe` behind the window collection `WinGather.gatherStage 3` and
`WinRunStage.runStage3 tSafe` alone, both on one value of `resynthAt`, all on the
phase-folded circuit (`QrunchPhaseFoldX.foldStageX`). -/
def levelStage {n : ℕ} (level : Level) (check tSafe : Bool) (c : Circuit n) : Resynth n :=
  match level with
  | .l1 =>
    let l := OpenQASM.toGateList (Optimization.FullOptimizer.fullOptimize .Level1 c)
    ⟨l, l, [], l, []⟩
  | .l2 => QrunchPhaseFoldX.foldStageX level2Stage c
  | .l2r => QrunchPhaseFoldX.foldStageX
      (Optimization.WinGather.minStageOn
        (fun s => Optimization.WinRunStage.runStage3 tSafe (Optimization.WinGather.gatherStage 3 s))
        (Optimization.WinRunStage.runStage3 tSafe)
        (resynthAt (fits check tSafe).1 (fits check tSafe).2)) c

/-- At the checked fits the resynthesis level satisfies its bound, guard on or off
(`norm_listMatrix_resynthT_sub_le`, `WinRunStage.stageBound_runStage3`,
`WinGather.stageBound_minStageOn`, `QrunchPhaseFoldX.stageBound_foldStageX`). -/
theorem stageBound_levelStage_l2r {n : ℕ} (tSafe : Bool) :
    QrunchRound.StageBound (n := n) (levelStage .l2r true tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX
    (Optimization.WinGather.stageBound_minStageOn (fun _ _ => rfl) (fun _ _ => rfl)
      (Optimization.WinRunStage.stageBound_runStage3 tSafe
        (Optimization.WinGather.stageBound_gatherStage 3 (norm_listMatrix_resynthT_sub_le tSafe)))
      (Optimization.WinRunStage.stageBound_runStage3 tSafe (norm_listMatrix_resynthT_sub_le tSafe)))

/-- The stage of a round at a level with the window table `tbl`: at `2r` `resynthAt` at
`fits check tSafe`, then the better (`WinGather.minStageOn`) of `WinTable.tableStage3 tSafe tbl`
behind `WinGather.gatherStage 3` and `WinTable.tableStage3 tSafe tbl` alone, both on one
value of `resynthAt`, behind the phase fold; at `1` and `2` `levelStage`. -/
def levelStageT {n : ℕ} (tbl : Optimization.WinTable.RunTable) (level : Level)
    (check tSafe : Bool) (c : Circuit n) : Resynth n :=
  match level with
  | .l2r => QrunchPhaseFoldX.foldStageX
      (Optimization.WinGather.minStageOn
        (fun s =>
          Optimization.WinTable.tableStage3 tSafe tbl (Optimization.WinGather.gatherStage 3 s))
        (Optimization.WinTable.tableStage3 tSafe tbl)
        (resynthAt (fits check tSafe).1 (fits check tSafe).2)) c
  | _ => levelStage level check tSafe c

/-- At the checked fits the resynthesis level with a window table satisfies its bound, for every
table (`WinTable.stageBound_tableStage3`, `WinGather.stageBound_minStageOn`). -/
theorem stageBound_levelStageT_l2r {n : ℕ} (tbl : Optimization.WinTable.RunTable)
    (tSafe : Bool) : QrunchRound.StageBound (n := n) (levelStageT tbl .l2r true tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX
    (Optimization.WinGather.stageBound_minStageOn (fun _ _ => rfl) (fun _ _ => rfl)
      (Optimization.WinTable.stageBound_tableStage3 tSafe tbl
        (Optimization.WinGather.stageBound_gatherStage 3 (norm_listMatrix_resynthT_sub_le tSafe)))
      (Optimization.WinTable.stageBound_tableStage3 tSafe tbl
        (norm_listMatrix_resynthT_sub_le tSafe)))

/-- The stage of Level 2 satisfies the bound `0` at the phase of the fold
(`stageBound_level2Stage`, `QrunchPhaseFoldX.stageBound_foldStageX`). -/
theorem stageBound_levelStage_l2 {n : ℕ} (check tSafe : Bool) :
    QrunchRound.StageBound (n := n) (levelStage .l2 check tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX stageBound_level2Stage

/-- The gathered stage of a round at a level: at `2r` `resynthAt` at `fits check tSafe`,
then `WinRunStage.runStage3 tSafe` behind the window collection `WinGather.gatherStage 3`
alone, on the phase-folded circuit (`QrunchPhaseFoldX.foldStageX`); at `1` and `2`
`levelStage`. -/
def levelStageG {n : ℕ} (level : Level) (check tSafe : Bool) (c : Circuit n) : Resynth n :=
  match level with
  | .l2r => QrunchPhaseFoldX.foldStageX
      (Optimization.WinRunStage.runStage3 tSafe
        (Optimization.WinGather.gatherStage 3
          (resynthAt (fits check tSafe).1 (fits check tSafe).2))) c
  | _ => levelStage level check tSafe c

/-- At the checked fits the gathered resynthesis level satisfies its bound, guard on or off
(`norm_listMatrix_resynthT_sub_le`, `WinGather.stageBound_gatherStage`,
`WinRunStage.stageBound_runStage3`, `QrunchPhaseFoldX.stageBound_foldStageX`). -/
theorem stageBound_levelStageG_l2r {n : ℕ} (tSafe : Bool) :
    QrunchRound.StageBound (n := n) (levelStageG .l2r true tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX
    (Optimization.WinRunStage.stageBound_runStage3 tSafe
      (Optimization.WinGather.stageBound_gatherStage 3 (norm_listMatrix_resynthT_sub_le tSafe)))

/-- The gathered stage of a round at a level with the window table `tbl`: at `2r`
`resynthAt` at `fits check tSafe`, then `WinTable.tableStage3 tSafe tbl` behind
`WinGather.gatherStage 3` alone, behind the phase fold; at `1` and `2` `levelStage`. -/
def levelStageTG {n : ℕ} (tbl : Optimization.WinTable.RunTable) (level : Level)
    (check tSafe : Bool) (c : Circuit n) : Resynth n :=
  match level with
  | .l2r => QrunchPhaseFoldX.foldStageX
      (Optimization.WinTable.tableStage3 tSafe tbl
        (Optimization.WinGather.gatherStage 3
          (resynthAt (fits check tSafe).1 (fits check tSafe).2))) c
  | _ => levelStage level check tSafe c

/-- At the checked fits the gathered resynthesis level with a window table satisfies its bound,
for every table (`WinTable.stageBound_tableStage3`, `WinGather.stageBound_gatherStage`). -/
theorem stageBound_levelStageTG_l2r {n : ℕ} (tbl : Optimization.WinTable.RunTable)
    (tSafe : Bool) : QrunchRound.StageBound (n := n) (levelStageTG tbl .l2r true tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX
    (Optimization.WinTable.stageBound_tableStage3 tSafe tbl
      (Optimization.WinGather.stageBound_gatherStage 3 (norm_listMatrix_resynthT_sub_le tSafe)))

/-- The ungathered stage of a round at a level: at `2r` `resynthAt` at `fits check tSafe`,
then `WinRunStage.runStage3 tSafe` on the gates as they are, on the phase-folded circuit
(`QrunchPhaseFoldX.foldStageX`); at `1` and `2` `levelStage`. -/
def levelStageU {n : ℕ} (level : Level) (check tSafe : Bool) (c : Circuit n) : Resynth n :=
  match level with
  | .l2r => QrunchPhaseFoldX.foldStageX
      (Optimization.WinRunStage.runStage3 tSafe
        (resynthAt (fits check tSafe).1 (fits check tSafe).2)) c
  | _ => levelStage level check tSafe c

/-- At the checked fits the ungathered resynthesis level satisfies its bound, guard on or off
(`norm_listMatrix_resynthT_sub_le`, `WinRunStage.stageBound_runStage3`,
`QrunchPhaseFoldX.stageBound_foldStageX`). -/
theorem stageBound_levelStageU_l2r {n : ℕ} (tSafe : Bool) :
    QrunchRound.StageBound (n := n) (levelStageU .l2r true tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX
    (Optimization.WinRunStage.stageBound_runStage3 tSafe (norm_listMatrix_resynthT_sub_le tSafe))

/-- The ungathered stage of a round at a level with the window table `tbl`: at `2r`
`resynthAt` at `fits check tSafe`, then `WinTable.tableStage3 tSafe tbl` on the gates as they
are, behind the phase fold; at `1` and `2` `levelStage`. -/
def levelStageTU {n : ℕ} (tbl : Optimization.WinTable.RunTable) (level : Level)
    (check tSafe : Bool) (c : Circuit n) : Resynth n :=
  match level with
  | .l2r => QrunchPhaseFoldX.foldStageX
      (Optimization.WinTable.tableStage3 tSafe tbl
        (resynthAt (fits check tSafe).1 (fits check tSafe).2)) c
  | _ => levelStage level check tSafe c

/-- At the checked fits the ungathered resynthesis level with a window table satisfies its
bound, for every table (`WinTable.stageBound_tableStage3`). -/
theorem stageBound_levelStageTU_l2r {n : ℕ} (tbl : Optimization.WinTable.RunTable)
    (tSafe : Bool) : QrunchRound.StageBound (n := n) (levelStageTU tbl .l2r true tSafe) :=
  QrunchPhaseFoldX.stageBound_foldStageX
    (Optimization.WinTable.stageBound_tableStage3 tSafe tbl
      (norm_listMatrix_resynthT_sub_le tSafe))

section Connectivity

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QrunchConnect (StagePairs gPairs gPairs_cons gatePairs stagePairs_resynthAt
  gPairs_level2Gates_subset circuitToList_ofList)
open CatCrypt.Quantum.QrunchPhaseFold (foldStage notRot filter_notRot_phasePolyQPass)
open CatCrypt.Quantum.Optimization.PhasePolyQ (phasePolyQPass rotWire emitRotsQ)

/-- The qubit pairs of a gate list are those of its gates that are not diagonal rotations. -/
theorem gPairs_filter_notRot {n : ℕ} (l : List (Gate n)) :
    gPairs (l.filter notRot) = gPairs l := by
  induction l with
  | nil => rfl
  | cons g l ih => cases g <;> simp [List.filter_cons, notRot, rotWire, gatePairs, ih]

/-- A stage that keeps connectivity keeps it behind the phase-folding pass
(`QrunchPhaseFold.filter_notRot_phasePolyQPass`). -/
theorem stagePairs_foldStage {n : ℕ} {stage : Circuit n → Resynth n} (hS : StagePairs stage) :
    StagePairs (foldStage stage) := by
  intro c
  have e : gPairs (circuitToList (phasePolyQPass c)) = gPairs (circuitToList c) := by
    rw [phasePolyQPass, circuitToList_ofList, ← gPairs_filter_notRot,
      filter_notRot_phasePolyQPass, gPairs_filter_notRot]
  exact fun p hp => e ▸ hS _ hp

/-- A stage that keeps connectivity keeps it behind the fold `QrunchPhaseFoldX.foldStageX`
(`QrunchPhaseFoldX.filter_notRot_emitRotsQ_foldPhasesX`). -/
theorem stagePairs_foldStageX {n : ℕ} {stage : Circuit n → Resynth n} (hS : StagePairs stage) :
    StagePairs (QrunchPhaseFoldX.foldStageX stage) := by
  intro c
  have e : gPairs (circuitToList (Circuit.ofList
      (emitRotsQ (QrunchPhaseFoldX.foldPhasesX (circuitToList c)).1))) =
      gPairs (circuitToList c) := by
    rw [circuitToList_ofList, ← gPairs_filter_notRot,
      QrunchPhaseFoldX.filter_notRot_emitRotsQ_foldPhasesX, gPairs_filter_notRot]
  exact fun p hp => e ▸
    hS (Circuit.ofList (emitRotsQ (QrunchPhaseFoldX.foldPhasesX (circuitToList c)).1)) hp

/-- The stage of Level 2 without phase folding keeps connectivity. -/
theorem stagePairs_level2Stage {n : ℕ} : StagePairs (level2Stage (n := n)) :=
  fun c => gPairs_level2Gates_subset c

/-- The stage of level `2` keeps connectivity, so
`QrunchSwapRaise.routed_compileQGates_raiseSwapQ` applies to it. -/
theorem stagePairs_levelStage_l2 {n : ℕ} (check tSafe : Bool) :
    StagePairs (n := n) (levelStage .l2 check tSafe) :=
  stagePairs_foldStageX stagePairs_level2Stage

/-- The stage of level `2r` keeps connectivity at every pair of fits, so
`QrunchSwapRaise.routed_compileQGates_raiseSwapQ` applies to it. -/
theorem stagePairs_levelStage_l2r {n : ℕ} (check tSafe : Bool) :
    StagePairs (n := n) (levelStage .l2r check tSafe) :=
  stagePairs_foldStageX
    (Optimization.WinGather.stagePairs_minStageOn (fun _ _ => rfl) (fun _ _ => rfl)
      (Optimization.WinRunStage.stagePairs_runStage3 tSafe
        (Optimization.WinGather.stagePairs_gatherStage 3 (stagePairs_resynthAt _ _)))
      (Optimization.WinRunStage.stagePairs_runStage3 tSafe (stagePairs_resynthAt _ _)))

/-- The stage of level `2r` with a window table keeps connectivity, for every table. -/
theorem stagePairs_levelStageT_l2r {n : ℕ} (tbl : Optimization.WinTable.RunTable)
    (check tSafe : Bool) : StagePairs (n := n) (levelStageT tbl .l2r check tSafe) :=
  stagePairs_foldStageX
    (Optimization.WinGather.stagePairs_minStageOn (fun _ _ => rfl) (fun _ _ => rfl)
      (Optimization.WinTable.stagePairs_tableStage3 tSafe tbl
        (Optimization.WinGather.stagePairs_gatherStage 3 (stagePairs_resynthAt _ _)))
      (Optimization.WinTable.stagePairs_tableStage3 tSafe tbl (stagePairs_resynthAt _ _)))

/-- The gathered stage of level `2r` keeps connectivity at every pair of fits. -/
theorem stagePairs_levelStageG_l2r {n : ℕ} (check tSafe : Bool) :
    StagePairs (n := n) (levelStageG .l2r check tSafe) :=
  stagePairs_foldStageX
    (Optimization.WinRunStage.stagePairs_runStage3 tSafe
      (Optimization.WinGather.stagePairs_gatherStage 3 (stagePairs_resynthAt _ _)))

/-- The gathered stage of level `2r` with a window table keeps connectivity, for every
table. -/
theorem stagePairs_levelStageTG_l2r {n : ℕ} (tbl : Optimization.WinTable.RunTable)
    (check tSafe : Bool) : StagePairs (n := n) (levelStageTG tbl .l2r check tSafe) :=
  stagePairs_foldStageX
    (Optimization.WinTable.stagePairs_tableStage3 tSafe tbl
      (Optimization.WinGather.stagePairs_gatherStage 3 (stagePairs_resynthAt _ _)))

/-- The ungathered stage of level `2r` keeps connectivity at every pair of fits. -/
theorem stagePairs_levelStageU_l2r {n : ℕ} (check tSafe : Bool) :
    StagePairs (n := n) (levelStageU .l2r check tSafe) :=
  stagePairs_foldStageX
    (Optimization.WinRunStage.stagePairs_runStage3 tSafe (stagePairs_resynthAt _ _))

/-- The ungathered stage of level `2r` with a window table keeps connectivity, for every
table. -/
theorem stagePairs_levelStageTU_l2r {n : ℕ} (tbl : Optimization.WinTable.RunTable)
    (check tSafe : Bool) : StagePairs (n := n) (levelStageTU tbl .l2r check tSafe) :=
  stagePairs_foldStageX
    (Optimization.WinTable.stagePairs_tableStage3 tSafe tbl (stagePairs_resynthAt _ _))

end Connectivity

/-- The number of rounds of a request and its other arguments: `--rounds k` gives `k`, else
`8`. -/
def roundsArg : List String → Option (ℕ × List String)
  | [] => some (8, [])
  | "--rounds" :: k :: rest => do
    let r ← k.toNat?
    let (_, l) ← roundsArg rest
    pure (r, l)
  | a :: rest => do
    let (r, l) ← roundsArg rest
    pure (r, a :: l)

/-! ## Checks of the reader

The importer `OpenQASMBytes.importQB` reads an operand `r[k]` as the qubit `k` whatever the
register `r`, and `OpenQASMImport.qregSize` gives the size of the first `qreg` declaration. A
source with several `qreg` declarations, or with an operand of a register other than the
declared one, is refused (`registerError?`), and so is a gate statement whose operands repeat
(`operandsDistinct`), which OpenQASM 2 does not allow. -/

section Reader

open OpenQASMImport (QGate isQasmIdentChar isSkipped stmtsGo)

/-- The operands of a statement are pairwise distinct. `Qelib.Distinct`, which the rounds
check, leaves out `cx`, `cz` and `swap`. -/
def operandsDistinct {n : ℕ} : QGate n → Bool
  | .cx a b | .cz a b | .swap a b | .cp a b _ => a != b
  | .ccx a b c | .ccz a b c => a != b && a != c && b != c
  | _ => true

/-- The names followed by `[` in the characters `cs`, prepended in reverse order of occurrence
to `acc`, with `cur` the reversed name read before `cs`. A name is a maximal run of letters,
digits and `_` (`isQasmIdentChar`). -/
def bracketNamesGo : List Char → List Char → List (List Char) → List (List Char)
  | [], _, acc => acc
  | c :: rest, cur, acc =>
    if isQasmIdentChar c then bracketNamesGo rest (c :: cur) acc
    else if c == '[' && !cur.isEmpty then bracketNamesGo rest [] (cur.reverse :: acc)
    else bracketNamesGo rest [] acc

/-- The names followed by `[` in a statement text: its register names. -/
def bracketNames (t : List Char) : List (List Char) := bracketNamesGo t [] []

/-- The operation name of a statement text, as `OpenQASMImport.parseQL` reads it. -/
def stmtName (t : List Char) : String :=
  String.ofList ((t.dropWhile Char.isWhitespace).takeWhile Char.isAlphanum)

/-- A statement text is a `qreg` declaration, by the test of `OpenQASMImport.qregSize`. -/
def isQregDecl (t : List Char) : Bool :=
  (t.dropWhile Char.isWhitespace).take 4 == "qreg".toList

/-- The refusal line of a source by the register checks, `none` when it passes them: a source
with several `qreg` declarations is refused, and so is a source with one whose statements
that the importer does not skip (`isSkipped`) name a register other than the declared one. -/
def registerError? (src : String) : Option String :=
  let ss := (stmtsGo src.toList [] true []).1
  match ss.filter isQregDecl with
  | [d] =>
    let r := bracketNames d
    if ss.all fun t => isSkipped (stmtName t) || (bracketNames t).all r.contains then none
    else some "error an operand of a register other than the qreg declaration"
  | [] => none
  | _ => some "error several qreg declarations"

end Reader

/-! ## The best of several whole runs -/

section MinOut

open QrunchRound (CompileOut compileQGates BetterC StageBound sumPhase sumEps prepQ tCost)
open QrunchSwapAbsorb (absorbSwapWhen)
open QrunchSwapRaise (raiseSwapWhen)
open QrunchBlock (blockCancelQ)
open QrunchRaise (raiseQ)
open OpenQASMImport (QGate)
open Qelib (qelibListMatrix)

/-- The better of two whole runs under `cost`: `b` when its first round does not refuse and
either the first round of `a` refuses or the output of `b` is `BetterC cost` than that of
`a`; else `a`. -/
def minOut {n : ℕ} (cost : Dialect.Objective) (a b : CompileOut n) : CompileOut n :=
  if !b.rounds.isEmpty && (a.rounds.isEmpty || BetterC cost b.out a.out) then b else a

/-- The better of two runs is one of them. -/
theorem minOut_eq_or {n : ℕ} (cost : Dialect.Objective) (a b : CompileOut n) :
    minOut cost a b = a ∨ minOut cost a b = b := by
  unfold minOut
  split <;> simp

/-- A left fold of `minOut` over the runs `f s` of a list of stages from the run `a` keeps
`a` or the run of one of the stages. -/
theorem foldl_minOut_eq_or {n : ℕ} {σ : Type} (cost : Dialect.Objective)
    (f : σ → CompileOut n) (l : List σ) (a : CompileOut n) :
    l.foldl (fun o s => minOut cost o (f s)) a = a ∨
      ∃ s ∈ l, l.foldl (fun o s => minOut cost o (f s)) a = f s := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih =>
    rcases ih (minOut cost a (f t)) with h | ⟨s, hs, h⟩
    · rcases minOut_eq_or cost a (f t) with h' | h'
      · grind
      · grind
    · grind

/-- The whole run at the stage `stage` and at each stage of the list `stage₂`, keeping the
best of the runs (`minOut`, from the left: a later run is kept only when it is better). -/
def compileQGatesMin {n : ℕ} (stage : Circuit n → Resynth n)
    (stage₂ : List (Circuit n → Resynth n)) (k : ℕ) (elide snap : Bool)
    (qs : List (QGate n)) (cost : Dialect.Objective := .cx) : CompileOut n :=
  stage₂.foldl (fun o s => minOut cost o (compileQGates s k elide snap qs cost))
    (compileQGates stage k elide snap qs cost)

/-- The run that `compileQGatesMin` keeps is the whole run at `stage` or at a stage of
`stage₂`. -/
theorem compileQGatesMin_eq {n : ℕ} (stage : Circuit n → Resynth n)
    (stage₂ : List (Circuit n → Resynth n)) (k : ℕ) (elide snap : Bool)
    (qs : List (QGate n)) (cost : Dialect.Objective) :
    ∃ s, (s = stage ∨ s ∈ stage₂) ∧
      compileQGatesMin stage stage₂ k elide snap qs cost =
        compileQGates s k elide snap qs cost := by
  rcases foldl_minOut_eq_or cost (fun s => compileQGates s k elide snap qs cost) stage₂
      (compileQGates stage k elide snap qs cost) with h | ⟨s, hs, h⟩
  · exact ⟨stage, Or.inl rfl, h⟩
  · exact ⟨s, Or.inr hs, h⟩

open scoped Matrix.Norms.L2Operator in
/-- **The compile theorem for the better run** (`QrunchRound.norm_compileQGates_sub_le` at the
kept run), when both stages satisfy `StageBound`. -/
theorem norm_compileQGatesMin_sub_le {n : ℕ} {stage : Circuit n → Resynth n}
    {stage₂ : List (Circuit n → Resynth n)} (hS : StageBound stage)
    (hS₂ : ∀ s ∈ stage₂, StageBound s) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Dialect.Objective)
    (h : (compileQGatesMin stage stage₂ k elide snap qs cost).rounds ≠ []) :
    ‖qelibListMatrix qs -
        SwapElide.wireMatrix (compileQGatesMin stage stage₂ k elide snap qs cost).perm *
        (Complex.exp (-(Complex.I *
            (sumPhase (compileQGatesMin stage stage₂ k elide snap qs cost).rounds).toReal)) •
          qelibListMatrix (compileQGatesMin stage stage₂ k elide snap qs cost).out)‖ ≤
      ((compileQGatesMin stage stage₂ k elide snap qs cost).snapEps +
        sumEps (compileQGatesMin stage stage₂ k elide snap qs cost).rounds : ℚ) := by
  obtain ⟨s, hs, e⟩ := compileQGatesMin_eq stage stage₂ k elide snap qs cost
  rw [e] at h ⊢
  rcases hs with rfl | hs
  · exact QrunchRound.norm_compileQGates_sub_le hS k elide snap qs cost h
  · exact QrunchRound.norm_compileQGates_sub_le (hS₂ s hs) k elide snap qs cost h

open scoped Matrix.Norms.L2Operator in
/-- **The compile theorem of the executable for the better run**
(`QrunchSwapAbsorb.norm_compileQGates_absorbSwapQ_sub_le` at the kept run), when both stages
satisfy `StageBound`. -/
theorem norm_compileQGatesMin_absorbSwapQ_sub_le {n : ℕ} {stage : Circuit n → Resynth n}
    {stage₂ : List (Circuit n → Resynth n)} (hS : StageBound stage)
    (hS₂ : ∀ s ∈ stage₂, StageBound s) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Dialect.Objective)
    (h : (compileQGatesMin stage stage₂ k elide snap
      (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).rounds ≠
        []) :
    ‖qelibListMatrix qs -
        SwapElide.wireMatrix (compileQGatesMin stage stage₂ k elide snap
          (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).perm *
        (Complex.exp (-(Complex.I *
            (sumPhase (compileQGatesMin stage stage₂ k elide snap
              (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs))))
                cost).rounds).toReal)) •
          qelibListMatrix (compileQGatesMin stage stage₂ k elide snap
            (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).out)‖ ≤
      ((compileQGatesMin stage stage₂ k elide snap
          (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).snapEps +
        sumEps (compileQGatesMin stage stage₂ k elide snap
          (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).rounds :
        ℚ) := by
  obtain ⟨s, hs, e⟩ := compileQGatesMin_eq stage stage₂ k elide snap
    (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost
  rw [e] at h ⊢
  rcases hs with rfl | hs
  · exact QrunchSwapAbsorb.norm_compileQGates_absorbSwapQ_sub_le hS k elide snap qs cost h
  · exact QrunchSwapAbsorb.norm_compileQGates_absorbSwapQ_sub_le (hS₂ s hs) k elide snap qs
      cost h

/-- **The T-cost never rises in the better run** under a T-first objective
(`QrunchRound.tCost_runRounds_le` at the kept run): its output has at most the T-cost of the
prepared statements. -/
theorem tCost_compileQGatesMin_le {n : ℕ} (stage : Circuit n → Resynth n)
    (stage₂ : List (Circuit n → Resynth n)) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    {J : Dialect.Objective} (hJ : J.tFirst = true) :
    tCost (compileQGatesMin stage stage₂ k elide snap qs J).out ≤
      tCost (prepQ elide snap qs).1 := by
  obtain ⟨s, -, e⟩ := compileQGatesMin_eq stage stage₂ k elide snap qs J
  rw [e]
  exact QrunchRound.tCost_runRounds_le s k _ hJ

/-- **The best iterate of the better run** (`QrunchRound.better_runRounds` at the kept run):
its output is the output of each of its rounds or `BetterC cost` than it. -/
theorem better_compileQGatesMin {n : ℕ} (stage : Circuit n → Resynth n)
    (stage₂ : List (Circuit n → Resynth n)) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Dialect.Objective) :
    ∀ o' ∈ (compileQGatesMin stage stage₂ k elide snap qs cost).rounds,
      (compileQGatesMin stage stage₂ k elide snap qs cost).out = o'.out ∨
        BetterC cost (compileQGatesMin stage stage₂ k elide snap qs cost).out o'.out = true := by
  obtain ⟨s, -, e⟩ := compileQGatesMin_eq stage stage₂ k elide snap qs cost
  rw [e]
  exact QrunchRound.better_runRounds s k _ cost

end MinOut

/-- Compile the OpenQASM 2 file `inp` into the OpenQASM 2 file `outp` as `compileFile` does,
    with the resynthesis stage `stage` of a round in place of `levelStage`. The `<eps>`
    field is the bound when `bounded` and `unchecked` otherwise: `bounded` states that
    `stage` satisfies `QrunchRound.StageBound`. The answer line is that of `compileFile`; the
    source is refused when `registerError?` gives a line, and so is a statement list that
    `operandsDistinct` rejects. With `dumpF = some f` it writes to `f` the lines
    `dumpWin` gives for the round inputs: the prepared statements and the output of every
    round. It runs the rounds at `stage` and at each stage of the list `stage₂` and keeps the
    best whole run (`compileQGatesMin`); `bounded` then states that all these stages satisfy
    `QrunchRound.StageBound` (`norm_compileQGatesMin_absorbSwapQ_sub_le`). -/
def compileFileWith (inp outp : String) (stage : {n : ℕ} → Circuit n → Resynth n)
    (bounded : Bool) (rounds : ℕ := 8) (elide snap : Bool := true)
    (cost : Dialect.Objective := .cx) (dumpF : Option String := none)
    (dumpWin : {n : ℕ} → List (List (OpenQASMImport.QGate n)) → List String := fun {_} _ => [])
    (stage₂ : List ({n : ℕ} → Circuit n → Resynth n) := []) :
    IO String := do
  let src ← IO.FS.readFile inp
  if let some e := registerError? src then return e
  let some n := OpenQASMImport.qregSize src | pure "error no qreg declaration"
  -- The byte importer; `importQB_eq` equates it with `importQ` on ASCII sources.
  let (qs?, tI) ← timed fun _ => OpenQASMBytes.importQB n src.toUTF8
  let some qs := qs? | pure "error a line the importer does not recognise"
  unless qs.all operandsDistinct do return "error a gate statement with repeated operands"
  -- Under the T-cost the resynthesis keeps a block or run whose template raises its T-cost.
  let pre := QrunchSwapAbsorb.absorbSwapWhen elide
    (QrunchSwapRaise.raiseSwapWhen elide (QrunchBlock.blockCancelQ (QrunchRaise.raiseQ qs)))
  let (o, tR) ← timed fun _ =>
    compileQGatesMin stage (stage₂.map fun (s : {n : ℕ} → Circuit n → Resynth n) => @s n)
      rounds elide snap pre cost
  let rs := o.rounds
  if let some f := dumpF then
    let ins := (QrunchRound.prepQ elide snap pre).1 :: rs.map (·.out)
    IO.FS.writeFile f (String.join ((dumpWin ins).map (· ++ "\n")))
  let some o₁ := rs.head? |
    pure "error a statement with repeated operands or a real-valued Rz in the output"
  let qOut := o.out
  let (text, tP) ← timed fun _ => QrunchBasis.printQelib n qOut
  IO.FS.writeFile outp text
  let eps := if bounded then epsString (o.snapEps + QrunchRound.sumEps rs) else "unchecked"
  let phase := -piLinF (QrunchRound.sumPhase rs)
  let twoPi := 2 * piF
  let phase := phase - twoPi * Float.round (phase / twoPi)
  pure s!"ok {n} {cnotCount (qs.flatMap OpenQASMImport.lowerQ)} {cnotCount o₁.stage.l2} \
    {QrunchFuse.cxCount qOut} {qOut.length} {tI + tR + tP} {tI} {tR} 0 0 {tP} \
    {roundQ phase} {eps} {rs.length} {permString o.perm}"

/-- Compile the OpenQASM 2 file `inp` at `level` into the OpenQASM 2 file `outp` over the
    Qrunch basis `{rx, ry, cx, p}` by the raising of expanded Toffoli and controlled-phase
    statements (`QrunchRaise.raiseQ`), their cancellation as blocks
    (`QrunchBlock.blockCancelQ`), swap raising and swap elision (when `elide`,
    `QrunchSwapRaise.raiseSwapWhen`), angle snapping (when
    `snap`) and at most `rounds` rounds (`QrunchRound.compileQGates` at the stage
    `levelStage level check cost.tFirst`, `printQelib`), and return the answer line
    `ok <qubits> <cx_in> <cx_l2> <cx_out> <gates_out> <us> <us_import> <us_rounds> <us_kak>
    <us_zyz> <us_print> <phase> <eps> <rounds_run> <perm>` or `error <reason>`.
    `<cx_in>` is the CNOT count (`cnotCount`, a gate-level counter) of the lowered
    input, `<cx_l2>` that of Level 2 in the first round,
    `<cx_out>` the number of `cx` statements of the output (`QrunchFuse.cxCount`, a
    statement-level counter; it equals the CNOT count of the lowering on the output basis) and
    `<gates_out>` its statement count; `<us_rounds>` is the time of elision,
    snapping and all rounds, and `<us_kak>`, `<us_zyz>` are `0`. `<perm>` is the output
    permutation `π 0,π 1,…` (`permString`): the state of input qubit `q` at the end is on
    output wire `π q`.

    The phase relates the qelib1 matrices of the two files: `M_in ≈ W(π) e^{i·phase} M_out`,
    `W(π)` the permutation matrix `SwapElide.wireMatrix π`. It is `-Φ`,
    `Φ = QrunchRound.sumPhase` the exact sum of the phases of the rounds; it is evaluated in
    floating point, reduced to `[-π, π]` and printed as the rational `roundQ` gives.

    With `check`, or at `1` and `2`, `<eps>` is the snap bound plus `QrunchRound.sumEps`
    (`epsString`): by `QrunchSwapRaise.norm_compileQGates_raiseSwapQ_sub_le` the qelib1 matrix of
    the input is within `eps` of `W(π) e^{-iΦ}` times the qelib1 matrix of the output, in the
    `ℓ²` operator norm. Without it the `2r` fits are unchecked and `<eps>` is `unchecked`.

    At `2r` the rounds run three times, at the stage above, at
    `levelStageG level check cost.tFirst` and at `levelStageU level check cost.tFirst`, and the
    best whole run is kept (`compileQGatesMin`); with `check` the bound holds for it by
    `stageBound_levelStage_l2r`, `stageBound_levelStageG_l2r`, `stageBound_levelStageU_l2r`
    and `norm_compileQGatesMin_absorbSwapQ_sub_le`.

    With `tbl = some t` the stages are `levelStageT t`, `levelStageTG t` and `levelStageTU t`
    (at `2r` with `check` the bound holds by `stageBound_levelStageT_l2r`,
    `stageBound_levelStageTG_l2r` and `stageBound_levelStageTU_l2r`).
    With `dumpF = some f` it writes the dump lines
    `WinTable.dumpLines` of the rounds to `f` at `2r`, at the table `t` or the empty table, and
    an empty file at `1` and `2`. -/
def compileFile (inp outp : String) (level : Level := .l2r) (check : Bool := false)
    (rounds : ℕ := 8) (elide snap : Bool := true) (cost : Dialect.Objective := .cx)
    (tbl : Option Optimization.WinTable.RunTable := none) (dumpF : Option String := none) :
    IO String :=
  let t := tbl.getD {}
  let tSafe := cost.tFirst
  compileFileWith inp outp
    (fun {_} c => match tbl with
      | some t => levelStageT t level check tSafe c
      | none => levelStage level check tSafe c)
    (check || level != .l2r) rounds elide snap cost dumpF
    (fun {_} ins => if level = .l2r then
      Optimization.WinTable.dumpLines (resynthAt (fits check tSafe).1 (fits check tSafe).2)
        tSafe t Optimization.WinTable.dumpMinCx ins
      else [])
    (if level = .l2r then
      [fun {_} c => match tbl with
        | some t => levelStageTG t level check tSafe c
        | none => levelStageG level check tSafe c,
       fun {_} c => match tbl with
        | some t => levelStageTU t level check tSafe c
        | none => levelStageU level check tSafe c]
    else [])

/-- The flags of a request that are not `--rounds`: `--check`, `--no-elide`, `--no-snap`. -/
def flagArgs : List String := ["--check", "--no-elide", "--no-snap"]

/-- The objective named by a `--cost` argument at this executable: `cx-stmts` and `tcost-stmts` are
the spellings of `cx` and `t`, which are accepted as well. -/
def costSpelling : String → String
  | "cx-stmts" => "cx"
  | "tcost-stmts" => "t"
  | c => c

/-- The objective of a request and its other arguments: `--cost c` gives the objective `c`
(`Objective.ofString?` after `costSpelling`) when it is `cx-stmts`, `tcost-stmts`, `volume` or
`cx`, `t`, else `cx`. -/
def costArg : List String → Option (Dialect.Objective × List String)
  | [] => some (.cx, [])
  | "--cost" :: c :: rest => do
    let v ← (Dialect.Objective.ofString? (costSpelling c)).filter
      (fun J => J.tFirst || decide (J = .cx))
    let (_, l) ← costArg rest
    pure (v, l)
  | a :: rest => do
    let (v, l) ← costArg rest
    pure (v, a :: l)

/-- The file of the option `flag` in a request and its other arguments: `flag f` gives `f`
(the first one), no `flag` gives `none`; `none` when `flag` ends the request. -/
def optArg (flag : String) : List String → Option (Option String × List String)
  | [] => some (none, [])
  | a :: rest =>
    if a = flag then
      match rest with
      | f :: rest' => (optArg flag rest').map fun p => (some f, p.2)
      | [] => none
    else (optArg flag rest).map fun p => (p.1, a :: p.2)

/-- The answer to the arguments of one request without the window options, at the window table
`tbl` and the dump file `dumpF` (`compileFile`). -/
def requestWith (tbl : Option Optimization.WinTable.RunTable) (dumpF : Option String)
    (args : List String) : IO String :=
  let check := args.contains "--check"
  let elide := !args.contains "--no-elide"
  let snap := !args.contains "--no-snap"
  match costArg args with
  | none => pure "error --cost expects cx-stmts, tcost-stmts or volume"
  | some (cost, args) =>
    match roundsArg (args.filter (· ∉ flagArgs)) with
    | none => pure "error --rounds expects a natural number"
    | some (k, [inp, outp]) => compileFile inp outp .l2r check k elide snap cost tbl dumpF
    | some (k, [inp, outp, lv]) =>
      match Level.ofString? lv with
      | some l => compileFile inp outp l check k elide snap cost tbl dumpF
      | none => pure "error level 1, 2 or 2r"
    | some _ => pure "error expected <in.qasm> <out.qasm> [level] [--check] [--no-elide] \
        [--no-snap] [--rounds k] [--cost cx-stmts|tcost-stmts|volume]"

/-- The answer to the arguments of one request,
    `<in.qasm> <out.qasm> [level] [--check] [--no-elide] [--no-snap] [--rounds k]
    [--cost cx-stmts|tcost-stmts|volume] [--win-table <file>] [--dump-windows <file>]`
    (`requestWith` at the table read from the `--win-table` file by `WinTable.parseTable`). -/
def request (args : List String) : IO String := do
  let some (tf, args) := optArg "--win-table" args | pure "error --win-table expects a file"
  let some (df, args) := optArg "--dump-windows" args |
    pure "error --dump-windows expects a file"
  match tf with
  | none => requestWith none df args
  | some f =>
    match Optimization.WinTable.parseTable (← IO.FS.readFile f) with
    | .error e => pure e
    | .ok t => requestWith (some t) df args

/-- Answer the request lines of standard input by `req` until it ends; `catq-compile` passes
    `RouteCheck.requestRoute`, which answers the lines of `request` and the `--route` lines. -/
partial def serve (req : List String → IO String) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let l ← stdin.getLine
    if l.isEmpty then return
    let args := (l.trimAscii.toString.splitOn " ").filter (· ≠ "")
    let ans ← try req args catch e => pure s!"error {e}"
    stdout.putStrLn ans
    stdout.flush
    loop
  loop

end CatCrypt.Quantum.Benchmark.QrunchCompile
