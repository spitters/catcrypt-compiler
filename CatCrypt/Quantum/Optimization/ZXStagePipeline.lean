/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.ZXStagePhase

/-!
# The ZX compile bound from the input statements

`ZXStage.compileFileZX` runs the compile rounds at the ZX stage on the statement list
`absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))`, `qs` the statements
read from the input. Toffoli raising, block cancellation, swap raising and swap absorption keep
the qelib1 matrix exactly, so the compile theorem up to a global phase
(`ZXStagePhase.exists_phase_norm_compileQGates_sub_le`) holds with the qelib1 matrix of `qs`
in place of that of the list the rounds start from.

## Main results

* `stageBoundEx_zxStage_of_bounded` — the ZX stage satisfies the bound up to a phase at every
  level and check where `compileFileZX` reports a bound.
* `exists_phase_norm_zxPipeline_sub_le` — the compile bound of `compileFileZX` from the input
  statements, up to some global phase.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.ZXStagePipeline

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.OpenQASMImport (QGate)
open CatCrypt.Quantum.Qelib (qelibListMatrix)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.QrunchBlock (blockCancelQ qelibListMatrix_blockCancelQ)
open CatCrypt.Quantum.QrunchRaise (raiseQ qelibListMatrix_raiseQ)
open CatCrypt.Quantum.QrunchSwapRaise (raiseSwapWhen qelibListMatrix_raiseSwapWhen)
open CatCrypt.Quantum.QrunchSwapAbsorb (absorbSwapWhen qelibListMatrix_absorbSwapWhen)
open CatCrypt.Quantum.Optimization.ZXStage
open CatCrypt.Quantum.Optimization.ZXStagePhase
open CatCrypt.Quantum.Benchmark.QrunchCompile (Level)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The ZX stage satisfies the bound up to a global phase at level `2` and at level `2r` with
`check`: the levels where `compileFileZX` reports a bound. -/
theorem stageBoundEx_zxStage_of_bounded (r : Route) (fuel zxRounds : ℕ) (level : Level)
    (check tSafe : Bool) (hb : (level == .l2 || (level == .l2r && check)) = true) :
    StageBoundEx (zxStage (n := n) r fuel zxRounds level check tSafe) := by
  cases level
  all_goals grind [stageBoundEx_zxStage_l2, stageBoundEx_zxStage_l2r]

/-- **The compile bound of `compileFileZX` from the input statements**, up to some global
phase. For the statements `qs` read from the input, at level `2` or at level `2r` with
`check`, a run of the rounds at the ZX stage on
`absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))` whose first round does
not refuse satisfies `‖M_in - W(π) e^{iφ} M_out‖ ≤ eps` for some real `φ`: `M_in` the qelib1
matrix of `qs`, `W(π)` the matrix of the output permutation, `M_out` the qelib1 matrix of the
output and `eps` the snap bound plus the sum of the bounds of the rounds. -/
theorem exists_phase_norm_zxPipeline_sub_le (r : Route) (fuel zxRounds : ℕ) (level : Level)
    (check tSafe : Bool) (hb : (level == .l2 || (level == .l2r && check)) = true) (k : ℕ)
    (elide snap : Bool) (qs : List (QGate n)) (cost : Dialect.Objective)
    (h : (compileQGates (zxStage r fuel zxRounds level check tSafe) k elide snap
      (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).rounds ≠
        []) :
    ∃ φ : ℝ, ‖qelibListMatrix qs - SwapElide.wireMatrix
          (compileQGates (zxStage r fuel zxRounds level check tSafe) k elide snap
            (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).perm *
          (Complex.exp (Complex.I * (φ : ℂ)) • qelibListMatrix
            (compileQGates (zxStage r fuel zxRounds level check tSafe) k elide snap
              (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).out)‖ ≤
      ((compileQGates (zxStage r fuel zxRounds level check tSafe) k elide snap
          (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).snapEps +
        sumEps (compileQGates (zxStage r fuel zxRounds level check tSafe) k elide snap
          (absorbSwapWhen elide (raiseSwapWhen elide (blockCancelQ (raiseQ qs)))) cost).rounds :
        ℚ) := by
  have hc := exists_phase_norm_compileQGates_sub_le
    (stageBoundEx_zxStage_of_bounded r fuel zxRounds level check tSafe hb) k elide snap _ cost h
  simpa only [qelibListMatrix_absorbSwapWhen, qelibListMatrix_raiseSwapWhen,
    qelibListMatrix_blockCancelQ, qelibListMatrix_raiseQ] using hc

end CatCrypt.Quantum.Optimization.ZXStagePipeline
