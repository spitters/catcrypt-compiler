/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.QPLRefinesWP
public import CatCrypt.Quantum.Optimization.ZXGraphPass
public import CatCrypt.Quantum.ZXFront
public import CatCrypt.Quantum.ZXCompileFrontier

/-!
# Refinement squares of the ZX passes

The circuit-to-ZX-to-circuit passes preserve the unitary channel, so each is a pass whose output
and input refine each other at the channel level `channelFamily (2 ^ n)`. A ZX graph itself is
not an arrow of that level: its matrix is a nonzero multiple of the matrix of the extracted
circuit, and need not be a multiple of a unitary, so the squares are between circuits.

## Main results

* `zxCompile_passRefines`, `zxCompileFrontier_passRefines`, `zxPass_passRefines`,
  `mergedPipeline_passRefines`: the ZX passes refine in both directions.
* `extractFrontier_circuitRefines`: the circuit extracted from the reduced graph of a circuit
  refines the circuit.
* `mergedPipeline_qplRefines`: the merged pipeline applied to the circuit of a measurement-free
  program refines the program.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.QPL (QPL)
open CatCrypt.Quantum.ZXGraph CatCrypt.Quantum.ZXGraph.Builder
open CatCrypt.Quantum.Optimization.FullOptimizer
open CatCrypt.Quantum.Optimization.ZXGraphPass
open CatCrypt.Quantum.Optimization.PassRefinesWP CatCrypt.Quantum.Optimization.QPLRefinesWP
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum

noncomputable section

namespace CatCrypt.Quantum.Optimization.ZXRefinesWP

variable {n : ℕ}

/-- The ZX round trip through the list-graph extraction refines in both directions. -/
theorem zxCompile_passRefines (fuel bound : ℕ) :
    PassRefines (zxCompile (n := n) fuel bound) :=
  passRefines_iff.2 fun c => (unitaryDenote_zxCompile fuel bound c).symm

/-- The ZX round trip through the frontier extraction refines in both directions. -/
theorem zxCompileFrontier_passRefines (fuel : ℕ) :
    PassRefines (zxCompileFrontier (n := n) fuel) :=
  passRefines_iff.2 fun c => (unitaryDenote_zxCompileFrontier fuel c).symm

/-- The segment-wise ZX pass refines in both directions. -/
theorem zxPass_passRefines (fuel rounds : ℕ) : PassRefines (zxPass (n := n) fuel rounds) :=
  passRefines_iff.2 (zxPass_unitaryCorrect fuel rounds)

/-- The pipeline of the full optimizer followed by the ZX pass refines in both directions. -/
theorem mergedPipeline_passRefines (level : OptLevel) (fuel rounds : ℕ) :
    PassRefines (mergedPipeline (n := n) level fuel rounds) :=
  passRefines_iff.2 (mergedPipeline_unitaryCorrect level fuel rounds)

/-- The circuit extracted from the reduced graph of a circuit refines the circuit. -/
theorem extractFrontier_circuitRefines (fuel : ℕ) (c c' : Circuit n) {r : ResGraph n n}
    (hr : reduceFusedBatchSp fuel c = some r) (he : extractFrontier fuel r = some c') :
    CircuitRefines c' c := by
  have h := unitaryDenote_zxCompileFrontier fuel c
  simp only [zxCompileFrontier, hr, he, Option.getD_some] at h
  exact circuitRefines_iff.2 h.symm

/-- The merged pipeline applied to the circuit of a measurement-free program refines the
program. -/
theorem mergedPipeline_qplRefines (level : OptLevel) (fuel rounds : ℕ) (p : QPL n Unit)
    (h : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH p) (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (circuitH (mergedPipeline level fuel rounds (p.toCircuit h))) :=
  sq_trans_id (qplRefines_toCircuit p h) (mergedPipeline_passRefines level fuel rounds _).1

end CatCrypt.Quantum.Optimization.ZXRefinesWP

end
