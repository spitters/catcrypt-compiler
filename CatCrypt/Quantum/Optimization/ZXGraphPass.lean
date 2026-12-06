/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXTCountPass
public import CatCrypt.Quantum.Optimization.UnitarySoundCapstone
public import CatCrypt.Quantum.Optimization.PassPipeline

/-!
# The graph ZX pass as a `QPass`, and the merged pipeline

`fullOptimize` and `zxPass` are both `Circuit n → Circuit n` preserving
`unitaryDenote`, so they are two instances of one interface and compose through
it. `runPasses` runs a list of such passes, and `runPasses_unitaryCorrect` gives
the composite's soundness from the soundness of each pass.

What the two do is different in kind. `fullOptimize` rewrites the gate list —
template matching, commutation, routing, e-graph saturation — and stays inside
the circuit representation throughout. `zxPass` leaves it: each accepted run
becomes a graph, the graph is reduced by local complementation and the pivot,
and a circuit comes back only if the check accepts one. Neither subsumes the
other, and running them in either order is sound.

Only one of them evaluates. `DecidableEq (Gate n)` is `Classical.decEq`
(`TemplateMatching.lean`), because `Gate.Rz` carries a real, so template
matching and everything above it is noncomputable and the gate-level half of
the merged pipeline is a theorem rather than a run. The same real-valued `Rz`
is why the ZX front declines a rotation by `π/2`: a circuit whose rotation
carries an `AngleQ` would make the gate-level optimizer executable and widen
the front, in one change.

## Main definitions

* `zxQPass` — `zxPass` packaged as a `QPass`.
* `mergedPipeline` — `fullOptimize` at a level followed by `zxPass`.

## Main results

* `mergedPipeline_unitaryCorrect` — the merged pipeline preserves the
  unitary-channel semantics.
* `tCount_mergedPipeline_le` — and does not increase the T-count, given that
  the gate-level level it runs does not.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.ZXGraphPass

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.FullOptimizer
open CatCrypt.Quantum.Optimization.UnitarySoundCapstone
open CatCrypt.Quantum.ZXGraph.Builder
open CatCrypt.Quantum.Optimization.PassPipeline

variable {n : ℕ}

/-- **The graph ZX pass preserves the unitary-channel semantics.** -/
theorem zxPass_unitaryCorrect (fuel rounds : ℕ) :
    UnitaryCorrectQ (zxPass (n := n) fuel rounds) :=
  fun c => (unitaryDenote_zxPass fuel rounds c).symm

/-- The graph ZX pass as a `QPass`. -/
noncomputable def zxQPass (fuel rounds : ℕ) : QPass n where
  transform := zxPass fuel rounds
  correct := zxPass_unitaryCorrect fuel rounds

/-- **The gate-level optimizer followed by the graph ZX pass.** -/
noncomputable def mergedPipeline (level : OptLevel) (fuel rounds : ℕ) :
    Circuit n → Circuit n :=
  runPasses [fullOptimize level, zxPass fuel rounds]

/-- Unfolding lemma of `mergedPipeline`: the merged pipeline applied to a circuit. -/
theorem mergedPipeline_apply (level : OptLevel) (fuel rounds : ℕ) (c : Circuit n) :
    mergedPipeline level fuel rounds c = zxPass fuel rounds (fullOptimize level c) :=
  rfl

/-- **The merged pipeline preserves the unitary-channel semantics.** -/
theorem mergedPipeline_unitaryCorrect (level : OptLevel) (fuel rounds : ℕ) :
    UnitaryCorrectQ (mergedPipeline (n := n) level fuel rounds) :=
  runPasses_unitaryCorrect _ fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact fullOptimize_unitaryCorrect level
    · exact zxPass_unitaryCorrect fuel rounds

/-- **The merged pipeline preserves quantum UC security bounds.** -/
theorem mergedPipeline_preserves_quc {ε : ENNReal} (level : OptLevel) (fuel rounds : ℕ)
    (F_ideal : CatCrypt.Quantum.QComp (2 ^ n) Unit) (c : Circuit n)
    (hsec : UCMonad.QuantumUC.qdist
      (fun () => unitaryDenote c) (fun () => F_ideal) ≤ ε) :
    UCMonad.QuantumUC.qdist
      (fun () => unitaryDenote (mergedPipeline level fuel rounds c))
      (fun () => F_ideal) ≤ ε :=
  unitaryCorrect_preserves_quc _ (mergedPipeline_unitaryCorrect level fuel rounds) F_ideal c hsec

/-- **The merged pipeline does not increase the T-count** when the gate-level
    stage does not. The ZX stage never does, since every candidate it considers
    is obtained by deleting gates. -/
theorem tCount_mergedPipeline_le (level : OptLevel) (fuel rounds : ℕ) (c : Circuit n)
    (hlevel : TCountOpt.tCount (fullOptimize level c) ≤ TCountOpt.tCount c) :
    TCountOpt.tCount (mergedPipeline level fuel rounds c) ≤ TCountOpt.tCount c :=
  (tCount_zxPass_le fuel rounds (fullOptimize level c)).trans hlevel

end CatCrypt.Quantum.Optimization.ZXGraphPass
