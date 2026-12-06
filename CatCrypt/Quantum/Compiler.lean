/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.QuantumEClass

/-!
# The compiler

Five functions could each have been called the compiler — `fullOptimize`,
`zxCompile`, `mergedPipeline`, `optimizeForC`, `optimizeGateOnly` — and nothing
said which one was. `compile` is the entry point, and its contract is the three
obligations everything else is measured against:

* **the channel** — `compile_unitaryCorrect`, the output denotes the input;
* **the cost** — `compile_le_route`, the output is no worse than any single
  route under the metric it was given, and `compile_le_self`, no worse than
  doing nothing;
* **the metric is an argument** — `compileGates` and `compileT` are the same
  function with a different one.

The routes are the gate-level ones, which run at any size the passes do. The ZX
route through the graph, `ZXCompileFrontier.zxCompileFrontier`, joins them in
`ZXCompileFrontier.compileZX`, which is this compiler with that one more
candidate and the same three obligations.

## Main definitions

* `compile` — the compiler; the cost function is an argument.
* `compileGates`, `compileT` — that argument fixed.

## Main results

* `compile_unitaryCorrect` — the compiler preserves the unitary channel.
* `compile_le_route`, `compile_le_self` — and does not increase the cost.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Compiler

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.QuantumEClass
open CatCrypt.Quantum.Optimization.FullOptimizer
open CatCrypt.Quantum.Optimization.PhasePolyQ

variable {n : ℕ}

/-- **The compiler.** The metric is an argument; the result is the cheapest
    member of a candidate list every element of which is proved to denote the
    input. -/
def compile (cost : Circuit n → ℕ) (c : Circuit n) : Circuit n :=
  optimizeGateOnly cost c

/-- **The compiler preserves the unitary channel.** -/
theorem compile_denote_eq (cost : Circuit n → ℕ) (c : Circuit n) :
    unitaryDenote (compile cost c) = unitaryDenote c :=
  optimizeGateOnly_denote_eq cost c

theorem compile_unitaryCorrect (cost : Circuit n → ℕ) :
    UnitaryCorrectQ (compile cost : Circuit n → Circuit n) :=
  fun c => (compile_denote_eq cost c).symm

/-- **The compiler does not increase the cost.** -/
theorem compile_le_self (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (compile cost c) ≤ cost c :=
  optimizeGateOnly_le_self cost c

/-- **And is no worse than any single route**, which is what a pipeline cannot
    promise. -/
theorem compile_le_route (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (compile cost c) ≤ cost (fullOptimize .Level1 c) ∧
    cost (compile cost c) ≤ cost (fullOptimize .Level2 c) ∧
    cost (compile cost c) ≤ cost (phasePolyQPass c) :=
  ⟨optimizeGateOnly_le_level1 cost c, optimizeGateOnly_le_level2 cost c,
    optimizeGateOnly_le_phasePoly cost c⟩

/-- The compiler as a `QPass`, so it composes with the rest of the pipeline. -/
noncomputable def compilePass (cost : Circuit n → ℕ) :
    CatCrypt.Quantum.QPass n where
  transform := compile cost
  correct := compile_unitaryCorrect cost

/-! ## The metric as an argument -/

/-- Compiling for gate count. -/
def compileGates (c : Circuit n) : Circuit n := compile Circuit.gateCount c

/-- Compiling for T-count. -/
def compileT (c : Circuit n) : Circuit n :=
  compile CatCrypt.Quantum.Optimization.TCountOpt.tCount c

theorem compileGates_le (c : Circuit n) : (compileGates c).gateCount ≤ c.gateCount :=
  compile_le_self _ c

theorem compileT_le (c : Circuit n) :
    CatCrypt.Quantum.Optimization.TCountOpt.tCount (compileT c)
      ≤ CatCrypt.Quantum.Optimization.TCountOpt.tCount c :=
  compile_le_self _ c

end CatCrypt.Quantum.Compiler
