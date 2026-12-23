/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXFront
public import CatCrypt.Quantum.ZXExtractSound
public import CatCrypt.Quantum.ZXSparseBatch
public import CatCrypt.Quantum.Compiler
public import CatCrypt.Quantum.Optimization.EGraphSound
public import CatCrypt.Quantum.Benchmark.QASMBenchReal
public import CatCrypt.Quantum.Optimization.WindowEClass
public meta import CatCrypt.Quantum.ZXFront
public meta import CatCrypt.Quantum.ZXExtractSound
public meta import CatCrypt.Quantum.ZXSparseBatch
public meta import CatCrypt.Quantum.Compiler
public meta import CatCrypt.Quantum.Optimization.EGraphSound
public meta import CatCrypt.Quantum.Benchmark.QASMBenchReal
public meta import CatCrypt.Quantum.Optimization.WindowEClass

/-!
# The ZX pass with the frontier extractor

`zxCompile` extracts by searching every circuit of at most `bound` gates,
which `Benchmark/ExtractLimit` shows is a wall at about ten gates.
`zxCompileFrontier` extracts with `extractFrontier`, the DKPvdW frontier
procedure, which reads the circuit off the reduced graph in time polynomial in
its size. `zxCompileFrontier` builds and reduces the graph on neighbour lists
with `reduceFusedBatchSp` (`ZXSparseBatch.lean`), which is equal to
`reduceFusedBatch` on `circuitToResGraph`, extracts, and keeps the original
circuit if the front or the extraction declines.

The frontier extractor emits `Rz` then `H` per spider, `H` on both wires of
every frontier edge and three `CNOT`s per swap, and cancels nothing, so its
circuit is larger than the one it read. `zxCompileFrontierPost` follows it
with two gate-level passes: `PairCancel.cancelPairs`, which removes a
self-inverse gate and its twin when only gates on other wires separate them,
and `Compiler.compile`.

`compileZX` is the compiler with this route added: the cheaper of
`Compiler.compile`'s answer and the post-passed ZX route's, under the metric
it is given. `compileAll` is the compiler over every route that evaluates —
`Compiler.compile`, the rule-rewriting optimizer
`rewriteFixpointOptimize` (`Optimization/RewriteFixpoint.lean`), the window
route `windowRoute` (`Optimization/WindowEClass.lean`), the post-passed ZX
route, and their sequential compositions, each built for the given metric and
for gate count — as one candidate list with the metric as an argument.

## Main definitions

* `zxCompileFrontier` — translate, reduce, extract by the frontier.
* `PairCancel.isSelfInverse`, `PairCancel.dropTwin`, `PairCancel.cancelSweep`,
  `PairCancel.cancelRounds`, `PairCancel.cancelPairs` — the pair-cancellation
  pass over the flattened gate list.
* `zxCompileFrontierPost` — the ZX pass, pair cancellation, then
  `Compiler.compile`.
* `compileZX` — `Compiler.compile` with the post-passed ZX route as a
  candidate.
* `windowPasses`, `windowSize`, `windowRoute` — the window optimizer over
  `Compiler.compile`, `phasePolyQPass`, `rewriteFixpointOptimize` and
  `cancelPairs`, at windows of sixteen gates.
* `routeFuns`, `routeCandidates` — the routes built for one metric.
* `candidateFuns`, `allCandidates`, `compileAll`, `compileAllGates`,
  `compileAllT` — the routes built for a metric and for gate count as one
  candidate list, and the cheapest under that metric.

## Main results

* `unitaryDenote_zxCompileFrontier` — the pass preserves the channel.
* `PairCancel.selfInverse_pair_denote`, `PairCancel.unitaryDenote_dropTwin`,
  `PairCancel.unitaryDenote_cancelPairs` — pair cancellation preserves the
  channel.
* `unitaryDenote_zxCompileFrontierPost` — the post-passed route preserves the
  channel.
* `compileZX_denote_eq`, `compileZX_le_compile`, `compileZX_le_zx`,
  `compileZX_le_self` — the compiler with the route preserves the channel and
  is no worse than either candidate or the input.
* `unitaryDenote_windowRoute` — the window route preserves the channel.
* `allCandidates_denote`, `compileAll_denote_eq`, `compileAll_le_self`,
  `compileAll_le_compile`, `compileAll_le_rewrite`, `cost_compileAll_le`,
  `compileAll_le_zx`, `cost_compileAll_le_gateRoute`,
  `cost_compileAll_le_compileAllGates`, `tCount_compileAllT_le_compileAllGates`
  — the compiler over every route preserves the channel and is no worse than
  the input, any single route, or the compiler for gate count.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.ZXGraph CatCrypt.Quantum.GateUnitarity

variable {n : ℕ}

/-- **The ZX pass with the frontier extractor.** Build and reduce the
    circuit's graph on neighbour lists with `reduceFusedBatchSp`, and read a
    circuit off the reduced graph's frontier; keep the original if any step
    declines. -/
def zxCompileFrontier (fuel : ℕ) (c : Circuit n) : Circuit n :=
  match reduceFusedBatchSp fuel c with
  | some r => (extractFrontier fuel r).getD c
  | none => c

/-- **The pass preserves the channel.** -/
theorem unitaryDenote_zxCompileFrontier (fuel : ℕ) (c : Circuit n) :
    unitaryDenote (zxCompileFrontier fuel c) = unitaryDenote c := by
  rw [zxCompileFrontier]
  split
  · next r hr =>
    cases he : extractFrontier fuel r with
    | none => rfl
    | some c' =>
      have h1 : GraphEquiv (graphDenote (circuitToGraph c'))
          (graphDenote r.toZXGraph) :=
        extractFrontier_graphEquiv fuel _ c' he
      obtain ⟨d, hd, hde⟩ := h1.trans (graphEquiv_reduceFusedBatchSp hr)
      exact unitaryDenote_eq_of_graphEquiv c' c d hde
  · rfl

/-! ## The pass on the smallest circuits -/

/-- `H;H;H;H` on one wire. -/
def hhhhF : Circuit 1 := Circuit.ofList [Gate.H 0, Gate.H 0, Gate.H 0, Gate.H 0]

/-- `H;S` on one wire. -/
def hsF : Circuit 1 := Circuit.ofList [Gate.H 0, Gate.S 0]

/-- `CNOT` on two wires. -/
def cnotF : Circuit 2 := Circuit.ofList [Gate.CNOT 0 1]

#guard (zxCompileFrontier 30 hhhhF).gateCount = 0
#guard (zxCompileFrontier 30 hsF).gateCount = 4
#guard (zxCompileFrontier 30 cnotF).gateCount = 7

end CatCrypt.Quantum.ZXGraph.Builder

/-! ## Cancelling a self-inverse pair on a wire

The frontier extractor emits `H` on both wires of every frontier edge and
never cancels, so its output carries `H;H` pairs whose two gates are separated
by gates on other wires. `applyTemplates` matches gates adjacent in the list,
and `commuteAndMerge` moves only rotations, so neither removes them.
`cancelPairs` removes a self-inverse gate together with the next gate on any
of its wires when that gate is the same one; the gates skipped between the two
act on disjoint wires, so they commute with it
(`GateFloat.gateCommutesU_of_disjointQubits`). -/

namespace CatCrypt.Quantum.Optimization.PairCancel

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.CommutationRules (disjointQubits)
open CatCrypt.Quantum.Optimization.TemplateMatching
open CatCrypt.Quantum.Optimization.UnitarySound
open CatCrypt.Quantum.Optimization.UnitarySoundFull
open CatCrypt.Quantum.Optimization.CommuteMergeSound
open CatCrypt.Quantum.Optimization.GateFloat

variable {n : ℕ}

/-- A gate that is its own inverse: `H`, `X`, `Y`, `Z`, and `CNOT`/`CZ` on two
    distinct wires. -/
def isSelfInverse : Gate n → Bool
  | .H _ | .X _ | .Y _ | .Z _ => true
  | .CNOT a b | .CZ a b => a != b
  | _ => false

/-- `CZ;CZ = I` under the unitary semantics, on two distinct wires. -/
theorem czPair_denote {a b : Fin n} (h : a ≠ b) :
    unitaryDenote (Circuit.seq (Circuit.single (Gate.CZ a b)) (Circuit.single (Gate.CZ a b)))
      = unitaryDenote Circuit.empty := by
  simp only [unitaryDenote_seq, unitaryDenote_single, unitaryDenote_empty]
  have heta : (fun (_ : Unit) => denoteGateU (Gate.CZ a b : Gate n))
            = (fun () => denoteGateU (Gate.CZ a b)) := funext (fun () => rfl)
  rw [heta, denoteGateU_compose]
  have hmat : gateEmbedding (Gate.CZ a b : Gate n) * gateEmbedding (Gate.CZ a b) = 1 := by
    simp only [gateEmbedding, dite_eq_right h]
    rw [embedGate2_mul, ZXGraph.czGate_mul_self, embedGate2_one]
  rw [show gateEmbedding_unitaryGroup (Gate.CZ a b : Gate n)
        * gateEmbedding_unitaryGroup (Gate.CZ a b) = 1 from Subtype.ext hmat,
    unitaryChannel_one_eq_qpure]

/-- A self-inverse gate twice denotes the empty circuit. -/
theorem selfInverse_pair_denote {g : Gate n} (hg : isSelfInverse g = true) :
    unitaryDenote (Circuit.seq (Circuit.single g) (Circuit.single g))
      = unitaryDenote Circuit.empty := by
  cases g with
  | H q => exact cancelHH_correctU q
  | X q => exact cancelXXTemplate_correctU q
  | Y q => exact cancelYY_correctU q
  | Z q => exact cancelZZ_correctU q
  | CNOT a b => exact cancelCNOT_correctU (by simpa [isSelfInverse] using hg)
  | CZ a b => exact czPair_denote (by simpa [isSelfInverse] using hg)
  | _ => simp [isSelfInverse] at hg

/-- A self-inverse gate twice at the head of a gate list denotes the tail. -/
theorem unitaryDenote_pair_cons {g : Gate n} (hg : isSelfInverse g = true)
    (rest : List (Gate n)) :
    unitaryDenote (Circuit.ofList (g :: g :: rest)) = unitaryDenote (Circuit.ofList rest) := by
  have hp : QComp.qbind (denoteGateU g) (fun _ => denoteGateU g) = QComp.qpure () := by
    have h := selfInverse_pair_denote hg
    simp only [unitaryDenote_seq, unitaryDenote_single, unitaryDenote_empty] at h
    exact h
  show QComp.qbind (denoteGateU g)
      (fun _ => QComp.qbind (denoteGateU g) (fun _ => unitaryDenote (Circuit.ofList rest)))
    = unitaryDenote (Circuit.ofList rest)
  rw [← QComp.qbind_assoc, hp, QComp.qpure_qbind]

/-- Remove the twin of `g` from a gate list: the first gate sharing a wire with
    `g`, when it is `g` itself. `none` when that gate is a different one or the
    list has none. -/
def dropTwin (g : Gate n) : List (Gate n) → Option (List (Gate n))
  | [] => none
  | h :: hs =>
    if Gate.beqSyn g h then some hs
    else if disjointQubits g h then (dropTwin g hs).map (h :: ·)
    else none

/-- Dropping the twin of a self-inverse head gate preserves the channel. -/
theorem unitaryDenote_dropTwin {g : Gate n} (hg : isSelfInverse g = true) :
    ∀ {gs gs' : List (Gate n)}, dropTwin g gs = some gs' →
      unitaryDenote (Circuit.ofList (g :: gs)) = unitaryDenote (Circuit.ofList gs')
  | [], _, h => by simp [dropTwin] at h
  | h :: hs, gs', hd => by
    simp only [dropTwin] at hd
    split at hd
    · next hb =>
      obtain rfl := Gate.eq_of_beqSyn hb
      simp only [Option.some.injEq] at hd
      subst hd
      exact unitaryDenote_pair_cons hg hs
    · split at hd
      · next hdis =>
        simp only [Option.map_eq_some_iff] at hd
        obtain ⟨a, ha, rfl⟩ := hd
        rw [unitaryDenote_cons_swap (gateCommutesU_of_disjointQubits hdis)]
        exact unitaryDenote_cons_congr h (unitaryDenote_dropTwin hg ha)
      · simp at hd

/-- One sweep: at each self-inverse gate, drop it with its twin when the twin
    is the next gate on its wires. -/
def cancelSweep : ℕ → List (Gate n) → List (Gate n)
  | 0, gs => gs
  | _ + 1, [] => []
  | fuel + 1, g :: gs =>
    if isSelfInverse g then
      match dropTwin g gs with
      | some gs' => cancelSweep fuel gs'
      | none => g :: cancelSweep fuel gs
    else g :: cancelSweep fuel gs

theorem unitaryDenote_cancelSweep :
    ∀ (fuel : ℕ) (gs : List (Gate n)),
      unitaryDenote (Circuit.ofList (cancelSweep fuel gs)) = unitaryDenote (Circuit.ofList gs)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, g :: gs => by
    rw [cancelSweep]
    split
    · next hg =>
      split
      · next gs' hd =>
        rw [unitaryDenote_cancelSweep fuel gs']
        exact (unitaryDenote_dropTwin hg hd).symm
      · exact unitaryDenote_cons_congr g (unitaryDenote_cancelSweep fuel gs)
    · exact unitaryDenote_cons_congr g (unitaryDenote_cancelSweep fuel gs)

/-- Sweep while the list shrinks. -/
def cancelRounds : ℕ → List (Gate n) → List (Gate n)
  | 0, gs => gs
  | k + 1, gs =>
    let gs' := cancelSweep (gs.length + 1) gs
    if gs'.length < gs.length then cancelRounds k gs' else gs'

theorem unitaryDenote_cancelRounds :
    ∀ (k : ℕ) (gs : List (Gate n)),
      unitaryDenote (Circuit.ofList (cancelRounds k gs)) = unitaryDenote (Circuit.ofList gs)
  | 0, _ => rfl
  | k + 1, gs => by
    rw [cancelRounds]
    dsimp only
    split
    · rw [unitaryDenote_cancelRounds k, unitaryDenote_cancelSweep]
    · exact unitaryDenote_cancelSweep _ gs

/-- **Cancel self-inverse pairs on a wire.** Flatten the circuit, sweep while
    the gate list shrinks, and rebuild. -/
def cancelPairs (c : Circuit n) : Circuit n :=
  let gs := circuitToList c
  Circuit.ofList (cancelRounds (gs.length + 1) gs)

/-- **The pass preserves the channel.** -/
theorem unitaryDenote_cancelPairs (c : Circuit n) :
    unitaryDenote (cancelPairs c) = unitaryDenote c := by
  rw [cancelPairs, unitaryDenote_cancelRounds, unitaryDenote_circuitToList]

end CatCrypt.Quantum.Optimization.PairCancel

/-! ## The rule-rewriting pass

Every rule of `allCircuitRules` emits gates with exact parameters, so the
rule-rewriting optimizer `rewriteFixpointOptimize` evaluates and is one of the
routes below; `RewriteFixpoint.rewriteFixpointOptimize_unitaryDenote` is its
soundness theorem. -/

namespace CatCrypt.Quantum.Optimization.EGraphComputable

open CatCrypt.Quantum.Optimization.RewriteFixpoint
open CatCrypt.Quantum.Optimization.EGraphRuleSound

@[deprecated allCircuitRules (since := "2026-10-09")]
alias computableCircuitRules := allCircuitRules

@[deprecated rewriteFixpointRules_soundU (since := "2026-10-09")]
alias computableCircuitRules_soundU := rewriteFixpointRules_soundU

@[deprecated rewriteFixpointOptimize (since := "2026-10-09")]
alias egraphPass := rewriteFixpointOptimize

@[deprecated RewriteFixpoint.rewriteFixpointOptimize_unitaryDenote (since := "2026-10-09")]
alias unitaryDenote_egraphPass := RewriteFixpoint.rewriteFixpointOptimize_unitaryDenote

end CatCrypt.Quantum.Optimization.EGraphComputable

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.ZXGraph CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.PairCancel (cancelPairs unitaryDenote_cancelPairs)

variable {n : ℕ}

/-! ## The ZX pass with its post-passes -/

/-- **The ZX pass followed by the gate-level passes.** The frontier circuit,
    with its self-inverse pairs cancelled, then compiled by `Compiler.compile`
    under `cost`. -/
def zxCompileFrontierPost (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) : Circuit n :=
  Compiler.compile cost (cancelPairs (zxCompileFrontier fuel c))

/-- **The post-passed ZX route preserves the channel.** -/
theorem unitaryDenote_zxCompileFrontierPost (cost : Circuit n → ℕ) (fuel : ℕ)
    (c : Circuit n) :
    unitaryDenote (zxCompileFrontierPost cost fuel c) = unitaryDenote c := by
  rw [zxCompileFrontierPost, Compiler.compile_denote_eq, unitaryDenote_cancelPairs,
    unitaryDenote_zxCompileFrontier]

#guard (cancelPairs (zxCompileFrontier 30 hhhhF)).gateCount = 0
#guard (cancelPairs (zxCompileFrontier 30 hsF)).gateCount = 2
#guard (cancelPairs (zxCompileFrontier 30 cnotF)).gateCount = 3
#guard (zxCompileFrontierPost Circuit.gateCount 30 hhhhF).gateCount = 0
#guard (zxCompileFrontierPost Circuit.gateCount 30 hsF).gateCount = 2
#guard (zxCompileFrontierPost Circuit.gateCount 30 cnotF).gateCount = 3

/-! ## The compiler with the route -/

/-- **The compiler with the ZX route.** The cheaper of `Compiler.compile`'s
    answer and the post-passed frontier route's, under `cost`. -/
def compileZX (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) : Circuit n :=
  let z := zxCompileFrontierPost cost fuel c
  let g := Compiler.compile cost c
  if cost z < cost g then z else g

/-- **The compiler with the route preserves the unitary channel.** -/
theorem compileZX_denote_eq (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    unitaryDenote (compileZX cost fuel c) = unitaryDenote c := by
  unfold compileZX
  dsimp only
  split
  · exact unitaryDenote_zxCompileFrontierPost cost fuel c
  · exact Compiler.compile_denote_eq cost c

/-- No worse than the compiler without the route. -/
theorem compileZX_le_compile (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileZX cost fuel c) ≤ cost (Compiler.compile cost c) := by
  unfold compileZX
  dsimp only
  split
  · next h => exact Nat.le_of_lt h
  · exact Nat.le_refl _

/-- No worse than the post-passed ZX route alone. -/
theorem compileZX_le_zx (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileZX cost fuel c) ≤ cost (zxCompileFrontierPost cost fuel c) := by
  unfold compileZX
  dsimp only
  split
  · exact Nat.le_refl _
  · next h => exact Nat.le_of_not_lt h

/-- No worse than doing nothing. -/
theorem compileZX_le_self (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileZX cost fuel c) ≤ cost c :=
  (compileZX_le_compile cost fuel c).trans (Compiler.compile_le_self cost c)

/-! ## Every route that evaluates, as one candidate list

The three compilers that evaluate — the gate-level `Compiler.compile`, the
rule-rewriting optimizer `rewriteFixpointOptimize`, and the post-passed ZX
route `zxCompileFrontierPost` — and their sequential compositions, built once
for the metric `compileAll` is given and once for gate count, are the
candidates; `compileAll` takes the cheapest under its metric, and every
candidate is proved to denote the input. -/

open CatCrypt.Quantum.Optimization.RewriteFixpoint
  (rewriteFixpointOptimize rewriteFixpointOptimize_unitaryDenote
    rewriteFixpointOptimize_unitaryCorrect)
open CatCrypt.Quantum.Optimization.QuantumEClass (bestBy bestBy_mem bestBy_le)
open CatCrypt.Quantum.Optimization.PhasePolyQ (phasePolyQPass phasePolyQPass_unitaryCorrect)
open CatCrypt.Quantum.Optimization.WindowEClass (windowOptimize windowOptimize_denote_eq)

/-- The passes whose outputs on a window are the members of its e-class:
    `Compiler.compile`, which is the cheapest of its own candidates under
    `cost`, the phase-polynomial pass, the rule-rewriting optimizer, and pair
    cancellation. -/
def windowPasses (cost : Circuit n → ℕ) : List (QPass n) :=
  [ ⟨Compiler.compile cost, Compiler.compile_unitaryCorrect cost⟩,
    ⟨phasePolyQPass, phasePolyQPass_unitaryCorrect⟩,
    ⟨rewriteFixpointOptimize, rewriteFixpointOptimize_unitaryCorrect⟩,
    ⟨cancelPairs, fun c => (unitaryDenote_cancelPairs c).symm⟩ ]

/-- The window length of the window route, less one: windows of 16 gates. -/
def windowSize : ℕ := 15

/-- **The window route.** Every window of `windowSize + 1` gates takes the
    cheapest member of its e-class over `windowPasses` under `cost`
    (`WindowEClass.windowOptimize`). -/
def windowRoute (cost : Circuit n → ℕ) (c : Circuit n) : Circuit n :=
  windowOptimize cost (windowPasses cost) windowSize c

/-- **The window route preserves the channel.** -/
theorem unitaryDenote_windowRoute (cost : Circuit n → ℕ) (c : Circuit n) :
    unitaryDenote (windowRoute cost c) = unitaryDenote c :=
  windowOptimize_denote_eq cost (windowPasses cost) windowSize c

/-- The routes built for one metric `cost`, with their names: each is a
    function of the input, so that a driver can time them one at a time. -/
def routeFuns (cost : Circuit n → ℕ) (fuel : ℕ) : List (String × (Circuit n → Circuit n)) :=
  [ ("compile", Compiler.compile cost),
    ("rewrite", rewriteFixpointOptimize),
    ("window", windowRoute cost),
    ("compile.window", fun c => Compiler.compile cost (windowRoute cost c)),
    ("zxPost", zxCompileFrontierPost cost fuel),
    ("rewrite.compile", fun c => rewriteFixpointOptimize (Compiler.compile cost c)),
    ("zxPost.compile", fun c => zxCompileFrontierPost cost fuel (Compiler.compile cost c)),
    ("zxPost.rewrite.compile",
      fun c => zxCompileFrontierPost cost fuel (rewriteFixpointOptimize (Compiler.compile cost c))),
    ("compile.rewrite", fun c => Compiler.compile cost (rewriteFixpointOptimize c)) ]

/-- The circuits the routes built for `cost` reach from `c`. -/
def routeCandidates (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) : List (Circuit n) :=
  [ Compiler.compile cost c,
    rewriteFixpointOptimize c,
    windowRoute cost c,
    Compiler.compile cost (windowRoute cost c),
    zxCompileFrontierPost cost fuel c,
    rewriteFixpointOptimize (Compiler.compile cost c),
    zxCompileFrontierPost cost fuel (Compiler.compile cost c),
    zxCompileFrontierPost cost fuel (rewriteFixpointOptimize (Compiler.compile cost c)),
    Compiler.compile cost (rewriteFixpointOptimize c) ]

/-- The route list is `routeFuns` applied to the input, in order. -/
theorem routeCandidates_eq_map (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    routeCandidates cost fuel c = (routeFuns cost fuel).map (fun p => p.2 c) := rfl

/-- **Every route of one metric denotes the circuit it came from.** -/
theorem routeCandidates_denote (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    ∀ t ∈ routeCandidates cost fuel c, unitaryDenote t = unitaryDenote c := by
  intro t ht
  fin_cases ht
  · exact Compiler.compile_denote_eq cost c
  · exact rewriteFixpointOptimize_unitaryDenote c
  · exact unitaryDenote_windowRoute cost c
  · exact (Compiler.compile_denote_eq cost _).trans (unitaryDenote_windowRoute cost c)
  · exact unitaryDenote_zxCompileFrontierPost cost fuel c
  · exact (rewriteFixpointOptimize_unitaryDenote _).trans (Compiler.compile_denote_eq cost c)
  · exact (unitaryDenote_zxCompileFrontierPost cost fuel _).trans
      (Compiler.compile_denote_eq cost c)
  · exact ((unitaryDenote_zxCompileFrontierPost cost fuel _).trans
      (rewriteFixpointOptimize_unitaryDenote _)).trans (Compiler.compile_denote_eq cost c)
  · exact (Compiler.compile_denote_eq cost _).trans (rewriteFixpointOptimize_unitaryDenote c)

/-- The candidate routes with their names: the routes built for `cost`, then
    the routes built for gate count, named with the prefix `gates:`. A metric
    other than gate count thus also chooses among the circuits the gate-count
    routes reach. -/
def candidateFuns (cost : Circuit n → ℕ) (fuel : ℕ) : List (String × (Circuit n → Circuit n)) :=
  routeFuns cost fuel ++
    (routeFuns Circuit.gateCount fuel).map (fun p => ("gates:" ++ p.1, p.2))

/-- The circuits the candidate routes reach from `c`: the routes built for
    `cost`, then the routes built for gate count. -/
def allCandidates (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) : List (Circuit n) :=
  routeCandidates cost fuel c ++ routeCandidates Circuit.gateCount fuel c

/-- The candidate list is `candidateFuns` applied to the input, in order. -/
theorem allCandidates_eq_map (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    allCandidates cost fuel c = (candidateFuns cost fuel).map (fun p => p.2 c) := by
  simp only [allCandidates, candidateFuns, List.map_append, List.map_map, routeCandidates_eq_map]
  rfl

/-- **Every candidate denotes the circuit it came from.** -/
theorem allCandidates_denote (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    ∀ t ∈ c :: allCandidates cost fuel c, unitaryDenote t = unitaryDenote c := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · rfl
  rcases List.mem_append.mp ht with ht | ht
  · exact routeCandidates_denote cost fuel c t ht
  · exact routeCandidates_denote Circuit.gateCount fuel c t ht

/-- **The compiler over every route.** The cheapest of the input and the
    candidates under `cost`. -/
def compileAll (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) : Circuit n :=
  bestBy cost (allCandidates cost fuel c) c

/-- **The compiler over every route preserves the unitary channel.** -/
theorem compileAll_denote_eq (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    unitaryDenote (compileAll cost fuel c) = unitaryDenote c :=
  allCandidates_denote cost fuel c _ (bestBy_mem cost _ c)

/-- No worse than doing nothing. -/
theorem compileAll_le_self (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileAll cost fuel c) ≤ cost c :=
  bestBy_le cost _ c _ (List.mem_cons_self ..)

/-- No worse than the gate-level compiler. -/
theorem compileAll_le_compile (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileAll cost fuel c) ≤ cost (Compiler.compile cost c) :=
  bestBy_le cost _ c _ (by simp [allCandidates, routeCandidates])

/-- No worse than the rule-rewriting optimizer. -/
theorem compileAll_le_rewrite (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileAll cost fuel c) ≤ cost (rewriteFixpointOptimize c) :=
  bestBy_le cost _ c _ (by simp [allCandidates, routeCandidates])

/-- `compileAll` costs at most every candidate it chooses from; the window routes are
    instances (`windowRoute cost c ∈ allCandidates cost fuel c`). -/
theorem cost_compileAll_le (cost : Circuit n → ℕ) (fuel : ℕ) (c d : Circuit n)
    (hd : d ∈ allCandidates cost fuel c) :
    cost (compileAll cost fuel c) ≤ cost d :=
  bestBy_le cost _ c _ (List.mem_cons_of_mem _ hd)

@[deprecated compileAll_le_rewrite (since := "2026-10-09")]
alias compileAll_le_egraph := compileAll_le_rewrite

/-- No worse than the post-passed ZX route. -/
theorem compileAll_le_zx (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileAll cost fuel c) ≤ cost (zxCompileFrontierPost cost fuel c) :=
  bestBy_le cost _ c _ (by simp [allCandidates, routeCandidates])

/-- Compiling over every route for gate count. -/
def compileAllGates (fuel : ℕ) (c : Circuit n) : Circuit n :=
  compileAll Circuit.gateCount fuel c

/-- No worse than any route built for gate count. -/
theorem cost_compileAll_le_gateRoute (cost : Circuit n → ℕ) (fuel : ℕ) (c d : Circuit n)
    (hd : d ∈ routeCandidates Circuit.gateCount fuel c) :
    cost (compileAll cost fuel c) ≤ cost d :=
  cost_compileAll_le cost fuel c d (List.mem_append_right _ hd)

/-- No worse under `cost` than the answer of the compiler for gate count. -/
theorem cost_compileAll_le_compileAllGates (cost : Circuit n → ℕ) (fuel : ℕ) (c : Circuit n) :
    cost (compileAll cost fuel c) ≤ cost (compileAllGates fuel c) := by
  rcases List.mem_cons.mp
      (bestBy_mem Circuit.gateCount (allCandidates Circuit.gateCount fuel c) c) with h | h
  all_goals
    show cost (compileAll cost fuel c) ≤
      cost (bestBy Circuit.gateCount (allCandidates Circuit.gateCount fuel c) c)
  · rw [h]
    exact compileAll_le_self cost fuel c
  · rcases List.mem_append.mp h with h | h <;> exact cost_compileAll_le_gateRoute cost fuel c _ h

/-- Compiling over every route for T-count. -/
def compileAllT (fuel : ℕ) (c : Circuit n) : Circuit n :=
  compileAll CatCrypt.Quantum.Optimization.TCountOpt.tCount fuel c

/-- The T-count compiler's answer has at most the T-count of the gate-count
    compiler's answer. -/
theorem tCount_compileAllT_le_compileAllGates (fuel : ℕ) (c : Circuit n) :
    CatCrypt.Quantum.Optimization.TCountOpt.tCount (compileAllT fuel c)
      ≤ CatCrypt.Quantum.Optimization.TCountOpt.tCount (compileAllGates fuel c) :=
  cost_compileAll_le_compileAllGates _ fuel c

/-- T-count first, gate count second: the lexicographic metric, as one number.
    A circuit of fewer than `2^16` gates never trades a `T` for gates. -/
def costTG (c : Circuit n) : ℕ :=
  CatCrypt.Quantum.Optimization.TCountOpt.tCount c * 2 ^ 16 + c.gateCount

/-- Compiling over every route for T-count, then gate count. -/
def compileAllTG (fuel : ℕ) (c : Circuit n) : Circuit n :=
  compileAll costTG fuel c

/-- Under `costTG`, a candidate of fewer than `2^16` gates and fewer `T`s than
    the answer would have been cheaper: the answer's T-count is at most any
    such candidate's. -/
theorem tCount_compileAllTG_le (fuel : ℕ) (c d : Circuit n)
    (hd : d ∈ c :: allCandidates costTG fuel c) (hsmall : d.gateCount < 2 ^ 16) :
    CatCrypt.Quantum.Optimization.TCountOpt.tCount (compileAllTG fuel c)
      ≤ CatCrypt.Quantum.Optimization.TCountOpt.tCount d := by
  have h := bestBy_le costTG (allCandidates costTG fuel c) c d hd
  unfold compileAllTG compileAll
  generalize bestBy costTG (allCandidates costTG fuel c) c = b at h ⊢
  simp only [costTG] at h
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [h16] at h hsmall
  omega

#guard (rewriteFixpointOptimize hhhhF).gateCount = 0
#guard (rewriteFixpointOptimize hsF).gateCount = 2
#guard (rewriteFixpointOptimize cnotF).gateCount = 1
#guard (compileAllGates 30 hhhhF).gateCount = 0
#guard (compileAllGates 30 hsF).gateCount = 2
#guard (compileAllGates 30 cnotF).gateCount = 1

/-! `grover_n2` under every route: 16 gates in, 8 out. `Compiler.compile` alone
reaches 11 and VOQC's published figure is 14 (`IntegratedBench`). -/

#guard (compileAllGates 30 Benchmark.QASMBenchReal.grover2).gateCount = 8

end CatCrypt.Quantum.ZXGraph.Builder
