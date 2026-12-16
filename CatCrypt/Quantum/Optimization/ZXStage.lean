/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Benchmark.QrunchCompile
public import CatCrypt.Quantum.ZXCompileFrontier

/-!
# The ZX stage of a compile round

A round of `QrunchRound.compileQGates` runs a stage `Circuit n → Resynth n` on the circuit of its
statements. `passStage p stage` runs a pass `p : Circuit n → Circuit n` first and the stage
on its output. The ZX stage `zxStage` is the instance at a ZX route (`Route.run`: the graph
pass `zxPass` or the frontier extraction `zxCompileFrontier`) and a level stage of the compiler
executable (`QrunchCompile.levelStage`).

The ZX routes preserve the unitary channel (`unitaryDenote`) and record no global phase, so
the ZX stage is not shown to satisfy `QrunchRound.StageBound`. What holds is
`passStage_bound`: the output of the stage is within the bound of the level stage of a circuit
whose channel is the channel of the input. The executable reports the bound at level `2` and,
with `--check`, at level `2r`; it holds up to some global phase
(`ZXStagePhase.exists_phase_norm_compileQGates_zxStage_l2_sub_le`).

The statement-level compiler `zxCompileQ` maps qelib1 statements to qelib1 statements, and
`compileFileZX` / `request` run it on OpenQASM 2 files (`lake exe catq-zx-compile`).

## Main definitions

* `passStage` — a stage behind a pass.
* `Route` — the ZX routes: `pass` and `frontier`.
* `zxStage` — the ZX stage of a round.
* `zxCompileQ` — the compile rounds at the ZX stage, on qelib1 statements.
* `request` — the answer to the arguments of one request of `catq-zx-compile`.

## Main results

* `passStage_bound` — a stage behind a channel-preserving pass keeps its bound at a circuit of
  the same channel.
* `unitaryDenote_route_run` — each ZX route preserves the unitary channel.
* `zxStage_bound_l2`, `zxStage_bound_l2r` — the instances at levels `2` and checked `2r`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.ZXStage

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.OpenQASMImport (QGate)
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.ZXGraph.Builder (zxPass unitaryDenote_zxPass zxCompileFrontier
  unitaryDenote_zxCompileFrontier)
open CatCrypt.Quantum.Benchmark.QrunchCompile (Level levelStage stageBound_levelStage_l2
  stageBound_levelStage_l2r compileFileWith flagArgs costArg roundsArg)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The stage `stage` run on the output of the pass `p`. -/
def passStage (p : Circuit n → Circuit n) (stage : Circuit n → Resynth n) (c : Circuit n) :
    Resynth n :=
  stage (p c)

/-- **A stage behind a channel-preserving pass.** When `p` preserves the unitary channel and
`stage` satisfies its bound, the output of `passStage p stage` at `c` is within the bound of the
unitary of the circuit `p c`, whose channel is the channel of `c`. -/
theorem passStage_bound {p : Circuit n → Circuit n} {stage : Circuit n → Resynth n}
    (hp : ∀ c, unitaryDenote (p c) = unitaryDenote c) (hS : QrunchRound.StageBound stage)
    (c : Circuit n) :
    unitaryDenote (p c) = unitaryDenote c ∧
      ‖listMatrix (passStage p stage c).out -
          Complex.exp (Complex.I * ((passStage p stage c).phase : ℂ)) •
            (RoutingPerm.circuitUnitary (p c)).val‖ ≤
        ((passStage p stage c).eps : ℝ) :=
  ⟨hp c, hS (p c)⟩

/-- The ZX routes: the graph pass `zxPass` on the Clifford+T runs, and the frontier
extraction `zxCompileFrontier` of the whole circuit. -/
inductive Route where
  /-- `zxPass`: each maximal run the front accepts is reduced and checked. -/
  | pass
  /-- `zxCompileFrontier`: the reduced graph of the circuit, read back off its frontier. -/
  | frontier
  deriving DecidableEq, Repr

/-- The route named by a request argument: `pass` or `frontier`. -/
def Route.ofString? : String → Option Route
  | "pass" => some .pass
  | "frontier" => some .frontier
  | _ => none

/-- The pass of a route at the fuel `fuel`; `zxRounds` is the number of rounds of `zxPass`. -/
def Route.run (r : Route) (fuel zxRounds : ℕ) (c : Circuit n) : Circuit n :=
  match r with
  | .pass => zxPass fuel zxRounds c
  | .frontier => zxCompileFrontier fuel c

/-- **Each ZX route preserves the unitary channel** (`unitaryDenote_zxPass`,
`unitaryDenote_zxCompileFrontier`). -/
theorem unitaryDenote_route_run (r : Route) (fuel zxRounds : ℕ) (c : Circuit n) :
    unitaryDenote (r.run fuel zxRounds c) = unitaryDenote c := by
  cases r
  · exact unitaryDenote_zxPass fuel zxRounds c
  · exact unitaryDenote_zxCompileFrontier fuel c

/-- The ZX stage of a round: the route `r`, then the level stage `levelStage level check tSafe`. -/
def zxStage (r : Route) (fuel zxRounds : ℕ) (level : Level) (check tSafe : Bool) :
    Circuit n → Resynth n :=
  passStage (r.run fuel zxRounds) (levelStage level check tSafe)

/-- **The ZX stage at level `2`**: its output is within the bound of level `2` of a circuit
whose channel is the channel of the input. -/
theorem zxStage_bound_l2 (r : Route) (fuel zxRounds : ℕ) (check tSafe : Bool) (c : Circuit n) :
    unitaryDenote (r.run fuel zxRounds c) = unitaryDenote c ∧
      ‖listMatrix (zxStage r fuel zxRounds .l2 check tSafe c).out -
          Complex.exp (Complex.I * ((zxStage r fuel zxRounds .l2 check tSafe c).phase : ℂ)) •
            (RoutingPerm.circuitUnitary (r.run fuel zxRounds c)).val‖ ≤
        ((zxStage r fuel zxRounds .l2 check tSafe c).eps : ℝ) :=
  passStage_bound (unitaryDenote_route_run r fuel zxRounds)
    (stageBound_levelStage_l2 check tSafe) c

/-- **The ZX stage at the checked level `2r`**: its output is within the bound of the checked
fits of a circuit whose channel is the channel of the input. -/
theorem zxStage_bound_l2r (r : Route) (fuel zxRounds : ℕ) (tSafe : Bool) (c : Circuit n) :
    unitaryDenote (r.run fuel zxRounds c) = unitaryDenote c ∧
      ‖listMatrix (zxStage r fuel zxRounds .l2r true tSafe c).out -
          Complex.exp (Complex.I * ((zxStage r fuel zxRounds .l2r true tSafe c).phase : ℂ)) •
            (RoutingPerm.circuitUnitary (r.run fuel zxRounds c)).val‖ ≤
        ((zxStage r fuel zxRounds .l2r true tSafe c).eps : ℝ) :=
  passStage_bound (unitaryDenote_route_run r fuel zxRounds)
    (stageBound_levelStage_l2r tSafe) c

/-- The output statements of at most `k` compile rounds at the ZX stage
(`QrunchRound.compileQGates`). -/
def zxCompileQ (r : Route) (fuel zxRounds : ℕ) (level : Level) (check tSafe : Bool) (k : ℕ)
    (elide snap : Bool) (qs : List (QGate n)) (cost : Dialect.Objective := .cx) : List (QGate n) :=
  (QrunchRound.compileQGates (zxStage r fuel zxRounds level check tSafe) k elide snap qs cost).out

/-- The value of the option `flag` in `args` (its last occurrence) and the other arguments. -/
def optArg (flag : String) : List String → Option String × List String
  | [] => (none, [])
  | [a] => (none, [a])
  | a :: v :: rest =>
    if a = flag then
      let (o, l) := optArg flag rest
      (o.orElse fun _ => some v, l)
    else
      let (o, l) := optArg flag (v :: rest)
      (o, a :: l)

/-- Compile the OpenQASM 2 file `inp` into `outp` as `QrunchCompile.compileFile` does, with the
ZX stage `zxStage r fuel zxRounds level check cost.tFirst` in every round. The answer line is
that of `compileFile`. At level `2`, and at level `2r` with `check`, `<eps>` is the snap bound
plus `QrunchRound.sumEps`; at level `1`, and at `2r` without `check`, it is `unchecked`.

The bound holds up to some global phase: by
`ZXStagePipeline.exists_phase_norm_zxPipeline_sub_le` there is a real `φ` with
`‖M_in - W(π) e^{iφ} M_out‖ ≤ eps` in the `ℓ²` operator norm, `M_in` the qelib1 matrix of the
statements read from the input. Toffoli raising, block cancellation, swap raising and swap
absorption keep the qelib1 matrix, so the bound of the rounds
(`ZXStagePhase.exists_phase_norm_compileQGates_sub_le` at `stageBoundEx_zxStage_l2` and
`stageBoundEx_zxStage_l2r`) carries over to the input.
The ZX routes record no global phase, so `<phase>` is the phase recorded by the level stages
(`QrunchRound.sumPhase`) and is not the `φ` of that bound. -/
def compileFileZX (inp outp : String) (r : Route) (fuel zxRounds : ℕ) (level : Level)
    (check : Bool) (rounds : ℕ) (elide snap : Bool) (cost : Dialect.Objective) : IO String :=
  compileFileWith inp outp (fun {_} c => zxStage r fuel zxRounds level check cost.tFirst c)
    (level == .l2 || (level == .l2r && check)) rounds elide snap cost

/-- The usage line of `catq-zx-compile`. -/
def usage : String :=
  "error expected <in.qasm> <out.qasm> [level] [--route pass|frontier] [--fuel f] " ++
    "[--zx-rounds r] [--check] [--no-elide] [--no-snap] [--rounds k] " ++
    "[--cost cx-stmts|tcost-stmts|volume]"

/-- The answer to the arguments of one request,
    `<in.qasm> <out.qasm> [level] [--route pass|frontier] [--fuel f] [--zx-rounds r] [--check]
    [--no-elide] [--no-snap] [--rounds k] [--cost cx-stmts|tcost-stmts|volume]`; the defaults
    are level `2`, route `pass`, fuel `400`, one ZX round and `8` compile rounds. -/
def request (args : List String) : IO String := do
  let check := args.contains "--check"
  let elide := !args.contains "--no-elide"
  let snap := !args.contains "--no-snap"
  let (route?, args) := optArg "--route" args
  let (fuel?, args) := optArg "--fuel" args
  let (zr?, args) := optArg "--zx-rounds" args
  let some r := Route.ofString? (route?.getD "pass") | pure "error --route expects pass or frontier"
  let some fuel := (fuel?.getD "400").toNat? | pure "error --fuel expects a natural number"
  let some zr := (zr?.getD "1").toNat? | pure "error --zx-rounds expects a natural number"
  match costArg args with
  | none => pure "error --cost expects cx-stmts, tcost-stmts or volume"
  | some (cost, args) =>
    match roundsArg (args.filter (· ∉ flagArgs)) with
    | none => pure "error --rounds expects a natural number"
    | some (k, [inp, outp]) => compileFileZX inp outp r fuel zr .l2 check k elide snap cost
    | some (k, [inp, outp, lv]) =>
      match Level.ofString? lv with
      | some l => compileFileZX inp outp r fuel zr l check k elide snap cost
      | none => pure "error level 1, 2 or 2r"
    | some _ => pure usage

/-- Answer the request lines of `request` on standard input until it ends. -/
partial def serve : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let rec loop : IO Unit := do
    let l ← stdin.getLine
    if l.isEmpty then return
    let args := (l.trimAscii.toString.splitOn " ").filter (· ≠ "")
    let ans ← try request args catch e => pure s!"error {e}"
    stdout.putStrLn ans
    stdout.flush
    loop
  loop

end CatCrypt.Quantum.Optimization.ZXStage
