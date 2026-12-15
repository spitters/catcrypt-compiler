/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Benchmark.QrunchCompile

/-!
# Routing behind a checker

An untrusted router returns a map `τ` from device wires to program wires at the start and a
statement list `r` on the device wires with `swap` statements. The checker `routeCheck` accepts
when every multi-qubit statement of `r` lies on an edge of the coupling map and the scan
`SwapElide.elideFrom τ r`, which undoes the swaps, gives the program up to the order of
commuting statements (`QrunchBlock.stmtComm`). The router may be any function: the theorems hold
for every output the checker accepts.

A router outside Lean returns a schedule (`RouteStep`): the start map, and an ordered list of
`swap a b` and `emit k`, the `k`-th program statement. Lean builds `r` from the program
(`buildRoute`), so the statements of `r` are the program's own and a router's rewriting of angles
or of swaps does not reach the checker.

## Main definitions

* `routedB` — the executable edge test, equivalent to `QrunchConnect.Routed` (`routedB_iff`).
* `pullQ`, `sameUpToComm` — equality of statement lists up to the order of commuting
  statements.
* `routeCheck`, `routeChecked` — the routing checker and the checked router.
* `RouteStep`, `buildRoute`, `scheduleRouter` — the schedule interface.
* `routeFileWith`, `requestRoute` — the driver `--route <file>`.

## Main statements

* `qelibListMatrix_of_sameUpToComm` — lists equal up to commuting statements have one matrix.
* `routeChecked_sound` — an accepted output is routed and realises the program up to the
  tracked permutations, for every router.
* `norm_routeThenCompile_sub_le` — route, then compile without swap elision: the output is
  routed and within the bound of the program, up to the phase and the two maps.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.OpenQASMImport (QGate)
open CatCrypt.Quantum.Qelib (qelibListMatrix qelibMatrix)
open CatCrypt.Quantum.SwapElide (elideFrom wireMatrix relabelQ wireMatrix_one
  qelibListMatrix_mul_wireMatrix_elideFrom)
open CatCrypt.Quantum.QrunchBlock (stmtComm stmtComm_sound)
open CatCrypt.Quantum.QrunchConnect (Routed cxPairs stmtPairs StagePairs routed_compileQGates)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.Optimization.HardwareRouting (CouplingGraph)
open CatCrypt.Quantum.Optimization.ResynthLevel (Resynth)
open CatCrypt.Quantum.Dialect (Objective)

namespace CatCrypt.Quantum.Optimization.RouteCheck

variable {n : ℕ}

/-! ## The edge test -/

/-- The pair `a`, `b` is an edge of the coupling map in one direction or the other. -/
def edgeOK (cg : CouplingGraph n) (a b : Fin n) : Bool := cg a b || cg b a

/-- Every qubit pair of a statement is an edge of the coupling map. -/
def stmtRouted (cg : CouplingGraph n) : QGate n → Bool
  | .cx a b | .cz a b | .swap a b | .cp a b _ => edgeOK cg a b
  | .ccx a b c | .ccz a b c => edgeOK cg a b && edgeOK cg a c && edgeOK cg b c
  | _ => true

/-- The executable edge test of a statement list. -/
def routedB (cg : CouplingGraph n) (l : List (QGate n)) : Bool := l.all (stmtRouted cg)

/-- The edge test of a statement is the edge condition on its qubit pairs. -/
theorem stmtRouted_iff (cg : CouplingGraph n) (g : QGate n) :
    stmtRouted cg g = true ↔
      ∀ a b : Fin n, s(a, b) ∈ stmtPairs g → cg a b = true ∨ cg b a = true := by
  cases g <;> simp [stmtRouted, stmtPairs, edgeOK] <;> grind

/-- **The edge test decides routing.** -/
theorem routedB_iff (cg : CouplingGraph n) (l : List (QGate n)) :
    routedB cg l = true ↔ Routed cg l := by
  simp only [routedB, Routed, cxPairs, List.all_eq_true, stmtRouted_iff, List.mem_flatMap]
  grind

/-! ## Equality up to the order of commuting statements -/

/-- Remove the first occurrence of `g` from a list when every statement before it commutes
with `g` by `stmtComm`; `none` otherwise. -/
def pullQ (g : QGate n) : List (QGate n) → Option (List (QGate n))
  | [] => none
  | h :: l =>
    if h = g then some l
    else if stmtComm g h then (pullQ g l).map (h :: ·) else none

/-- `r` is `qs` up to the order of commuting statements: each statement of `qs` in turn is
pulled to the front of what is left of `r`. -/
def sameUpToComm : List (QGate n) → List (QGate n) → Bool
  | [], [] => true
  | [], _ :: _ => false
  | g :: qs, r =>
    match pullQ g r with
    | some r' => sameUpToComm qs r'
    | none => false

/-- A pulled statement commutes to the front. -/
theorem qelibListMatrix_pullQ {g : QGate n} {r r' : List (QGate n)} (h : pullQ g r = some r') :
    qelibListMatrix r = qelibListMatrix (g :: r') := by
  induction r generalizing r' with
  | nil => simp [pullQ] at h
  | cons x l ih =>
    simp only [pullQ] at h
    split_ifs at h with h1 h2
    · subst h1
      cases h
      rfl
    · obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [qelibListMatrix]
      rw [ih hl']
      simp only [qelibListMatrix, mul_assoc, (stmtComm_sound h2).eq]

/-- **Lists equal up to the order of commuting statements have one matrix.** -/
theorem qelibListMatrix_of_sameUpToComm (qs r : List (QGate n))
    (h : sameUpToComm qs r = true) : qelibListMatrix r = qelibListMatrix qs := by
  induction qs generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons _ _ => simp [sameUpToComm] at h
  | cons g qs ih =>
    simp only [sameUpToComm] at h
    split at h
    · next r' hr =>
      rw [qelibListMatrix_pullQ hr]
      simp only [qelibListMatrix, ih r' h]
    · simp at h

/-! ## The checker -/

/-- The routing checker: `r` lies on the coupling map and its swap-free scan from `τ` is the
program `qs` up to the order of commuting statements. -/
def routeCheck (cg : CouplingGraph n) (τ : Equiv.Perm (Fin n)) (qs r : List (QGate n)) : Bool :=
  routedB cg r && sameUpToComm qs (elideFrom τ r).1

/-- An accepted list is routed on the coupling map. -/
theorem routed_of_routeCheck {cg : CouplingGraph n} {τ : Equiv.Perm (Fin n)}
    {qs r : List (QGate n)} (h : routeCheck cg τ qs r = true) : Routed cg r := by
  simp only [routeCheck, Bool.and_eq_true] at h
  exact (routedB_iff cg r).mp h.1

/-- **An accepted list realises the program up to the tracked permutations**: the routed list
after the initial map `τ` is the program followed by the final map. -/
theorem qelibListMatrix_of_routeCheck {cg : CouplingGraph n} {τ : Equiv.Perm (Fin n)}
    {qs r : List (QGate n)} (h : routeCheck cg τ qs r = true) :
    qelibListMatrix r * wireMatrix τ = wireMatrix (elideFrom τ r).2 * qelibListMatrix qs := by
  simp only [routeCheck, Bool.and_eq_true] at h
  rw [← qelibListMatrix_of_sameUpToComm _ _ h.2]
  exact qelibListMatrix_mul_wireMatrix_elideFrom τ r

/-- The checked router: the value of the untrusted `router` when the checker accepts it. -/
def routeChecked (cg : CouplingGraph n)
    (router : List (QGate n) → Equiv.Perm (Fin n) × List (QGate n)) (qs : List (QGate n)) :
    Option (Equiv.Perm (Fin n) × List (QGate n)) :=
  let o := router qs
  if routeCheck cg o.1 qs o.2 then some o else none

/-- **The checked router is correct for every router.** -/
theorem routeChecked_sound {cg : CouplingGraph n}
    {router : List (QGate n) → Equiv.Perm (Fin n) × List (QGate n)} {qs r : List (QGate n)}
    {τ : Equiv.Perm (Fin n)} (h : routeChecked cg router qs = some (τ, r)) :
    Routed cg r ∧
      qelibListMatrix r * wireMatrix τ = wireMatrix (elideFrom τ r).2 * qelibListMatrix qs := by
  simp only [routeChecked] at h
  split_ifs at h with hc
  have e := Option.some.inj h
  rw [e] at hc
  exact ⟨routed_of_routeCheck hc, qelibListMatrix_of_routeCheck hc⟩

/-- **Route, then compile without swap elision**, at any objective: the program followed by the
final map is within the bound of the output after the initial map, up to the phase. -/
theorem norm_routeChecked_compile_sub_le {cg : CouplingGraph n}
    {stage : Circuit n → Resynth n} (hS : StageBound stage) (k : ℕ) (snap : Bool)
    (cost : Objective)
    {router : List (QGate n) → Equiv.Perm (Fin n) × List (QGate n)} {qs r : List (QGate n)}
    {τ : Equiv.Perm (Fin n)} (h : routeChecked cg router qs = some (τ, r))
    (hne : (compileQGates stage k false snap r cost).rounds ≠ []) :
    ‖wireMatrix (elideFrom τ r).2 * qelibListMatrix qs -
        (Complex.exp (-(Complex.I *
            (sumPhase (compileQGates stage k false snap r cost).rounds).toReal)) •
          qelibListMatrix (compileQGates stage k false snap r cost).out) * wireMatrix τ‖ ≤
      ((compileQGates stage k false snap r cost).snapEps +
        sumEps (compileQGates stage k false snap r cost).rounds : ℚ) := by
  have hc := norm_compileQGates_sub_le hS k false snap r cost hne
  have hperm : (compileQGates stage k false snap r cost).perm = 1 := by
    simp [compileQGates, prepQ]
  have hU : wireMatrix τ ∈ unitary (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
    (RoutingPerm.qubitPermUnitary _).prop
  rw [← (routeChecked_sound h).2, ← sub_mul, CStarRing.norm_mul_mem_unitary _ hU]
  simpa [hperm, wireMatrix_one] using hc

/-- **Route, then compile without swap elision.** The output is routed, and the program followed
by the final map is within the bound of the output after the initial map, up to the phase. -/
theorem norm_routeThenCompile_sub_le {cg : CouplingGraph n} {stage : Circuit n → Resynth n}
    (hS : StageBound stage) (hP : StagePairs stage) (k : ℕ) (snap : Bool)
    {router : List (QGate n) → Equiv.Perm (Fin n) × List (QGate n)} {qs r : List (QGate n)}
    {τ : Equiv.Perm (Fin n)} (h : routeChecked cg router qs = some (τ, r))
    (hne : (compileQGates stage k false snap r).rounds ≠ []) :
    Routed cg (compileQGates stage k false snap r).out ∧
      ‖wireMatrix (elideFrom τ r).2 * qelibListMatrix qs -
          (Complex.exp (-(Complex.I *
              (sumPhase (compileQGates stage k false snap r).rounds).toReal)) •
            qelibListMatrix (compileQGates stage k false snap r).out) * wireMatrix τ‖ ≤
        ((compileQGates stage k false snap r).snapEps +
          sumEps (compileQGates stage k false snap r).rounds : ℚ) :=
  ⟨routed_compileQGates hP k snap (routeChecked_sound h).1,
    norm_routeChecked_compile_sub_le hS k snap .cx h hne⟩

/-! ## The schedule interface -/

/-- A step of a routing schedule: a `swap` of two device wires, or the emission of the
`k`-th program statement on the device wires that hold its qubits. -/
inductive RouteStep (n : ℕ) where
  | swap (a b : Fin n)
  | emit (k : ℕ)
  deriving Repr

/-- The routed list of a schedule from the start map `σ`: a `swap a b` is emitted and multiplies
the map on the right by `swap a b`, as `elideFrom` does; `emit k` emits the program statement
`k` relabelled by the inverse map, and nothing when `k` is out of range. -/
def buildRoute (qs : Array (QGate n)) : Equiv.Perm (Fin n) → List (RouteStep n) → List (QGate n)
  | _, [] => []
  | σ, .swap a b :: s => .swap a b :: buildRoute qs (σ * Equiv.swap a b) s
  | σ, .emit k :: s =>
    match qs[k]? with
    | some g => relabelQ σ⁻¹ g :: buildRoute qs σ s
    | none => buildRoute qs σ s

/-- The router of a schedule: the start map and the list `buildRoute` builds from the program. -/
def scheduleRouter (τ : Equiv.Perm (Fin n)) (s : List (RouteStep n)) (qs : List (QGate n)) :
    Equiv.Perm (Fin n) × List (QGate n) :=
  (τ, buildRoute qs.toArray τ s)

/-! ## The driver `--route <file>`

A route file has one entry per line: `map d₀ … d_{N-1}`, the start map (device wire `i` holds
program wire `dᵢ`; `N` is the device size), `edge a b` for each edge of the coupling map, and the
schedule as lines `swap a b` and `emit k` in order. The program is read at the device size
`N`, so the theorems hold on the device register and no padding is needed. -/

/-- The permutation of `Fin N` with values `l`, when `l` lists each of `0, …, N - 1` once. -/
def permOfList? (N : ℕ) (l : List ℕ) : Option (Equiv.Perm (Fin N)) :=
  if l.length = N ∧ l.all (· < N) then
    let f : Fin N → Fin N := fun i => ⟨l.getD i.val 0 % N, Nat.mod_lt _ (Fin.pos i)⟩
    let g : Fin N → Fin N := fun j => ((List.finRange N).find? (f · = j)).getD j
    if h : (∀ i, g (f i) = i) ∧ ∀ j, f (g j) = j then some ⟨f, g, h.1, h.2⟩ else none
  else none

/-- A line of a route file. -/
inductive RouteLine where
  | map (l : List ℕ)
  | edge (a b : ℕ)
  | swap (a b : ℕ)
  | emit (k : ℕ)

/-- Read a line of a route file from its words. -/
def parseRouteLine : List String → Option RouteLine
  | "map" :: ds => (ds.mapM String.toNat?).map .map
  | ["edge", a, b] =>
    match a.toNat?, b.toNat? with
    | some a, some b => some (.edge a b)
    | _, _ => none
  | ["swap", a, b] =>
    match a.toNat?, b.toNat? with
    | some a, some b => some (.swap a b)
    | _, _ => none
  | ["emit", k] => k.toNat?.map .emit
  | _ => none

/-- The start map of a route line, if it is one. -/
def RouteLine.map? : RouteLine → Option (List ℕ)
  | .map l => some l
  | _ => none

/-- The edge of a route line, if it is one. -/
def RouteLine.edge? : RouteLine → Option (ℕ × ℕ)
  | .edge a b => some (a, b)
  | _ => none

/-- The schedule step of a route line on `N` wires: `some none` for a map or edge line, `none`
for a swap with an operand outside the device. -/
def RouteLine.step? (N : ℕ) : RouteLine → Option (Option (RouteStep N))
  | .swap a b => if h : a < N ∧ b < N then some (some (.swap ⟨a, h.1⟩ ⟨b, h.2⟩)) else none
  | .emit k => some (some (.emit k))
  | _ => some none

/-- The coupling map of an edge list. -/
def edgeGraph (N : ℕ) (es : List (ℕ × ℕ)) : CouplingGraph N := fun a b => es.contains (a.val, b.val)

open CatCrypt.Quantum.Benchmark.QrunchCompile
open CatCrypt.Quantum.Synthesis.KAKFloat (piLinF piF)
open CatCrypt.Quantum.Synthesis.QrunchFit (roundQ)

/-- Route the OpenQASM 2 source `src` by the route file text `rsrc`, check the route
(`routeChecked` at `scheduleRouter`), compile the routed list without swap elision at the stage
`stage` (`compileQGates stage rounds false snap`, the run of
`norm_routeThenCompile_sub_le`) and return the answer line and the output text. The answer
line is `ok <N> <cx_in> <cx_routed> <cx_out> <gates_out> <phase> <eps> <rounds_run> <τ> <ρ>` or
`error <reason>`: `τ` the start map and `ρ` the final map as `permString` prints them, `<eps>` the
snap bound plus `sumEps` when `bounded` (the stage satisfies `StageBound`) and `unchecked`
otherwise. An output that `routedB` refuses is refused. By `norm_routeThenCompile_sub_le`
`W(ρ) M_in` is within `eps` of `e^{-iΦ} M_out W(τ)` in the `ℓ²` operator norm, `M_in` the matrix of
the program read on the `N` device wires. -/
def routeText (src rsrc : String) (stage : {n : ℕ} → Circuit n → Resynth n)
    (bounded : Bool) (rounds : ℕ := 8) (snap : Bool := true) : Except String (String × String) := do
  if let some e := registerError? src then throw e
  let words := (rsrc.splitOn "
").map fun l => (l.trimAscii.toString.splitOn " ").filter (· ≠ "")
  let some ls := (words.filter (· ≠ [])).mapM parseRouteLine |
    throw "error a line of the route file is not map, edge, swap or emit"
  let some ds := ls.findSome? RouteLine.map? | throw "error no map line in the route file"
  let N := ds.length
  let some τ := permOfList? N ds | throw "error the map line is not a permutation of the device"
  let some steps := (ls.mapM (RouteLine.step? N)).map List.reduceOption |
    throw "error a swap operand outside the device"
  let cg := edgeGraph N (ls.filterMap RouteLine.edge?)
  let some m := OpenQASMImport.qregSize src | throw "error no qreg declaration"
  if N < m then throw "error the program has more qubits than the device"
  let some qs := OpenQASMBytes.importQB N src.toUTF8 |
    throw "error a line the importer does not recognise"
  unless qs.all operandsDistinct do throw "error a gate statement with repeated operands"
  let some (τ', r) := routeChecked cg (scheduleRouter τ steps) qs |
    throw "error the checker refuses the route"
  let o := compileQGates stage rounds false snap r
  let rs := o.rounds
  let some _ := rs.head? |
    throw "error a statement with repeated operands or a real-valued Rz in the output"
  let qOut := o.out
  unless routedB cg qOut do throw "error the output leaves the coupling map"
  let eps := if bounded then epsString (o.snapEps + sumEps rs) else "unchecked"
  let phase := -piLinF (sumPhase rs)
  let twoPi := 2 * piF
  let phase := phase - twoPi * Float.round (phase / twoPi)
  pure (s!"ok {N} {QrunchFuse.cxCount qs} {QrunchFuse.cxCount r} {QrunchFuse.cxCount qOut} \
    {qOut.length} {roundQ phase} {eps} {rs.length} {permString τ'} \
    {permString (elideFrom τ' r).2}", QrunchBasis.printQelib N qOut)

/-- Route the OpenQASM 2 file `inp` by the route file `routeF` as `routeText` does, write the
output to `outp` and return the answer line. -/
def routeFileWith (inp routeF outp : String) (stage : {n : ℕ} → Circuit n → Resynth n)
    (bounded : Bool) (rounds : ℕ := 8) (snap : Bool := true) : IO String := do
  let src ← IO.FS.readFile inp
  let rsrc ← IO.FS.readFile routeF
  match routeText src rsrc stage bounded rounds snap with
  | .error e => pure e
  | .ok (ans, text) =>
    IO.FS.writeFile outp text
    pure ans

/-- The route file of a request and its other arguments. -/
def routeArg : List String → Option (String × List String)
  | [] => none
  | "--route" :: f :: rest => some (f, rest)
  | a :: rest => (routeArg rest).map fun p => (p.1, a :: p.2)

/-- The answer to the arguments of one request: with `--route <file>`,
`<in.qasm> <out.qasm> [level] --route <file> [--check] [--no-snap] [--rounds k]` is answered by
`routeFileWith` at `levelStage` under the `cx` objective; without it, by `request`. -/
def requestRoute (args : List String) : IO String :=
  match routeArg args with
  | none => request args
  | some (rf, args) =>
    let check := args.contains "--check"
    let snap := !args.contains "--no-snap"
    let go (inp outp : String) (level : Level) (k : ℕ) : IO String :=
      routeFileWith inp rf outp (fun {_} c => levelStage level check false c)
        (check || level != .l2r) k snap
    match roundsArg (args.filter (· ∉ flagArgs)) with
    | none => pure "error --rounds expects a natural number"
    | some (k, [inp, outp]) => go inp outp .l2r k
    | some (k, [inp, outp, lv]) =>
      match Level.ofString? lv with
      | some l => go inp outp l k
      | none => pure "error level 1, 2 or 2r"
    | some _ => pure "error expected <in.qasm> <out.qasm> [level] --route <file> [--check] \
        [--no-snap] [--rounds k]"

end CatCrypt.Quantum.Optimization.RouteCheck
