/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import Lean

/-!
# Reach of the optimisation passes from the compiler routes

`#pass_reach "out.tsv" r₁ r₂ …` computes, for every module of the environment whose name marks it
as a pass module (`isPassModule`), how many of its definitions each root `rᵢ` reaches. A
definition reaches the constants its value uses, transitively; theorems are not followed; an
`implemented_by` target and a `csimp` replacement count as used. The command writes one
tab-separated row per pass module: the module, its definition count, the count reached from each
root, the reached definitions (at most forty) and the entry candidates (definitions of the module
that no other definition of the module uses, at most twelve, a reached one marked `*`).

`main` is the executable `pass-reach`. It imports the modules that declare the compiler routes,
computes the reach of each route and checks the pass registry `PASSES.tsv` of the repository
against it: every pass module of the import closure has a row, every row `on-route(r)` has an
entry definition reached from `r`, and every module with a reached entry definition is marked
`on-route`.

## Main definitions

* `reach`: the definitions a set of roots uses, transitively, through definition values,
  `implemented_by` targets and `csimp` replacements.
* `isPassModule`: the modules whose name marks them as a pass.
* `failures`: the three conditions of the registry check, for given reach sets and rows.
* `producerKeys`, `unreachedProducers`: the kernel-producer roots and the `kernel-producer`
  rows that none of them reaches.
* `main`: the executable `pass-reach`.
-/

namespace CatCrypt.Crypto.Optimizer.PassReach

open Lean Elab Command

/-- The constants that the definition `n` uses: those of its value (none for a theorem), its
    `implemented_by` target and its `csimp` replacement. -/
def succs (env : Environment) (n : Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  match env.find? n with
  | some ci =>
    unless ci.isTheorem do
      if let some v := ci.value? (allowOpaque := true) then
        out := out ++ v.getUsedConstants
  | none => pure ()
  if let some t := Compiler.getImplementedBy? env n then out := out.push t
  if let some t := (Compiler.CSimp.ext.getState env).map.find? n then out := out.push t.toDeclName
  return out

/-- The definitions reached from `roots`, the roots included. -/
partial def reach (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := roots
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    for m in succs env n do
      unless seen.contains m do todo := todo.push m
  return seen

/-- Words of a module name that mark a pass module. -/
def passWords : List String :=
  ["Inline", "CSE", "CopyProp", "Spill", "RegAlloc", "Coalesce", "Sched", "Select", "Fuse",
   "Elim", "Pass", "Unroll", "Hoist", "LICM", "Vectoriz", "Peephole", "Reload", "Remat",
   "Optimi", "DCE", "DeadCode", "ConstFold", "StrengthReduce", "Forward", "Uncompute",
   "Mem2Reg", "Rewrite", "Canonical", "Strengthen", "Isel", "InstrSelect", "Reschedule",
   "Legaliz", "Fold", "Narrow", "Montify", "Egraph", "Saturat", "Pipeline", "OptBlocks",
   "CryptOpt"]

/-- Name prefixes of the compiler's modules. -/
def passScopes : List Name :=
  [`CatCrypt.Crypto.Optimizer, `CatCrypt.Crypto.SecureCompilation, `CatCrypt.Crypto.Hax,
   `CatCrypt.Crypto.Jasmin, `CatCrypt.Hax]

/-- Last components that mark a test, probe, census, bench, driver or reach-checker module. -/
def nonPassSuffixes : List String :=
  ["Test", "Tests", "Probe", "Census", "Bench", "Main", "Draft", "Skeleton", "Kat", "KAT", "Demo",
   "Reach"]

/-- A pass module: a module under `passScopes`, outside a `Demos` directory, whose last
    component does not end in one of `nonPassSuffixes`, and which lies under `Optimizer` or
    has a component after the first that ends in `Opt` or contains one of `passWords`. -/
def isPassModule (m : Name) : Bool :=
  let cs := m.components.map toString
  let last := m.getString!
  passScopes.any (·.isPrefixOf m) && !cs.contains "Demos" &&
    !nonPassSuffixes.any (last.endsWith ·) &&
    (cs.contains "Optimizer" ||
      (cs.drop 1).any fun c =>
        c.endsWith "Opt" || passWords.any fun w => (c.splitOn w).length > 1)

/-- A definition counted in a module: a definition or opaque constant whose name is not
    internal, not a matcher, not a projection and not an auxiliary recursor. -/
def countedDef (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo _) | some (.opaqueInfo _) =>
    !n.isInternalDetail && !Meta.isMatcherCore env n && !(env.isProjectionFn n) &&
      !isAuxRecursor env n && !isNoConfusion env n &&
      !(["ctorIdx", "noConfusionType", "ctorElimType", "ctorElim"].contains n.getString!)
  | _ => false

/-- The counted definitions of the module with index `i`. -/
def moduleDefs (env : Environment) (i : Nat) : Array Name :=
  match env.header.moduleData[i]? with
  | some d => d.constNames.filter (countedDef env)
  | none => #[]

/-- The definitions of `defs` that no other definition of `defs` uses. -/
def entries (env : Environment) (defs : Array Name) : Array Name :=
  let used : NameSet := defs.foldl (init := {}) fun s n =>
    (succs env n).foldl (init := s) fun s m => if m == n then s else s.insert m
  defs.filter fun n => !used.contains n

/-- One row per pass module: the module, its definition count, the count reached from each
    root, the reached definitions and the entry candidates, a reached one marked `*`. -/
def rows (env : Environment) (reached : Array NameSet) : Array String := Id.run do
  let mut out : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless isPassModule m do continue
    let defs := moduleDefs env i
    let counts := reached.map fun s => toString (defs.filter s.contains).size
    let anyR := defs.filter fun n => reached.any (·.contains n)
    let ent := (entries env defs).map fun n =>
      if anyR.contains n then toString n ++ "*" else toString n
    let cols := #[toString m, toString defs.size] ++ counts ++
      #[",".intercalate (anyR.toList.take 40 |>.map toString),
        ",".intercalate (ent.toList.take 12)]
    out := out.push ("\t".intercalate cols.toList)
  return out

/-- `#pass_reach "out.tsv" r₁ r₂ …`: writes the rows of `rows` for the roots `rᵢ` to the
    file, under a header line, and logs the row count. A root missing from the environment is an
    error. -/
elab "#pass_reach " out:str roots:ident* : command => do
  let env ← getEnv
  let names := roots.map (·.getId)
  for n in names do
    unless env.contains n do throwError "pass_reach: unknown root {n}"
  let reached := names.map fun n => reach env #[n]
  let rs := rows env reached
  let hdr := "\t".intercalate
    (["module", "defs"] ++ (names.toList.map fun n => toString n.getString!) ++
      ["reached", "entries"])
  IO.FS.writeFile out.getString ("\n".intercalate (hdr :: rs.toList) ++ "\n")
  logInfo m!"pass_reach: {rs.size} pass modules, reach sizes {reached.map (·.size)}"

/-- The routes: the short name a registry row uses and the root definition. `main` is the command
    line of `linked-kernel-emit`. -/
def routeRoots : List (String × Name) :=
  [("compileA", `CatCrypt.Crypto.SecureCompilation.Haxc.compileA),
   ("compileRegion", `CatCrypt.Crypto.SecureCompilation.Haxc.compileRegion),
   ("regionBackF", `CatCrypt.Crypto.SecureCompilation.Haxc.FrameAtTable.regionBackF),
   ("frameCompile", `CatCrypt.Crypto.SecureCompilation.HashTemplate.frameCompile),
   ("fieldRegionFront", `CatCrypt.Crypto.SecureCompilation.Haxc.FieldLower.fieldRegionFront),
   ("fieldCom", `CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs.fieldCom),
   ("fieldRows", `CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit.fieldRows),
   ("rows", `CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit.rows),
   ("fieldBytes", `CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit.fieldBytes),
   ("sha2CompressBody", `CatCrypt.Crypto.SecureCompilation.HashTemplate.sha2CompressBody),
   ("keccakFBody", `CatCrypt.Crypto.SecureCompilation.HashTemplate.keccakFBody),
   ("chachaBlockBody", `CatCrypt.Crypto.SecureCompilation.HashTemplate.chachaBlockBody),
   ("gf128MulBody", `CatCrypt.Crypto.SecureCompilation.HashTemplate.gf128MulBody),
   ("main", `main)]

/-- The routes that are kernel producers: the template compilation of `frameCompile`, the field
    template and its emitter rows, the straight-line hash templates and the command line of
    `linked-kernel-emit`. A `kernel-producer` module is reached from these and from no
    orchestration route. -/
def producerKeys : List String :=
  ["frameCompile", "fieldRegionFront", "fieldCom", "fieldRows", "rows", "fieldBytes",
   "sha2CompressBody", "keccakFBody", "chachaBlockBody", "gf128MulBody", "main"]

/-- The modules whose imports declare every root of `routeRoots`. -/
def rootModules : Array Name :=
  #[`CatCrypt.Crypto.SecureCompilation.Haxc.ComposeV1,
    `CatCrypt.Crypto.SecureCompilation.Haxc.RegionBackend,
    `CatCrypt.Crypto.SecureCompilation.Haxc.FrameAtTable,
    `CatCrypt.Crypto.SecureCompilation.Haxc.FieldLowerChain,
    `CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmitMain]

/-- A row of the registry: the module and its status. -/
structure Row where
  /-- The module the row registers. -/
  module : Name
  /-- The status, such as `on-route(compileA)` or `research`. -/
  status : String

/-- The rows of the tab-separated registry text, its header line skipped. -/
def parseRows (text : String) : Array Row :=
  ((text.splitOn "\n").drop 1).toArray.filterMap fun l =>
    match l.splitOn "\t" with
    | m :: _ :: st :: _ => some { module := m.toName, status := st }
    | _ => none

/-- The routes `r₁+r₂+…` of a status `on-route(r₁+r₂+…)`, `none` for every other status. -/
def onRouteRoots (status : String) : Option (List String) :=
  if status.startsWith "on-route(" && status.endsWith ")" then
    some (((status.drop 9).dropEnd 1).toString.splitOn "+")
  else none

/-- The failures of the registry `reg` against the sets `reached` of definitions reached from
    each route: (a) a pass module of the environment without a row, (b) a row `on-route(r)` of a
    module none of whose entry definitions `r` reaches, (c) a module with an entry definition
    reached from a route whose row is not `on-route`. -/
def failures (env : Environment) (reg : Array Row) (reached : Array (String × NameSet)) :
    Array String := Id.run do
  let mut out : Array String := #[]
  for r in reg do
    if let some rs := onRouteRoots r.status then
      if env.getModuleIdx? r.module |>.isNone then
        out := out.push s!"(b) {r.module}: on-route, but outside the import closure of the routes"
      for x in rs do
        unless reached.any (·.1 == x) do out := out.push s!"(b) {r.module}: unknown route {x}"
  for i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    unless isPassModule m do continue
    let ent := entries env (moduleDefs env i)
    let hit := (reached.filter fun (_, s) => ent.any s.contains).map (·.1)
    match reg.find? (·.module == m) with
    | none => out := out.push s!"(a) {m}: pass module without a row"
    | some r =>
      match onRouteRoots r.status with
      | some rs =>
        for x in rs do
          if reached.any (·.1 == x) && !hit.contains x then
            out := out.push s!"(b) {m}: no entry definition reached from {x}"
      | none =>
        unless hit.isEmpty || (r.status == "kernel-producer" && hit.all producerKeys.contains) do
          out := out.push
            s!"(c) {m}: entry definitions reached from {hit.toList}, status {r.status}"
  return out

/-- The rows of status `kernel-producer` whose module is outside the import closure of the
    routes or has no entry definition reached from a root of `producerKeys`. -/
def unreachedProducers (env : Environment) (reg : Array Row) (reached : Array (String × NameSet)) :
    Array String := Id.run do
  let prod := reached.filter fun (k, _) => producerKeys.contains k
  let mut out : Array String := #[]
  for r in reg do
    if r.status == "kernel-producer" then
      match env.getModuleIdx? r.module with
      | none => out := out.push s!"{r.module}: outside the import closure of the routes"
      | some i =>
        let ent := entries env (moduleDefs env i)
        unless prod.any fun (_, s) => ent.any s.contains do
          out := out.push s!"{r.module}: no entry definition reached from a producer root"
  return out

end CatCrypt.Crypto.Optimizer.PassReach

open Lean CatCrypt.Crypto.Optimizer.PassReach in
/-- `pass-reach REGISTRY [DUMP]`: imports `rootModules`, computes the definitions each route of
    `routeRoots` reaches, prints the `failures` of the registry file `REGISTRY` (by default
    `PASSES.tsv`) and exits with code 1 when there is one, 2 when a route is missing from the
    environment. It also prints, without affecting the exit code, the `unreachedProducers`. With `DUMP`, it also writes the reach table of `rows` to that file. -/
unsafe def main (args : List String) : IO UInt32 := do
  let (path, dump) := match args with
    | [p] => (p, none)
    | [p, d] => (p, some d)
    | _ => ("PASSES.tsv", none)
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (rootModules.map fun m => { module := m }) {} (trustLevel := 1024) (loadExts := true)
  for (k, n) in routeRoots do
    unless env.contains n do
      IO.eprintln s!"pass-reach: route {k} ({n}) is not in the environment"
      return 2
  let reached := routeRoots.toArray.map fun (k, n) => (k, reach env #[n])
  if let some d := dump then
    let hdr := "\t".intercalate
      (["module", "defs"] ++ routeRoots.map (·.1) ++ ["reached", "entries"])
    let rs := rows env (reached.map (·.2))
    IO.FS.writeFile d ("\n".intercalate (hdr :: rs.toList) ++ "\n")
  let reg := parseRows (← IO.FS.readFile path)
  let fs := failures env reg reached
  for f in fs do IO.eprintln f
  let notes := unreachedProducers env reg reached
  for f in notes do IO.eprintln s!"note: {f}"
  IO.println s!"pass-reach: {reg.size} rows, {fs.size} failures, {notes.size} unreached producers"
  return if fs.isEmpty then 0 else 1
