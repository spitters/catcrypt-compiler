/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.CensusCore
import CatCrypt.Crypto.SecureCompilation.Haxc.LinkTable
import CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter
import HaxLean.CertifiedTExprs
import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStages

/-!
# The command line of `haxc` at a table of linkable kernels

The driver of the executables `haxc` (`Haxc/HaxcMain.lean`) and `haxc-linked`
(`Haxc/HaxcLinkedMain.lean`), parametric in a table of linkable kernels
(`LinkTable.Table`). The program reads a hax frontend export (`hax_frontend_export.json`,
written by `cargo hax json`) at run time, computes the typed extraction of every function of
the crate, and runs `compileA` (`Haxc/ComposeV1.lean`) on one function of it, with the
functions the command line declares as linked replaced by the kernels of the table:

```
haxc <hax_frontend_export.json> [--fn NAME] [--name CRATE] [--link FN]... [--stages]
```

## Main definitions

* `exportCrate`: the crate of the extracted functions, as the census takes it.
* `linkInputs`: the layout, the module before linking and the selected kernels of a function.
* `compileLinked`: `compileA` on the module linked from the selection, or the refusal of a
  declared name.
* `refusalReport`, `linkedRefusalReport`: the first refusing stage of `compileA` and its
  construct.
* `run`: the command line at a table.

## Main results

* `compileLinked_spec`: an output of `compileLinked` is the output of `compileA` on the module
  linked from a selection of the declared names in the table, at a module without linked
  functions: the hypotheses of `LinkTable.haxc_correct_table`.
* `compileLinked_correct`: the conclusion of `LinkTable.haxc_correct_table` on every output of
  `compileLinked`.

## The typed extraction

The functions of the export are `Hax.certifiedTExprs` (`HaxLean/CertifiedTExprs.lean`) of
the export text under the options of `scripts/reextract.sh` (no `--emit-classes`, no
`--emit-contracts`, no `--nominal-crates`, no function filter): the terms
`haxpipeT --hax --emit-certified` prints as the `f_texpr` literals of an extraction module,
computed by the definitions `haxpipeT` and `toLeanCertifiedFileTyped` run. An export with a
call through `&mut` outside the write-back rewrite has no extraction, as for `haxpipeT`.

## The compilation

The crate (`exportCrate`) has as constants, declarations and functions all the extracted
functions, as struct layout that of the export (`exportStructs`), and no linked functions.
The module of the function is `crateModuleR` of that crate (the three source rewrites of
`CrateRewrite.rewriteModule`) and the layout is `deriveAbi` of its entry `crateEntryR` with
the literal constants of the crate bound, as `censusRow` computes them for a function of the
census. The names given by `--link` are selected in the table by `LinkTable.select`, at the
names of the functions of the crate and this module; a refusal of the selection is printed
as `LinkTable.LinkError.toString` and the program exits `2`. Otherwise `compileA` runs on the
module with the selected kernels it reaches linked (`linkReached`, the fold of
`HaxModule.linkFn` of `haxc_correct_table`).

On a result of `compileA` the program prints the AT&T assembly of the returned `Lprog`
(`renderLprogAtt`) on standard output, and on standard error the length of the machine code
and the names of the linked kernels the module reaches; the printed assembly holds the code
of the function and not that of the kernels it calls. It exits `0`. On a refusal it prints
the first refusing stage and its construct as the census reports them (`censusRow`,
`pipeRun`) and exits `2`. The target is x86-64 only.

With `--stages`, before `compileA` runs, the conjuncts of `compileA` on the linked module are
evaluated one by one at the data of its linked functions (`LinkedStages.stagesReport`), one
line each on standard error with its value and time; when one is `false` or `none` the program
exits `2` without running `compileA`.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.HaxcCli

open CatCrypt.Crypto.SecureCompilation.Haxc.Census
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkTable (Table LinkError select)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn)

/-- The crate of an extraction with the struct layout `sf`: every extracted function is a
    constant (a literal one is bound by `deriveAbi` and `crateModule`), a declaration and a
    function of the crate. -/
def exportCrate (name : String) (fs : List (String × _root_.Hax.TExpr))
    (sf : _root_.Hax.StructFieldTys := []) : Crate where
  name := name
  consts := fs
  defs := fs.map (·.1)
  fns := fs
  structs := sf

/-- The struct layout of a hax frontend export, as `Hax.certifiedTExprs` reads its struct
    metadata; the empty layout when the export does not parse. -/
def exportStructs (input : String) : _root_.Hax.StructFieldTys :=
  match _root_.parseHaxExport input with
  | .ok json =>
      _root_.Hax.structFieldTysOf
        (_root_.structMetaOfJson (_root_.Hax.ContractEmit.dropContractItems false json))
  | .error _ => []

/-- **The inputs of `compileA` on a function linked from a table**: the layout `σ` that
    `deriveAbi` reads off the entry, the module `m` of `crateModuleR` under `σ`, when it has
    no linked functions, and the selection `ls` of the names `declared` in the table `T`, at
    the names of the functions of the crate; `none` when the layout or the module is refused,
    and the refusal of the selection when it refuses a declared name. -/
def linkInputs (T : Table) (c : Crate) (te : _root_.Hax.TExpr) (declared : List String) :
    Except LinkError (Option (AbiLayout × HaxModule × List LinkedFn)) :=
  match deriveAbi false c.consts (crateEntryR c te) with
  | .error _ => .ok none
  | .ok σ =>
      match crateModuleR c te σ with
      | .error _ => .ok none
      | .ok m =>
          if m.linked.isEmpty then
            (select T (c.fns.map (·.1)) m declared).map fun ls => some (σ, m, ls)
          else .ok none

/-- **`compileA` on the function `fname` linked from the table `T`**: on the inputs of
    `linkInputs`, the output of `compileA` on the module with the selected kernels it reaches
    linked (`linkReached`), or the refusal of a declared name. -/
def compileLinked (T : Table) (c : Crate) (te : _root_.Hax.TExpr) (fname : String)
    (declared : List String) : Except LinkError (Option (Lprog × List (BitVec 8))) :=
  (linkInputs T c te declared).map fun
    | some (σ, m, ls) => compileA (linkReached ls m) σ fname
    | none => none

/-- **An output of `compileLinked` is an output of `compileA` on a module linked from a
    selection in the table**, at a module without linked functions: the hypotheses `hm`, `hs`
    and `hc` of `LinkTable.haxc_correct_table` at the names of the functions of the crate. -/
theorem compileLinked_spec {T : Table} {c : Crate} {te : _root_.Hax.TExpr} {fname : String}
    {declared : List String} {P : Lprog} {bytes : List (BitVec 8)}
    (h : compileLinked T c te fname declared = .ok (some (P, bytes))) :
    ∃ σ m ls, crateModuleR c te σ = .ok m ∧ m.linked = []
      ∧ select T (c.fns.map (·.1)) m declared = .ok ls
      ∧ compileA (linkReached ls m) σ fname = some (P, bytes) := by
  unfold compileLinked linkInputs at h
  split at h
  · simp [Except.map] at h
  · rename_i σ _
    split at h
    · simp [Except.map] at h
    · rename_i m hm
      split at h
      · cases hs : select T (c.fns.map (·.1)) m declared <;> simp_all [Except.map]
        grind
      · simp [Except.map] at h

open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState) in
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsC) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (HaltsO) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg) in
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords) in
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (tabOracle) in
open CatCrypt.Crypto.SecureCompilation.Haxc.AccessBytes (HaltsIn) in
/-- **The compiler theorem on an output of `compileLinked`**: the output is that of
    `compileA` on the module `linkReached ls m` of a module `m` of the crate and a selection
    `ls` of the declared names in the table (`compileLinked_spec`), and on every run of this
    module the conclusion of `LinkTable.haxc_correct_table` holds. -/
theorem compileLinked_correct {T : Table} {c : Crate} {te : _root_.Hax.TExpr} {fname : String}
    {declared : List String} {P : Lprog} {bytes : List (BitVec 8)}
    (h : compileLinked T c te fname declared = .ok (some (P, bytes))) :
    ∃ σ m ls, crateModuleR c te σ = .ok m ∧ select T (c.fns.map (·.1)) m declared = .ok ls
      ∧ ∀ (sa : AState), σ.Regions sa → ∀ v : _root_.Hax.Value,
        haxRuns σ (linkReached ls m) sa v →
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' v
        ∧ sa'.regs "%rsp" = sa.regs "%rsp"
        ∧ (∀ x, SepLogic.X86.Loc.mem x
            ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
          (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
          sa'.mem x = sa.mem x)
        ∧ HaltsIn (layoutMem σ sa) prog 0 sa sa')
      ∨ ∃ cs : List CalleeData,
          cs.Sublist ((linkReached ls m).linked.filterMap LinkedFn.calleeData)
          ∧ cs ≠ [] ∧ (cs.map (·.name)).Nodup
          ∧ ∃ (pc Q : List RInstr) (k : String → Nat) (q : String → List RInstr),
            (∀ c ∈ cs, decodeLprog c.bytes = some (q c.name))
            ∧ decodeLprog (cs.flatMap (·.bytes)) = some Q
            ∧ (∀ c ∈ cs, ∃ A B, Q = A ++ shiftProg A.length (q c.name) ++ B ∧ A.length = k c.name)
            ∧ prog = pc ++ shiftProg pc.length Q
            ∧ (∃ sa', HaltsC aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' v)
            ∧ ∃ sa', HaltsO aMachine (tabOracle cs pc.length k q) pc 0 sa sa'
              ∧ σ.ResultOf sa sa' v) := by
  obtain ⟨σ, m, ls, hmod, hm, hs, hc⟩ := compileLinked_spec h
  exact ⟨σ, m, ls, hmod, hs, fun sa hsep v hrun =>
    LinkTable.haxc_correct_table T _ declared m hm ls hs σ fname P bytes hc sa hsep v hrun⟩

/-- The options of the command line: the export, the function, the crate name and the
    functions declared as linked. -/
structure Opts where
  export? : Option String := none
  fn? : Option String := none
  name : String := "crate"
  link : List String := []
  /-- Print the stages of `compileA` one by one (`LinkedStages.stagesReport`). -/
  stages : Bool := false

/-- The options of a command line. -/
def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--fn" :: f :: rest, o => parseOpts rest { o with fn? := some f }
  | "--name" :: n :: rest, o => parseOpts rest { o with name := n }
  | "--link" :: g :: rest, o => parseOpts rest { o with link := o.link ++ [g] }
  | "--stages" :: rest, o => parseOpts rest { o with stages := true }
  | a :: rest, o =>
      if a.startsWith "-" then .error s!"unknown option {a}"
      else parseOpts rest { o with export? := some a }

/-- The usage line of the executable `exe` at the kernel names `kernels` of its table. -/
def usage (exe : String) (kernels : List String) : String :=
  s!"usage: {exe} <hax_frontend_export.json> [--fn NAME] [--name CRATE] [--link FN]... " ++
  "[--stages]\n" ++
  "Runs compileA on the function NAME (default: the last extracted function), with each\n" ++
  "function FN replaced by the kernel of its name, and prints its x86-64 AT&T assembly\n" ++
  "without the code of the kernels; exit 2 when compileA or the linking refuses it.\n" ++
  "--stages: print each stage of compileA with its value and time first; exit 2 at a\n" ++
  "refused stage.\n" ++
  s!"Kernels: {if kernels.isEmpty then "none" else " ".intercalate kernels}"

/-- The report of a refusal of `compileA` on the function `fname` of the crate `c`: the first
    refusing stage and its construct (`censusRow`), the stage under the widened layout when
    the layout is refused, and the reason `regionWhy` when there is one. -/
def refusalReport (c : Crate) (fname : String) (te : _root_.Hax.TExpr) : List String :=
  let r := censusRow c fname te
  [s!"haxc: {fname}: refused at stage {r.stage}: {r.construct}"] ++
    (if r.stage == "ABI" then
      [s!"haxc: {fname}: under the widened layout: {r.wideStage}: {r.wideConstruct}"]
    else []) ++
    (match r.run with
      | some run => if run.regionWhy.isEmpty then [] else [s!"haxc: {fname}: {run.regionWhy}"]
      | none => [])

/-- The report of a refusal of `compileA` on the module `m` with the kernels `ls` linked under
    the layout `σ`: the first refusing stage and its construct (`pipeRun`), and the reason
    `regionWhy` when there is one. -/
def linkedRefusalReport (fname : String) (σ : AbiLayout) (m : HaxModule) (ls : List LinkedFn) :
    List String :=
  let r := pipeRun (linkReached ls m) fname σ
  [s!"haxc: {fname}: with the linked kernels, refused at stage {r.stage}: {r.construct}"] ++
    (if r.regionWhy.isEmpty then [] else [s!"haxc: {fname}: {r.regionWhy}"])

/-- **The command line at the table `T`**, for the executable `exe`: compile one function of a
    hax frontend export with `compileLinked`, the assembly on standard output and exit `0`,
    or the refusal of a declared name or the refusing stage on standard error and exit `2`;
    exit `1` on a usage error or an export without extraction. -/
def run (exe : String) (T : Table) (args : List String) : IO UInt32 := do
  match parseOpts args {} with
  | .error e =>
      IO.eprintln s!"haxc: {e}\n{usage exe T.names}"
      return 1
  | .ok o =>
      let some path := o.export? | do
        IO.eprintln (usage exe T.names)
        return 1
      let input ← IO.FS.readFile path
      match _root_.Hax.certifiedTExprs input with
      | .error e =>
          IO.eprintln s!"haxc: {e}"
          return 1
      | .ok fs =>
          let names := fs.map (·.1)
          let listed := " ".intercalate names
          let some fname := o.fn? <|> names.getLast? | do
            IO.eprintln "haxc: the export has no extracted function"
            return 1
          if o.fn?.isNone then
            IO.eprintln s!"haxc: no --fn given; compiling '{fname}'. Functions: {listed}"
          let some te := fs.lookup fname | do
            IO.eprintln s!"haxc: no function '{fname}'. Functions: {listed}"
            return 1
          let c := exportCrate o.name fs (exportStructs input)
          if o.stages then
            match linkInputs T c te o.link with
            | .ok (some (σ, m, ls)) =>
                unless ← LinkedStages.stagesReport (linkReached ls m) σ fname do return 2
            | _ => IO.eprintln s!"haxc: {fname}: --stages: no layout or module to evaluate"
          match compileLinked T c te fname o.link with
          | .error e =>
              IO.eprintln s!"haxc: {fname}: {e}"
              return 2
          | .ok (some (P, bytes)) =>
              IO.println
                (CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter.renderLprogAtt P)
              IO.eprintln s!"haxc: {fname}: {bytes.length} bytes of x86-64 machine code"
              match linkInputs T c te o.link with
              | .ok (some (_, m, ls)) =>
                  let reached := ((linkReached ls m).linked.map (·.name)).reverse
                  unless reached.isEmpty do
                    IO.eprintln (s!"haxc: {fname}: calls the linked kernels " ++
                      s!"{" ".intercalate reached} (code not printed)")
              | _ => pure ()
              return 0
          | .ok none =>
              let report := match linkInputs T c te o.link with
                | .ok (some (σ, m, ls)) =>
                    if o.link.isEmpty then refusalReport c fname te
                    else linkedRefusalReport fname σ m ls
                | _ => refusalReport c fname te
              for l in report do IO.eprintln l
              return 2

end CatCrypt.Crypto.SecureCompilation.Haxc.HaxcCli
