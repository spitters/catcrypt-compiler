/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.WinRunStage
public import CatCrypt.Quantum.QrunchPhaseFoldX
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# An external table of replacements for the runs of three-wire windows

The three-wire pass `WinRunStage.runStage3` replaces a run of a window on three wires by the
candidate of `PhasePoly3.ppCand3With true`. This module adds a second candidate source: a table
read from a file, keyed by the canonical text of the run. The table is untrusted: an entry
replaces a run only through the guards of `runStage3`, the local ball checker `checkLocal 3`
under `epsGuard runEpsMax`, the pair guard and, under `tSafe`, the T-cost guard
(`guardCand`), and only when it has fewer CNOTs than the run. A missing, wrong or colliding
entry leaves the run as it is.

## Key of a run

A run on exactly three wires is pulled onto its wires (`pullList`), numbered `0, 1, 2` in the
order of `(blk.flatMap targetQubits).dedup`, the wire list of `WinRunStage.runLens3`. Its key
is the text of the pulled gates, one token per gate, separated by single spaces:

* `h:i`, `x:i`, `y:i`, `z:i`, `t:i`, `tdg:i`, `s:i` — the one-qubit gates on wire `i`;
* `cx:c:t` — the CNOT with control `c` and target `t`; `cz:i:j` — the controlled `Z`;
* `rz:i:A:B` — the exact rotation `RzQ` on wire `i` by the angle `A + B·π` radians,
  `A` and `B` rationals written as `n` or `n/d` with `d > 0` (`n` may carry a `-`).

The gates are in circuit order (the first token acts first). A run that touches fewer than
three wires or holds a real-angle `Rz` has no key. Equal runs on other wires or in other rounds
have the same key, and the key is exact.

## Dump format (`--dump-windows <file>`)

One line per run, keys distinct: `<cx> ; <key>`, `<cx>` the CNOT count of the run. The dump
holds the runs that the three-wire pass considers in every round of the compile, at the
current table, that have a key, at least `dumpMinCx` CNOTs, no entry in the table, and that
the current candidate sources do not shorten (`dumpLines`).

## Table format (`--win-table <file>`)

One line per entry: `<key> ; <gates> ; <A> <B>`. `<gates>` is the replacement on wires
`0, 1, 2` in the token vocabulary of the key (empty for the empty circuit), in circuit order;
`A + B·π` is the phase `φ` with `U(replacement) ≈ e^{iφ} U(run)`, the convention of
`WinReplace.CheckSound`. Blank lines are skipped; a line that does not parse refuses the table.
The key is parsed and printed again, so spacing and the form of the rationals do not matter.

## Main definitions

* `gateText`, `winKey` — the canonical text of a run and its wire map.
* `RunTable`, `parseTable` — the table and its reader.
* `tableCand` — the candidate source of a table.
* `minCand` — of two candidate sources, the candidate with fewer CNOTs.
* `tableStage3` — the three-wire pass over `ppCand3With true` and the table, each guarded.
* `dumpLines` — the dump lines of the runs of a compile.

## Main statements

* `gPairs_minCand_subset` — the combination keeps the pairs of the window.
* `stageBound_tableStage3`, `stagePairs_tableStage3` — the pass keeps the stage bound and
  connectivity, for every table.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (mapGate)
open CatCrypt.Quantum.Optimization.ResynthLevel (Resynth)
open CatCrypt.Quantum.Optimization.WinReplace
open CatCrypt.Quantum.Optimization.WinRunStage
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount)
open CatCrypt.Quantum.Synthesis.IntervalArith (pullList checkLocal checkSound_checkLocal)
open CatCrypt.Quantum.QrunchConnect (StagePairs gPairs)
open CatCrypt.Quantum.OpenQASMImport (QGate lowerQ)

namespace CatCrypt.Quantum.Optimization.WinTable

variable {n : ℕ}

/-! ## Keys -/

/-- The token of a gate on three wires; `none` for a real-angle `Rz`. -/
def gateText : Gate 3 → Option String
  | .H i => some s!"h:{i.val}"
  | .X i => some s!"x:{i.val}"
  | .Y i => some s!"y:{i.val}"
  | .Z i => some s!"z:{i.val}"
  | .T i => some s!"t:{i.val}"
  | .Tdg i => some s!"tdg:{i.val}"
  | .S i => some s!"s:{i.val}"
  | .CNOT c t => some s!"cx:{c.val}:{t.val}"
  | .CZ i j => some s!"cz:{i.val}:{j.val}"
  | .Rz _ _ => none
  | .RzQ i q => some s!"rz:{i.val}:{q.a}:{q.b}"

/-- The text of a gate list on three wires, its tokens separated by single spaces. -/
def gatesText (l : List (Gate 3)) : Option String :=
  (l.mapM gateText).map (" ".intercalate ·)

/-- The key of a run on exactly three wires and the map of its wires `0, 1, 2` to the wires
of the circuit; `none` for a run on other numbers of wires or with a real-angle `Rz`. -/
def winKey (blk : List (Gate n)) : Option (String × (Fin 3 → Fin n)) := do
  let ws := (blk.flatMap targetQubits).dedup
  if ws.length != 3 then none
  let w0 ← ws.head?
  let q : Fin 3 → Fin n := fun i => ws.getD i.val w0
  let b3 ← pullList q blk
  let key ← gatesText b3
  pure (key, q)

/-! ## The table and its candidate source -/

/-- A table of replacements on three wires with their phases, keyed by `winKey`. -/
abbrev RunTable := Std.HashMap String (List (Gate 3) × PiLin)

/-- The candidate source of a table: the entry of the run's key placed on the run's wires,
when it has fewer CNOTs than the run. -/
def tableCand (tbl : RunTable) (blk : List (Gate n)) : Option (List (Gate n) × PiLin) := do
  let (key, q) ← winKey blk
  let (rs, φ) ← tbl[key]?
  let rs' := rs.map (mapGate q)
  if cnotCount rs' < cnotCount blk then some (rs', φ) else none

/-- Of two candidate sources, the candidate with fewer CNOTs, the first on a tie. -/
def minCand (c₁ c₂ : List (Gate n) → Option (List (Gate n) × PiLin)) :
    List (Gate n) → Option (List (Gate n) × PiLin) := fun blk =>
  match c₁ blk, c₂ blk with
  | some p, some p' => if cnotCount p'.1 < cnotCount p.1 then some p' else some p
  | some p, none => some p
  | none, r => r

/-- The combination of two sources that keep the pairs of the window keeps them. -/
theorem gPairs_minCand_subset {c₁ c₂ : List (Gate n) → Option (List (Gate n) × PiLin)}
    (h₁ : ∀ blk p, c₁ blk = some p → gPairs p.1 ⊆ gPairs blk)
    (h₂ : ∀ blk p, c₂ blk = some p → gPairs p.1 ⊆ gPairs blk) :
    ∀ blk p, minCand c₁ c₂ blk = some p → gPairs p.1 ⊆ gPairs blk := by
  intro blk p h
  unfold minCand at h
  split at h <;> grind

/-- The candidate source of the three-wire pass with a table: `ppCand3With true` and the table,
each under `guardCand tSafe`, combined by `minCand` (the generator on a tie). -/
def tableCand3 (tSafe : Bool) (tbl : RunTable) :
    List (Gate n) → Option (List (Gate n) × PiLin) :=
  minCand (guardCand tSafe (Synthesis.PhasePoly3.ppCand3With true))
    (guardCand tSafe (tableCand tbl))

/-- **The three-wire pass with a table**: `runStage3` with the candidate source `tableCand3`. -/
def tableStage3 (tSafe : Bool) (tbl : RunTable) (stage : Circuit n → Resynth n) :
    Circuit n → Resynth n :=
  winStageBy runLens3 (epsGuard runEpsMax (checkLocal 3)) (tableCand3 tSafe tbl) 3 stage

/-- The three-wire pass with a table keeps the stage bound, for every table. -/
theorem stageBound_tableStage3 (tSafe : Bool) (tbl : RunTable) {stage : Circuit n → Resynth n}
    (hS : QrunchRound.StageBound stage) : QrunchRound.StageBound (tableStage3 tSafe tbl stage) :=
  stageBound_winStageBy runLens3 (checkSound_epsGuard (checkSound_checkLocal 3) runEpsMax) _ 3 hS

/-- The three-wire pass with a table keeps connectivity, for every table. -/
theorem stagePairs_tableStage3 (tSafe : Bool) (tbl : RunTable) {stage : Circuit n → Resynth n}
    (hS : StagePairs stage) : StagePairs (tableStage3 tSafe tbl stage) :=
  stagePairs_winStageBy runLens3 _
    (gPairs_minCand_subset (gPairs_guardCand_subset tSafe _) (gPairs_guardCand_subset tSafe _))
    3 hS

/-- Behind the phase fold the three-wire pass with a table keeps the stage bound. -/
theorem stageBound_foldStageX_tableStage3 (tSafe : Bool) (tbl : RunTable)
    {stage : Circuit n → Resynth n} (hS : QrunchRound.StageBound stage) :
    QrunchRound.StageBound (QrunchPhaseFoldX.foldStageX (tableStage3 tSafe tbl stage)) :=
  QrunchPhaseFoldX.stageBound_foldStageX (stageBound_tableStage3 tSafe tbl hS)

/-! ## The reader -/

/-- A rational written as `n` or `n/d`, `d > 0`. -/
def parseRat (s : String) : Option ℚ :=
  match s.splitOn "/" with
  | [a] => a.toInt?.map (fun z => (z : ℚ))
  | [a, b] => do
    let z ← a.toInt?
    let d ← b.toNat?
    if d = 0 then none else pure ((z : ℚ) / (d : ℚ))
  | _ => none

/-- A wire `0`, `1` or `2`. -/
def parseWire (s : String) : Option (Fin 3) := do
  let k ← s.toNat?
  if h : k < 3 then pure ⟨k, h⟩ else none

/-- A gate token on three wires (the vocabulary of `gateText`). -/
def parseGate (t : String) : Option (Gate 3) :=
  match t.splitOn ":" with
  | ["h", i] => (parseWire i).map .H
  | ["x", i] => (parseWire i).map .X
  | ["y", i] => (parseWire i).map .Y
  | ["z", i] => (parseWire i).map .Z
  | ["t", i] => (parseWire i).map .T
  | ["tdg", i] => (parseWire i).map .Tdg
  | ["s", i] => (parseWire i).map .S
  | ["cx", c, t] => do pure (.CNOT (← parseWire c) (← parseWire t))
  | ["cz", i, j] => do pure (.CZ (← parseWire i) (← parseWire j))
  | ["rz", i, a, b] => do pure (.RzQ (← parseWire i) ⟨← parseRat a, ← parseRat b⟩)
  | _ => none

/-- The words of a text, split at spaces and tabs. -/
def words (s : String) : List String :=
  ((s.replace "\t" " ").splitOn " ").filter (· ≠ "")

/-- A gate list written as tokens. -/
def parseGates (s : String) : Option (List (Gate 3)) := (words s).mapM parseGate

/-- A table line `<key> ; <gates> ; <A> <B>`: the key printed again by `gatesText`, the
replacement and the phase `A + B·π`. -/
def parseTableLine (l : String) : Option (String × List (Gate 3) × PiLin) :=
  match l.splitOn ";" with
  | [k, g, ph] => do
    let key ← (parseGates k).bind gatesText
    let rs ← parseGates g
    match words ph with
    | [a, b] => pure (key, rs, ⟨← parseRat a, ← parseRat b⟩)
    | _ => none
  | _ => none

/-- The table of a file text; the first line that does not parse refuses it, by its number. -/
def parseTable (src : String) : Except String RunTable := do
  let mut t : RunTable := {}
  let mut i := 0
  for l in src.splitOn "\n" do
    i := i + 1
    if (words l).isEmpty then continue
    match parseTableLine l with
    | some (k, e) => t := t.insert k e
    | none => throw s!"error line {i} of the window table does not parse"
  return t

/-! ## The dump -/

/-- The least CNOT count of a dumped run. A run that the current sources leave unshortened
may still have a shorter form when its unitary is not generic, so runs well below the `14`
CNOTs of a generic unitary on three wires are dumped too. -/
def dumpMinCx : ℕ := 4

/-- The dump entries of one round input `qs`: the runs that `tableStage3 tSafe tbl inner`
behind the phase fold considers, that have a key, at least `minCx` CNOTs, no entry in `tbl`,
and that the checked replacement at `tableCand3 tSafe tbl` does not shorten, as pairs of the
CNOT count and the key. The runs are those of the output of `inner` on the folded input
(`QrunchPhaseFoldX.out_foldStageX`). -/
def dumpRound (inner : Circuit n → Resynth n) (tSafe : Bool) (tbl : RunTable) (minCx : ℕ)
    (qs : List (QGate n)) : List (ℕ × String) :=
  let l := (QrunchPhaseFoldX.foldStageX inner (Circuit.ofList (qs.flatMap lowerQ))).out
  (winRuns runLens3 3 l).filterMap fun b =>
    match winKey b with
    | none => none
    | some (key, _) =>
      let cx := cnotCount b
      if tbl.contains key || cx < minCx then none
      else if cnotCount (winReplace (epsGuard runEpsMax (checkLocal 3)) (tableCand3 tSafe tbl) b).1
          < cx then none
      else some (cx, key)

/-- The dump lines `<cx> ; <key>` of the round inputs `inputs`, each key once, in order of
first occurrence. -/
def dumpLines (inner : Circuit n → Resynth n) (tSafe : Bool) (tbl : RunTable) (minCx : ℕ)
    (inputs : List (List (QGate n))) : List String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for qs in inputs do
    for (cx, key) in dumpRound inner tSafe tbl minCx qs do
      unless seen.contains key do
        seen := seen.insert key
        out := out.push s!"{cx} ; {key}"
  return out.toList

end CatCrypt.Quantum.Optimization.WinTable
