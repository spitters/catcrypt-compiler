/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Synthesis.PhasePoly3
public import CatCrypt.Quantum.QrunchConnect

/-!
# The window pass over runs

`winStageBy runs check cand k stage` is `WinReplace.winStage` with every window of at most
`k` wires cut into pieces of the lengths `runs` gives (`splitRuns`), each piece replaced and
checked on its own. A run of the three-wire generator `PhasePoly3.ppCand3With` is a Clifford
frame per wire around a CNOT network with diagonal rotations; checked on its own, its ball
bound stays small, while the bound of a whole window grows with its number of Hadamard gates.
`runLens3` gives the run lengths of the generator on a window of three wires.

`epsGuard e check` keeps the bounds of `check` that are at most `e`, and `guardCand tSafe
cand` keeps the candidates whose two-qubit gates lie on pairs of the window and, under
`tSafe`, whose T-cost is at most that of the window. `runStage3` is the pass at the local
checker on three wires, the guards and the generator over the coupled pairs.

## Main definitions

* `epsGuard` — a checker whose bounds are at most a given rational.
* `guardCand` — a candidate table under the pair guard and the T-cost guard.
* `splitRuns` — a list cut into pieces of given lengths.
* `runLens3` — the run lengths of the three-wire generator on a window.
* `winStageBy` — the window pass over the pieces of the windows.
* `runStage3` — the pass with the three-wire generator.

## Main statements

* `flatten_splitRuns`, `flatten_winRuns` — the pieces concatenate to the input.
* `stageBound_winStageBy` — the stage after the pass satisfies its bound.
* `stagePairs_winStageBy` — the pass keeps connectivity for a table that keeps pairs.
* `stageBound_runStage3`, `stagePairs_runStage3` — the two for the three-wire pass.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open Complex
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.Optimization.WinReplace
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount)
open CatCrypt.Quantum.Synthesis.IntervalArith (pullList checkLocal checkSound_checkLocal)
open CatCrypt.Quantum.QrunchConnect (StagePairs gPairs gPairs_append append_subset_append)

namespace CatCrypt.Quantum.Optimization.WinRunStage

variable {n : ℕ}

/-! ## Guards -/

/-- The checker `check` with its bounds above `e` refused. -/
def epsGuard (e : ℚ) (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ) :
    List (Gate n) → List (Gate n) → PiLin → Option ℚ :=
  fun gs rs φ => (check gs rs φ).filter fun ε => decide (ε ≤ e)

/-- The guarded checker is sound when the checker is. -/
theorem checkSound_epsGuard {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check) (e : ℚ) : CheckSound (epsGuard e check) := by
  intro gs rs φ ε h
  simp only [epsGuard, Option.filter_eq_some_iff] at h
  exact hck gs rs φ ε h.1

/-- The candidate table `cand` under two guards: a candidate is kept when its two-qubit gates
lie on pairs of the window and, under `tSafe`, its T-cost is at most that of the window. -/
def guardCand (tSafe : Bool) (cand : List (Gate n) → Option (List (Gate n) × PiLin)) :
    List (Gate n) → Option (List (Gate n) × PiLin) := fun blk =>
  (cand blk).filter fun p =>
    decide (gPairs p.1 ⊆ gPairs blk) && (!tSafe || decide (tCostG p.1 ≤ tCostG blk))

/-- A candidate of the guarded table is one of `cand`, on pairs of the window, and under
`tSafe` of at most the T-cost of the window. -/
theorem guardCand_eq_some {tSafe : Bool} {cand : List (Gate n) → Option (List (Gate n) × PiLin)}
    {blk : List (Gate n)} {p : List (Gate n) × PiLin} (h : guardCand tSafe cand blk = some p) :
    cand blk = some p ∧ gPairs p.1 ⊆ gPairs blk ∧
      (tSafe = true → tCostG p.1 ≤ tCostG blk) := by
  unfold guardCand at h
  cases tSafe <;> simp_all [Option.filter_eq_some_iff]

/-! ## Pieces of a window -/

/-- The list `l` cut into pieces of the lengths `ks`, the rest of `l` the last piece. -/
def splitRuns {α : Type*} : List ℕ → List α → List (List α)
  | [], l => [l]
  | k :: ks, l => l.take k :: splitRuns ks (l.drop k)

/-- The pieces concatenate to the list. -/
theorem flatten_splitRuns {α : Type*} (ks : List ℕ) (l : List α) :
    (splitRuns ks l).flatten = l := by
  induction ks generalizing l with
  | nil => simp [splitRuns]
  | cons k ks ih => simp [splitRuns, ih]

/-- The length of the longest run of the three-wire generator at the start of `gs`, over the
`27` frame choices, at least `1` (`PhasePoly3.bestRun` takes the same length). -/
def runLen3 (gs : List (Gate 3)) : ℕ :=
  max ((List.range 27).foldl (fun m combo =>
    max m (Synthesis.PhasePoly3.scan combo Synthesis.PhasePoly3.RunSt.init 0 gs).2) 0) 1

/-- The lengths of the runs of `gs` one after another, as `PhasePoly3.runsGo` cuts them. -/
def runLens3Go : ℕ → List (Gate 3) → List ℕ
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, g :: gs =>
    runLen3 (g :: gs) :: runLens3Go fuel ((g :: gs).drop (runLen3 (g :: gs)))

/-- The run lengths of a window on three wires, pulled onto its wires as
`PhasePoly3.ppCore` does; no length, so one piece, for other windows. -/
def runLens3 (blk : List (Gate n)) : List ℕ :=
  let ws := (blk.flatMap targetQubits).dedup
  if ws.length != 3 then [] else
  match ws.head? with
  | none => []
  | some w0 =>
    match pullList (fun i : Fin 3 => ws.getD i.val w0) blk with
    | none => []
    | some b3 => runLens3Go (b3.length + 1) b3

/-- The pieces of the maximal windows of at most `k` wires of `l`, each window cut at the
lengths `runs` gives for it. -/
def winRuns (runs : List (Gate n) → List ℕ) (k : ℕ) (l : List (Gate n)) :
    List (List (Gate n)) :=
  (winBlocks (wiresLe k) l).flatMap fun b => splitRuns (runs b) b

/-- The pieces concatenate to the input. -/
theorem flatten_winRuns (runs : List (Gate n) → List ℕ) (k : ℕ) (l : List (Gate n)) :
    (winRuns runs k l).flatten = l := by
  suffices h : ∀ bs : List (List (Gate n)),
      (bs.flatMap fun b => splitRuns (runs b) b).flatten = bs.flatten by
    rw [winRuns, h, flatten_winBlocks]
  intro bs
  induction bs with
  | nil => simp
  | cons b bs ih => simp [List.flatten_append, flatten_splitRuns, ih]

/-! ## The pass -/

/-- The window pass over the pieces of the windows of at most `k` wires of the output of a
stage: the output is replaced, and the phase and bound of every piece are appended to the
payloads, with the floating-point phase `0`. -/
def winStageBy (runs : List (Gate n) → List ℕ)
    (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k : ℕ)
    (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  let r := stage c
  let w := winEmit check cand (winRuns runs k r.out)
  { r with out := w.1, zyzPay := r.zyzPay ++ w.2.map fun p => ((0 : Float), p.1, p.2) }

/-- The CNOT count of the output of `winStageBy` is at most that of the stage. -/
theorem cnotCount_winStageBy_out_le (runs : List (Gate n) → List ℕ)
    (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k : ℕ)
    (stage : Circuit n → Resynth n) (c : Circuit n) :
    cnotCount (winStageBy runs check cand k stage c).out ≤ cnotCount (stage c).out := by
  have h := cnotCount_winEmit_le check cand (winRuns runs k (stage c).out)
  rwa [flatten_winRuns] at h

/-- **The stage after the pass over pieces satisfies its bound** at a sound checker, for every
cut and every candidate table. -/
theorem stageBound_winStageBy (runs : List (Gate n) → List ℕ)
    {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check) (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k : ℕ)
    {stage : Circuit n → Resynth n} (hS : QrunchRound.StageBound stage) :
    QrunchRound.StageBound (winStageBy runs check cand k stage) := by
  intro c
  have h1 := hS c
  have h2 := norm_winEmit_sub_le hck cand (winRuns runs k (stage c).out)
  rw [flatten_winRuns] at h2
  have h := ResynthLevel.norm_sub_smul_trans_le (Complex.norm_exp_I_mul_ofReal _) h1 h2
  have hph : (winStageBy runs check cand k stage c).phase = (stage c).phase +
      ((winEmit check cand (winRuns runs k (stage c).out)).2.map
        fun p => PiLin.toReal p.1).sum := by
    simp [winStageBy, Resynth.phase, Resynth.payloads, List.map_map, Function.comp_def]
    ring
  have hep : (((winStageBy runs check cand k stage c).eps : ℚ) : ℝ) = ((stage c).eps : ℝ) +
      ((winEmit check cand (winRuns runs k (stage c).out)).2.map
        fun p => (p.2 : ℝ)).sum := by
    simp [winStageBy, Resynth.eps, Resynth.payloads, List.map_map, Function.comp_def]
    ring
  have he : exp (I * ((((winEmit check cand (winRuns runs k (stage c).out)).2.map
        fun p => PiLin.toReal p.1).sum : ℝ) : ℂ)) * exp (I * ((stage c).phase : ℂ)) =
      exp (I * ((winStageBy runs check cand k stage c).phase : ℂ)) := by
    rw [hph, ← Complex.exp_add]; push_cast; ring_nf
  rw [he] at h
  rw [hep]
  simpa [winStageBy] using h

/-! ## Connectivity -/

/-- Checked replacement keeps the pairs of the window for a table that keeps them. -/
theorem gPairs_winReplace_subset (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    {cand : List (Gate n) → Option (List (Gate n) × PiLin)}
    (hc : ∀ blk p, cand blk = some p → gPairs p.1 ⊆ gPairs blk) (blk : List (Gate n)) :
    gPairs (winReplace check cand blk).1 ⊆ gPairs blk := by
  unfold winReplace
  grind

/-- The replacement over windows keeps the pairs of the concatenated windows. -/
theorem gPairs_winEmit_subset (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    {cand : List (Gate n) → Option (List (Gate n) × PiLin)}
    (hc : ∀ blk p, cand blk = some p → gPairs p.1 ⊆ gPairs blk) (bs : List (List (Gate n))) :
    gPairs (winEmit check cand bs).1 ⊆ gPairs bs.flatten := by
  induction bs with
  | nil => simp [winEmit]
  | cons b bs ih =>
    simp only [winEmit, List.flatMap_cons, List.flatten_cons, gPairs_append] at ih ⊢
    exact append_subset_append (gPairs_winReplace_subset check hc b) ih

/-- **The pass over pieces keeps connectivity** for a stage that keeps it and a candidate
table that keeps the pairs of the window. -/
theorem stagePairs_winStageBy (runs : List (Gate n) → List ℕ)
    (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    {cand : List (Gate n) → Option (List (Gate n) × PiLin)}
    (hc : ∀ blk p, cand blk = some p → gPairs p.1 ⊆ gPairs blk) (k : ℕ)
    {stage : Circuit n → Resynth n} (hS : StagePairs stage) :
    StagePairs (winStageBy runs check cand k stage) := by
  intro c
  have h := gPairs_winEmit_subset check hc (winRuns runs k (stage c).out)
  rw [flatten_winRuns] at h
  exact List.Subset.trans h (hS c)

/-- The guarded table keeps the pairs of the window. -/
theorem gPairs_guardCand_subset (tSafe : Bool)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) :
    ∀ blk p, guardCand tSafe cand blk = some p → gPairs p.1 ⊆ gPairs blk :=
  fun _ _ h => (guardCand_eq_some h).2.1

/-! ## The three-wire pass -/

/-- The bound above which `runStage3` refuses a piece: `10⁻⁸`. -/
def runEpsMax : ℚ := 1 / 10 ^ 8

/-- **The three-wire pass**: the pieces of the windows of at most three wires at the run
lengths `runLens3`, the local checker on three wires under `epsGuard runEpsMax`, and the
generator over the coupled pairs `PhasePoly3.ppCand3With true` under `guardCand tSafe`. -/
def runStage3 (tSafe : Bool) (stage : Circuit n → Resynth n) : Circuit n → Resynth n :=
  winStageBy runLens3 (epsGuard runEpsMax (checkLocal 3))
    (guardCand tSafe (Synthesis.PhasePoly3.ppCand3With true)) 3 stage

/-- The three-wire pass keeps the stage bound. -/
theorem stageBound_runStage3 (tSafe : Bool) {stage : Circuit n → Resynth n}
    (hS : QrunchRound.StageBound stage) : QrunchRound.StageBound (runStage3 tSafe stage) :=
  stageBound_winStageBy runLens3 (checkSound_epsGuard (checkSound_checkLocal 3) runEpsMax) _ 3 hS

/-- The three-wire pass keeps connectivity. -/
theorem stagePairs_runStage3 (tSafe : Bool) {stage : Circuit n → Resynth n}
    (hS : StagePairs stage) : StagePairs (runStage3 tSafe stage) :=
  stagePairs_winStageBy runLens3 _ (gPairs_guardCand_subset tSafe _) 3 hS

end CatCrypt.Quantum.Optimization.WinRunStage
