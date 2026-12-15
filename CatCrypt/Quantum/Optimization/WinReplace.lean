/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Synthesis.ApproxEmit
public import CatCrypt.Quantum.QrunchRound

/-!
# Checked replacement of gate windows by candidates

A window is a list of consecutive gates. `winReplace check cand blk` asks an untrusted table
`cand` for a candidate and a phase for the window `blk`, and keeps the candidate when the ball
checker `check` returns a bound for the window, the candidate and the phase, and the candidate
has at most the CNOT count of the window; otherwise the window is kept with phase `0` and bound
`0`. The candidate table carries no hypothesis: it may be read from the output of an external
tool, or be a fixed table of templates. Soundness needs only that the checker is sound
(`norm_winReplace_sub_le`).

`winEmit` applies the replacement to every window of a list of windows; the phases and the
bounds of the windows add up (`norm_winEmit_sub_le`). `winBlocks fits l` cuts `l` into
maximal windows of consecutive gates accepted by `fits` (`wiresLe k`: at most `k` wires).
`winStage` runs the pass on the output of a stage of the Qrunch round, records the phases and
bounds of the windows as payloads, and keeps `QrunchRound.StageBound`
(`stageBound_winStage`).

## Main definitions

* `winReplace` — a window replaced by a candidate that a ball checker accepts.
* `winEmit` — the replacement over a list of windows.
* `winBlocks`, `wiresLe` — maximal windows of consecutive gates on at most `k` wires.
* `winStage` — the pass after a stage of the round.

## Main statements

* `norm_winReplace_sub_le`, `norm_winReplace_checkPair_sub_le` — checked replacement.
* `cnotCount_winReplace_le`, `cnotCount_winEmit_le` — the CNOT count does not rise.
* `norm_winEmit_sub_le` — summed bounds over the windows.
* `flatten_winBlocks` — the windows concatenate to the input.
* `stageBound_winStage` — the stage after the pass satisfies its bound.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open Complex
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount cnotCount_flatMap_le)
open CatCrypt.Quantum.Synthesis.IntervalArith (checkPair norm_sub_le_checkPair
  norm_listMatrix_flatMap_sub_le)

namespace CatCrypt.Quantum.Optimization.WinReplace

variable {n : ℕ}

/-- A ball checker is sound when every bound it returns bounds the distance of the candidate
from the window up to the phase, in the `ℓ²` operator norm. -/
def CheckSound (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ) : Prop :=
  ∀ gs rs φ ε, check gs rs φ = some ε →
    ‖listMatrix rs - exp (I * (PiLin.toReal φ : ℂ)) • listMatrix gs‖ ≤ (ε : ℝ)

/-- The two-qubit ball checker `checkPair i j` is sound. -/
theorem checkSound_checkPair (i j : Fin n) : CheckSound (checkPair i j) :=
  fun _ _ _ _ h => norm_sub_le_checkPair h

/-! ## Replacement of one window -/

/-- The window, or its candidate with the phase and the checked bound. -/
def winReplace (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (blk : List (Gate n)) :
    List (Gate n) × PiLin × ℚ :=
  match cand blk with
  | some (rs, φ) =>
    match check blk rs φ with
    | some ε => if cnotCount rs ≤ cnotCount blk then (rs, φ, ε) else (blk, 0, 0)
    | none => (blk, 0, 0)
  | none => (blk, 0, 0)

/-- The kept window is within `0` of itself at the phase `0`. -/
theorem norm_listMatrix_sub_self_zero (blk : List (Gate n)) :
    ‖listMatrix blk - exp (I * (PiLin.toReal 0 : ℂ)) • listMatrix blk‖ ≤ ((0 : ℚ) : ℝ) := by
  simp

/-- **Checked replacement is within its bound, for every table**, at a sound checker. -/
theorem norm_winReplace_sub_le {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : ∀ gs rs φ ε, check gs rs φ = some ε →
      ‖listMatrix rs - exp (I * (PiLin.toReal φ : ℂ)) • listMatrix gs‖ ≤ (ε : ℝ))
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (blk : List (Gate n)) :
    ‖listMatrix (winReplace check cand blk).1 -
        exp (I * (PiLin.toReal (winReplace check cand blk).2.1 : ℂ)) •
          listMatrix blk‖ ≤ ((winReplace check cand blk).2.2 : ℝ) := by
  unfold winReplace
  split
  · split
    · split
      · grind
      · simp
    · simp
  · simp

/-- Checked replacement at the two-qubit ball checker `GateBall.checkPair`. -/
theorem norm_winReplace_checkPair_sub_le (i j : Fin n)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (blk : List (Gate n)) :
    ‖listMatrix (winReplace (checkPair i j) cand blk).1 -
        exp (I * (PiLin.toReal (winReplace (checkPair i j) cand blk).2.1 : ℂ)) •
          listMatrix blk‖ ≤ ((winReplace (checkPair i j) cand blk).2.2 : ℝ) :=
  norm_winReplace_sub_le (fun _ _ _ _ h => norm_sub_le_checkPair h) cand blk

/-- Checked replacement does not raise the CNOT count. -/
theorem cnotCount_winReplace_le (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (blk : List (Gate n)) :
    cnotCount (winReplace check cand blk).1 ≤ cnotCount blk := by
  unfold winReplace
  grind

/-! ## Replacement over a list of windows -/

/-- The replacement over the windows `bs`: the gates of the replaced windows, concatenated, and
the phase and bound of each window. -/
def winEmit (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (bs : List (List (Gate n))) :
    List (Gate n) × List (PiLin × ℚ) :=
  (bs.flatMap fun b => (winReplace check cand b).1, bs.map fun b => (winReplace check cand b).2)

/-- **Summed bounds over the windows.** At a sound checker, the gates of `winEmit` are within
the sum of the window bounds of the concatenated windows, up to the sum of the window
phases. -/
theorem norm_winEmit_sub_le {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check) (cand : List (Gate n) → Option (List (Gate n) × PiLin))
    (bs : List (List (Gate n))) :
    ‖listMatrix (winEmit check cand bs).1 -
        exp (I * ((((winEmit check cand bs).2.map fun p => PiLin.toReal p.1).sum : ℝ) : ℂ)) •
          listMatrix bs.flatten‖ ≤ ((winEmit check cand bs).2.map fun p => (p.2 : ℝ)).sum := by
  have h := norm_listMatrix_flatMap_sub_le bs (fun b => (winReplace check cand b).1) id
    (fun b => PiLin.toReal (winReplace check cand b).2.1)
    (fun b => ((winReplace check cand b).2.2 : ℝ))
    (fun b _ => norm_winReplace_sub_le hck cand b)
  simpa [winEmit, List.map_map, Function.comp_def, List.flatMap_id] using h

/-- The CNOT count of `winEmit` is at most that of the concatenated windows. -/
theorem cnotCount_winEmit_le (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (bs : List (List (Gate n))) :
    cnotCount (winEmit check cand bs).1 ≤ cnotCount bs.flatten := by
  have h := cnotCount_flatMap_le bs (fun b => (winReplace check cand b).1) id
    (fun b _ => cnotCount_winReplace_le check cand b)
  simpa [winEmit, List.flatMap_id] using h

/-! ## Maximal windows -/

/-- Whether the gates of a window act on at most `k` distinct wires. -/
def wiresLe (k : ℕ) (gs : List (Gate n)) : Bool :=
  decide ((gs.flatMap targetQubits).dedup.length ≤ k)

/-- The windows of `l` after the open window `cur`: a gate joins the open window when `fits`
accepts the extended window, and opens a new window otherwise. -/
def winGo (fits : List (Gate n) → Bool) (cur : List (Gate n)) :
    List (Gate n) → List (List (Gate n))
  | [] => [cur]
  | g :: l => if fits (cur ++ [g]) then winGo fits (cur ++ [g]) l else cur :: winGo fits [g] l

/-- The maximal windows of consecutive gates of `l` accepted by `fits`. -/
def winBlocks (fits : List (Gate n) → Bool) (l : List (Gate n)) : List (List (Gate n)) :=
  winGo fits [] l

theorem flatten_winGo (fits : List (Gate n) → Bool) (cur l : List (Gate n)) :
    (winGo fits cur l).flatten = cur ++ l := by
  induction l generalizing cur with
  | nil => simp [winGo]
  | cons g l ih =>
    unfold winGo
    split
    · rw [ih]; simp
    · simp [ih]

/-- The windows concatenate to the input. -/
theorem flatten_winBlocks (fits : List (Gate n) → Bool) (l : List (Gate n)) :
    (winBlocks fits l).flatten = l := by
  simp [winBlocks, flatten_winGo]

/-! ## The pass after a stage -/

/-- The pass over the windows of at most `k` wires of the output of a stage: the output is
replaced, and the phase and bound of every window are appended to the payloads, with the
floating-point phase `0`. -/
def winStage (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k : ℕ)
    (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  let r := stage c
  let w := winEmit check cand (winBlocks (wiresLe k) r.out)
  { r with out := w.1, zyzPay := r.zyzPay ++ w.2.map fun p => ((0 : Float), p.1, p.2) }

/-- The CNOT count of the output of `winStage` is at most that of the stage. -/
theorem cnotCount_winStage_out_le (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k : ℕ)
    (stage : Circuit n → Resynth n) (c : Circuit n) :
    cnotCount (winStage check cand k stage c).out ≤ cnotCount (stage c).out := by
  have h := cnotCount_winEmit_le check cand (winBlocks (wiresLe k) (stage c).out)
  rwa [flatten_winBlocks] at h

/-- **The stage after the window pass satisfies its bound** at a sound checker, for every
candidate table: the phase and the bound of the stage value add the window phases and bounds
to those of the stage. -/
theorem stageBound_winStage {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check) (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k : ℕ)
    {stage : Circuit n → Resynth n} (hS : QrunchRound.StageBound stage) :
    QrunchRound.StageBound (winStage check cand k stage) := by
  intro c
  have h1 := hS c
  have h2 := norm_winEmit_sub_le hck cand (winBlocks (wiresLe k) (stage c).out)
  rw [flatten_winBlocks] at h2
  have h := ResynthLevel.norm_sub_smul_trans_le (Complex.norm_exp_I_mul_ofReal _) h1 h2
  have hph : (winStage check cand k stage c).phase = (stage c).phase +
      ((winEmit check cand (winBlocks (wiresLe k) (stage c).out)).2.map
        fun p => PiLin.toReal p.1).sum := by
    simp [winStage, Resynth.phase, Resynth.payloads, List.map_map, Function.comp_def]
    ring
  have hep : (((winStage check cand k stage c).eps : ℚ) : ℝ) = ((stage c).eps : ℝ) +
      ((winEmit check cand (winBlocks (wiresLe k) (stage c).out)).2.map
        fun p => (p.2 : ℝ)).sum := by
    simp [winStage, Resynth.eps, Resynth.payloads, List.map_map, Function.comp_def]
    ring
  have he : exp (I * ((((winEmit check cand (winBlocks (wiresLe k) (stage c).out)).2.map
        fun p => PiLin.toReal p.1).sum : ℝ) : ℂ)) * exp (I * ((stage c).phase : ℂ)) =
      exp (I * ((winStage check cand k stage c).phase : ℂ)) := by
    rw [hph, ← Complex.exp_add]; push_cast; ring_nf
  rw [he] at h
  rw [hep]
  simpa [winStage] using h

end CatCrypt.Quantum.Optimization.WinReplace
