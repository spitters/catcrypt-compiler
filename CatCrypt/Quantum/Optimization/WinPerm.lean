/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.WinReplace
public import CatCrypt.Quantum.QFT.Circuit
public import CatCrypt.Quantum.SwapElide

/-!
# Window replacement up to a permutation of the wires

A candidate for a window of gates is accepted by `WinReplace.winReplace` only when its matrix
is the matrix of the window up to a global phase. `winReplaceP` accepts a candidate whose
matrix is the matrix of the window followed by a permutation of the wires: the candidate table
returns the candidate, the phase and the permutation as a list of transpositions, and the
checker is asked for a bound on the candidate against the window followed by the gates of the
transpositions (`permGates`, three `CNOT` gates each). The permutation is not emitted: it is
returned with the window (`norm_winReplaceP_sub_le`), to be carried to the end of the program.

`winEmitP` runs the replacement over a list of windows, with the permuting replacement at the
last window and `WinReplace.winReplace` at every earlier one, and returns the permutation of
the last window. The matrix of a window list is the product of the matrices of its windows with
the last window leftmost, so the permutation of the last window stands in front of the whole
product and no window after it has to be relabelled (`norm_winEmitP_sub_le`).

`StageBoundP stage sperm` is the stage bound of `QrunchRound.StageBound` with the wire
permutation `sperm c` in front of the unitary of the input, and `winStageP` is the pass after a
stage: it satisfies `StageBoundP` at the permutation `winStagePerm`
(`stageBoundP_winStageP`), and a stage satisfying `QrunchRound.StageBound` satisfies
`StageBoundP` at the identity (`stageBoundP_of_stageBound`).

## Main definitions

* `permOf`, `permGates` — a list of transpositions as a permutation and as gates.
* `winReplaceP` — a window replaced by a candidate accepted up to a wire permutation.
* `winEmitP` — the replacement over a list of windows, permuting at the last window.
* `winStageP`, `winStagePerm` — the pass after a stage and its permutation.
* `StageBoundP` — the stage bound up to a wire permutation.

## Main statements

* `listMatrix_permGates` — the gates of a list of transpositions realise its permutation.
* `norm_winReplaceP_sub_le` — the replacement is within its bound of the window followed by
  the permutation.
* `norm_winEmitP_sub_le` — summed bounds over the windows, at the permutation of the last.
* `stageBoundP_winStageP` — the stage after the pass satisfies the permuted bound.
* `norm_round_sub_le_perm` — the round theorem at a stage with a permuted bound.
* `norm_nil_sub_wireMatrix_swapGates_le` — a fit differing from its window by a transposition.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator
open Complex
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_append swapGates
  swapGates_matrix)
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.Optimization.WinReplace
open CatCrypt.Quantum.SwapElide (wireMatrix wireMatrix_one wireMatrix_mul revConj revConj_swap)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount)
open CatCrypt.Quantum.Synthesis.IntervalArith (norm_mul_sub_smul_le
  listMatrix_mem_unitaryGroup)
open CatCrypt.Quantum.OpenQASMImport (QGate lowerQ)
open CatCrypt.Quantum.Qelib (qelibListMatrix listPhase)
open CatCrypt.Quantum.QrunchBasis (NoRz)

namespace CatCrypt.Quantum.Optimization.WinPerm

variable {n : ℕ}

/-! ## A permutation of the wires as gates -/

/-- The permutation of a list of transpositions, the head applied last. -/
def permOf (ps : List (Fin n × Fin n)) : Equiv.Perm (Fin n) :=
  (ps.map fun p => Equiv.swap p.1 p.2).prod

/-- The gates of a list of transpositions: each transposition as three `CNOT` gates. -/
def permGates (ps : List (Fin n × Fin n)) : List (Gate n) :=
  ps.flatMap fun p => swapGates p.1 p.2

/-- The three `CNOT` gates of a transposition realise the wire permutation of the
transposition. -/
theorem listMatrix_swapGates (a b : Fin n) :
    listMatrix (swapGates a b) = wireMatrix (Equiv.swap a b) := by
  rw [wireMatrix, revConj_swap]
  exact swapGates_matrix a b

/-- **The gates of a list of transpositions realise its permutation.** -/
theorem listMatrix_permGates (ps : List (Fin n × Fin n)) :
    listMatrix (permGates ps) = wireMatrix (permOf ps) := by
  induction ps with
  | nil => simp [permGates, permOf, wireMatrix_one, listMatrix_nil]
  | cons p ps ih =>
    have hg : permGates (p :: ps) = swapGates p.1 p.2 ++ permGates ps := rfl
    have hp : permOf (p :: ps) = Equiv.swap p.1 p.2 * permOf ps := rfl
    rw [hg, listMatrix_append, ih, hp, wireMatrix_mul, listMatrix_swapGates]

/-! ## Replacement of one window up to a permutation -/

/-- The window, or a candidate accepted up to a wire permutation: the table returns the
candidate, the phase and the permutation as a list of transpositions, and the candidate is kept
when the checker returns a bound for the window followed by the gates of the transpositions and
the candidate has at most the CNOT count of the window. -/
def winReplaceP (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n)))
    (blk : List (Gate n)) : List (Gate n) × PiLin × ℚ × Equiv.Perm (Fin n) :=
  match cand blk with
  | some (rs, φ, ps) =>
    match check (blk ++ permGates ps) rs φ with
    | some ε => if cnotCount rs ≤ cnotCount blk then (rs, φ, ε, permOf ps) else (blk, 0, 0, 1)
    | none => (blk, 0, 0, 1)
  | none => (blk, 0, 0, 1)

/-- **Replacement up to a permutation is within its bound**, at a sound checker and for every
table: the matrix of the kept window is within the bound of the matrix of the window followed
by the wire permutation, up to the phase. -/
theorem norm_winReplaceP_sub_le {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n)))
    (blk : List (Gate n)) :
    ‖listMatrix (winReplaceP check cand blk).1 -
        exp (I * (PiLin.toReal (winReplaceP check cand blk).2.1 : ℂ)) •
          (wireMatrix (winReplaceP check cand blk).2.2.2 * listMatrix blk)‖ ≤
      ((winReplaceP check cand blk).2.2.1 : ℝ) := by
  unfold winReplaceP
  split
  · split
    · split
      · rename_i hε _
        have h := hck _ _ _ _ hε
        rwa [listMatrix_append, listMatrix_permGates] at h
      · simp [wireMatrix_one]
    · simp [wireMatrix_one]
  · simp [wireMatrix_one]

/-- Replacement up to a permutation does not raise the CNOT count. -/
theorem cnotCount_winReplaceP_le (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n)))
    (blk : List (Gate n)) :
    cnotCount (winReplaceP check cand blk).1 ≤ cnotCount blk := by
  unfold winReplaceP
  grind

/-! ## Replacement over a list of windows -/

/-- The replacement over the windows `bs`: `winReplaceP` at the last window and
`WinReplace.winReplace` at every earlier one, with the gates of the replaced windows
concatenated, the phase and bound of each window, and the permutation of the last window. -/
def winEmitP (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin))
    (candP : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n))) :
    List (List (Gate n)) → List (Gate n) × List (PiLin × ℚ) × Equiv.Perm (Fin n)
  | [] => ([], [], 1)
  | [b] =>
    let w := winReplaceP check candP b
    (w.1, [(w.2.1, w.2.2.1)], w.2.2.2)
  | b :: bs =>
    let w := winReplace check cand b
    let r := winEmitP check cand candP bs
    (w.1 ++ r.1, w.2 :: r.2.1, r.2.2)

/-- **Summed bounds over the windows.** At a sound checker, the gates of `winEmitP` are within
the sum of the window bounds of the concatenated windows followed by the permutation of the
last window, up to the sum of the window phases. -/
theorem norm_winEmitP_sub_le {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check) (cand : List (Gate n) → Option (List (Gate n) × PiLin))
    (candP : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n)))
    (bs : List (List (Gate n))) :
    ‖listMatrix (winEmitP check cand candP bs).1 -
        exp (I * ((((winEmitP check cand candP bs).2.1.map
            fun p => PiLin.toReal p.1).sum : ℝ) : ℂ)) •
          (wireMatrix (winEmitP check cand candP bs).2.2 * listMatrix bs.flatten)‖ ≤
      ((winEmitP check cand candP bs).2.1.map fun p => (p.2 : ℝ)).sum := by
  induction bs with
  | nil => simp [winEmitP, wireMatrix_one]
  | cons b bs ih =>
    match bs, ih with
    | [], _ => simpa [winEmitP] using norm_winReplaceP_sub_le hck candP b
    | b' :: bs', ih =>
      have hw := norm_winReplace_sub_le hck cand b
      simp only [List.flatten_cons] at ih
      have he : exp (I * (((PiLin.toReal (winReplace check cand b).2.1 +
            ((winEmitP check cand candP (b' :: bs')).2.1.map
              fun p => PiLin.toReal p.1).sum : ℝ)) : ℂ)) =
          exp (I * ((((winEmitP check cand candP (b' :: bs')).2.1.map
              fun p => PiLin.toReal p.1).sum : ℝ) : ℂ)) *
            exp (I * (PiLin.toReal (winReplace check cand b).2.1 : ℂ)) := by
        rw [← Complex.exp_add]; push_cast; ring_nf
      simp only [winEmitP, List.flatten_cons, List.map_cons, List.sum_cons]
      rw [listMatrix_append, listMatrix_append, he, ← mul_assoc]
      refine (norm_mul_sub_smul_le (listMatrix_mem_unitaryGroup _)
        (listMatrix_mem_unitaryGroup b) _ _ (Complex.norm_exp_I_mul_ofReal _)).trans ?_
      linarith

/-! ## The pass after a stage -/

/-- The stage bound up to a wire permutation: the matrix of the output of the stage is within
`eps` of the wire permutation `sperm c` after the unitary of the input, up to the phase. -/
def StageBoundP (stage : Circuit n → Resynth n)
    (sperm : Circuit n → Equiv.Perm (Fin n)) : Prop :=
  ∀ c, ‖listMatrix (stage c).out -
      exp (I * ((stage c).phase : ℂ)) •
        (wireMatrix (sperm c) * (Optimization.RoutingPerm.circuitUnitary c).val)‖ ≤
    ((stage c).eps : ℝ)

/-- A stage satisfying `QrunchRound.StageBound` satisfies the permuted bound at the identity
permutation. -/
theorem stageBoundP_of_stageBound {stage : Circuit n → Resynth n}
    (hS : QrunchRound.StageBound stage) : StageBoundP stage (fun _ => 1) := by
  intro c
  simpa [wireMatrix_one] using hS c

/-- Errors of two approximations add when the second carries a wire permutation. -/
theorem norm_sub_smul_wireMatrix_trans_le
    {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {π : Equiv.Perm (Fin n)} {c₁ c₂ : ℂ}
    {ε₁ ε₂ : ℝ} (hc₂ : ‖c₂‖ = 1) (h₁ : ‖B - c₁ • A‖ ≤ ε₁)
    (h₂ : ‖C - c₂ • (wireMatrix π * B)‖ ≤ ε₂) :
    ‖C - (c₂ * c₁) • (wireMatrix π * A)‖ ≤ ε₁ + ε₂ := by
  have hU : wireMatrix π ∈ unitary (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
    (Optimization.RoutingPerm.qubitPermUnitary _).prop
  have h : C - (c₂ * c₁) • (wireMatrix π * A) =
      (C - c₂ • (wireMatrix π * B)) + c₂ • (wireMatrix π * (B - c₁ • A)) := by
    simp only [Matrix.mul_sub, Matrix.mul_smul, smul_sub, smul_smul]
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hc₂, one_mul, CStarRing.norm_mem_unitary_mul _ hU]
  linarith

/-- The pass over the windows of at most `k` wires of the output of a stage, with the
permuting replacement at the last window: the output is replaced, and the phase and bound of
every window are appended to the payloads, with the floating-point phase `0`. -/
def winStageP (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin))
    (candP : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n))) (k : ℕ)
    (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  let r := stage c
  let w := winEmitP check cand candP (winBlocks (wiresLe k) r.out)
  { r with out := w.1, zyzPay := r.zyzPay ++ w.2.1.map fun p => ((0 : Float), p.1, p.2) }

/-- The wire permutation of `winStageP`: the permutation of its last window. -/
def winStagePerm (check : List (Gate n) → List (Gate n) → PiLin → Option ℚ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin))
    (candP : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n))) (k : ℕ)
    (stage : Circuit n → Resynth n) (c : Circuit n) : Equiv.Perm (Fin n) :=
  (winEmitP check cand candP (winBlocks (wiresLe k) (stage c).out)).2.2

/-- **The stage after the permuting window pass satisfies the permuted bound** at a sound
checker, for every candidate table: the phase and the bound of the stage value add the window
phases and bounds to those of the stage, and the permutation is that of the last window. -/
theorem stageBoundP_winStageP {check : List (Gate n) → List (Gate n) → PiLin → Option ℚ}
    (hck : CheckSound check) (cand : List (Gate n) → Option (List (Gate n) × PiLin))
    (candP : List (Gate n) → Option (List (Gate n) × PiLin × List (Fin n × Fin n))) (k : ℕ)
    {stage : Circuit n → Resynth n} (hS : QrunchRound.StageBound stage) :
    StageBoundP (winStageP check cand candP k stage)
      (winStagePerm check cand candP k stage) := by
  intro c
  have h1 := hS c
  have h2 := norm_winEmitP_sub_le hck cand candP (winBlocks (wiresLe k) (stage c).out)
  rw [flatten_winBlocks] at h2
  have h := norm_sub_smul_wireMatrix_trans_le (Complex.norm_exp_I_mul_ofReal _) h1 h2
  have hph : (winStageP check cand candP k stage c).phase = (stage c).phase +
      ((winEmitP check cand candP (winBlocks (wiresLe k) (stage c).out)).2.1.map
        fun p => PiLin.toReal p.1).sum := by
    simp [winStageP, Resynth.phase, Resynth.payloads, List.map_map, Function.comp_def]
    ring
  have hep : (((winStageP check cand candP k stage c).eps : ℚ) : ℝ) = ((stage c).eps : ℝ) +
      ((winEmitP check cand candP (winBlocks (wiresLe k) (stage c).out)).2.1.map
        fun p => (p.2 : ℝ)).sum := by
    simp [winStageP, Resynth.eps, Resynth.payloads, List.map_map, Function.comp_def]
    ring
  have he : exp (I * ((((winEmitP check cand candP
        (winBlocks (wiresLe k) (stage c).out)).2.1.map
          fun p => PiLin.toReal p.1).sum : ℝ) : ℂ)) * exp (I * ((stage c).phase : ℂ)) =
      exp (I * ((winStageP check cand candP k stage c).phase : ℂ)) := by
    rw [hph, ← Complex.exp_add]; push_cast; ring_nf
  rw [he] at h
  rw [hep]
  simpa [winStageP, winStagePerm] using h

/-! ## The round at a stage with a permuted bound -/

/-- **The round theorem up to a wire permutation.** At a stage satisfying `StageBoundP`, the
qelib1 matrix of the output of a round is within the round's bound of the wire permutation of
the stage after `e^{iφ}` times the qelib1 matrix of its input, `φ` the round's exact phase. -/
theorem norm_round_sub_le_perm {stage : Circuit n → Resynth n}
    {sperm : Circuit n → Equiv.Perm (Fin n)} (hS : StageBoundP stage sperm)
    {qs : List (QGate n)} {o : QrunchRound.RoundOut n}
    (h : QrunchRound.round stage qs = some o) :
    ‖qelibListMatrix o.out - exp (I * o.phase.toReal) •
        (wireMatrix (sperm (Circuit.ofList (qs.flatMap lowerQ))) * qelibListMatrix qs)‖ ≤
      (o.eps : ℝ) := by
  unfold QrunchRound.round at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  simp only [List.all_eq_true, decide_eq_true_eq] at h1
  simp only [List.all_eq_true, Bool.not_eq_true'] at h2
  have hN : ∀ g ∈ (stage (Circuit.ofList (qs.flatMap lowerQ))).out, NoRz g :=
    fun g hg => QrunchRound.noRz_of_isRealRz (by simpa using h2 g hg)
  have hb := QrunchRound.qelibListMatrix_basisPasses _ hN
  have hs := hS (Circuit.ofList (qs.flatMap lowerQ))
  change ‖listMatrix _ - _ • (wireMatrix _ * listMatrix (qs.flatMap lowerQ))‖ ≤ _ at hs
  rw [Qelib.listMatrix_flatMap_lowerQ qs h1, Matrix.mul_smul, smul_smul,
    ← Complex.exp_add] at hs
  clear h
  simp only
  rw [hb]
  set r := stage (Circuit.ofList (qs.flatMap lowerQ))
  set β := (QrunchRound.basisPasses r.out).2
  have he : exp (I * ((listPhase qs + QrunchRound.stagePhase r + β).toReal : ℂ)) =
      exp (I * (β.toReal : ℂ)) *
        exp (I * (r.phase : ℂ) + I * ((listPhase qs).toReal : ℂ)) := by
    rw [← Complex.exp_add, PiLin.toReal_add, PiLin.toReal_add, QrunchRound.toReal_stagePhase]
    push_cast
    ring_nf
  rw [he, ← smul_smul, ← smul_sub, norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact hs

/-! ## A fit that differs from its window by a transposition -/

/-- The transposition of the two wires. -/
def swapPair : List (Fin 2 × Fin 2) := [(0, 1)]

/-- The permutation of `swapPair` is the transposition of the two wires. -/
theorem permOf_swapPair : permOf swapPair = Equiv.swap (0 : Fin 2) 1 := by
  simp [permOf, swapPair]

/-- The window of the three `CNOT` gates of the transposition of the two wires, followed by the
gates of the transposition, realises the identity. -/
theorem listMatrix_swapGates_append_permGates :
    listMatrix (swapGates (0 : Fin 2) 1 ++ permGates swapPair) = 1 := by
  rw [listMatrix_append, listMatrix_permGates, listMatrix_swapGates, permOf_swapPair,
    ← wireMatrix_mul, Equiv.swap_mul_self, wireMatrix_one]

/-- **A fit accepted up to a transposition.** The empty window is within `0` of the window of
the three `CNOT` gates of the transposition of the two wires, followed by that transposition,
at the phase `0`: a table offering the empty candidate at `swapPair` for this window meets the
obligation of `norm_winReplaceP_sub_le` with the bound `0`. -/
theorem norm_nil_sub_wireMatrix_swapGates_le :
    ‖listMatrix ([] : List (Gate 2)) - exp (I * (PiLin.toReal 0 : ℂ)) •
        (wireMatrix (permOf swapPair) * listMatrix (swapGates 0 1))‖ ≤ ((0 : ℚ) : ℝ) := by
  have h := listMatrix_swapGates_append_permGates
  rw [listMatrix_append, listMatrix_permGates] at h
  simp [h, listMatrix_nil]

end CatCrypt.Quantum.Optimization.WinPerm
