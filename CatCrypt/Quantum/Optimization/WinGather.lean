/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.WinReplace
public import CatCrypt.Quantum.Optimization.CommuteCancel
public import CatCrypt.Quantum.QrunchConnect

/-!
# Collection of windows across gates on disjoint wires

`WinReplace.winBlocks` cuts a gate list into maximal windows of consecutive gates on at most
`k` wires, so a gate on another wire between two gates of a window closes it. `gatherWins`
collects the windows across such gates: a window opens at the first gate of the list and grows
by the first gate among the next `gatherWindow` that keeps it on at most `k` wires, moved
forward across the gates before it, each of which it commutes with by
`CommuteCancel.itemComm` (disjoint wires, or atoms of one kind on a shared wire). The window
closes when no such gate can be moved forward. This is the statement-level pull
`QrunchGather.pullQ` at the gate level, with the window's wire set in place of a qubit pair.

The concatenated windows `winGather k l` are a permutation of `l` with the same matrix
(`listMatrix_winGather`). `gatherStage k stage` is the stage `stage` with the output replaced by its
collected list and keeps `QrunchRound.StageBound` and `QrunchConnect.StagePairs`;
`WinGatherRun.runStage3G` is the three-wire pass behind it.

## Main definitions

* `gComm` — the commutation test of two gates.
* `pullG` — the first gate of a predicate moved to the front across commuting gates.
* `growG`, `gatherWins` — one window and the windows of a list.
* `winGather` — the collected list, the concatenation of the windows.
* `gatherStage` — a stage with collected output.
* `minRes`, `minStage` — the better of two stage values and of two stages.
* `minStageOn` — the better of two stage transformers on one value of a stage.

## Main statements

* `commute_of_gComm` — the commutation test is sound.
* `listMatrix_winGather`, `perm_winGather` — the collected list has the matrix of the input
  and is a permutation of it.
* `stageBound_gatherStage`, `stagePairs_gatherStage` — the stage with collected output.
* `stageBound_minStage`, `stagePairs_minStage` — the better of two stages.
* `minStageOn_eq`, `stageBound_minStageOn`, `stagePairs_minStageOn` — the shared form at
  local transformers (`LocalStage`).
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix listMatrix_cons listMatrix_append)
open CatCrypt.Quantum.Optimization.ResynthLevel
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.KAKPass (cnotCount)
open CatCrypt.Quantum.QrunchConnect (StagePairs gPairs)

namespace CatCrypt.Quantum.Optimization.WinGather

variable {n : ℕ}

/-! ## The commutation test -/

/-- Two gates commute by `CommuteCancel.itemComm`: every pair of their atoms is on different
wires or of one kind other than arbitrary. -/
def gComm (x y : Gate n) : Bool := CommuteCancel.itemComm (.gate x) (.gate y)

/-- **The commutation test is sound.** -/
theorem commute_of_gComm {x y : Gate n} (h : gComm x y = true) :
    Commute (gateEmbedding x) (gateEmbedding y) := by
  have hc := CommuteCancel.itemComm_sound h
  rwa [show (CommuteCancel.Item.gate x).gates = [x] from rfl,
    show (CommuteCancel.Item.gate y).gates = [y] from rfl,
    CommuteCancel.listM_single, CommuteCancel.listM_single] at hc

/-! ## The collection -/

/-- The first gate of `l` among the first `k` that satisfies `p`, with the other gates in
order, when it commutes with every gate before it. -/
def pullG (p : Gate n → Bool) : ℕ → List (Gate n) → Option (Gate n × List (Gate n))
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, y :: ys =>
    if p y then some (y, ys) else
    match pullG p k ys with
    | some (z, zs) => if gComm y z then some (z, y :: zs) else none
    | none => none

/-- The wires `ws` of a window with the wires of `g` added. -/
def addWires (ws : List (Fin n)) (g : Gate n) : List (Fin n) := (ws ++ targetQubits g).dedup

/-- Whether `g` keeps a window on the wires `ws` on at most `k` wires. -/
def fitsW (k : ℕ) (ws : List (Fin n)) (g : Gate n) : Bool := decide ((addWires ws g).length ≤ k)

/-- The gates added to a window on the wires `ws` with at most `k` wires: at most `f` gates
pulled forward in turn, each from the first `w`, and the gates that remain. -/
def growG (k w : ℕ) : ℕ → List (Fin n) → List (Gate n) → List (Gate n) × List (Gate n)
  | 0, _, l => ([], l)
  | f + 1, ws, l =>
    match pullG (fitsW k ws) w l with
    | some (z, zs) => let r := growG k w f (addWires ws z) zs; (z :: r.1, r.2)
    | none => ([], l)

/-- The windows of at most `k` wires of `l`, each opened at the first gate that remains and
grown by `growG`; `f` bounds the number of windows. -/
def gatherWins (k w : ℕ) : ℕ → List (Gate n) → List (List (Gate n))
  | 0, l => [l]
  | _ + 1, [] => []
  | f + 1, x :: rest =>
    let r := growG k w rest.length (targetQubits x).dedup rest
    (x :: r.1) :: gatherWins k w f r.2

/-- The number of gates a gate is moved across at most. -/
def gatherWindow : ℕ := 128

/-- The collected windows of at most `k` wires of `l`. -/
def winsG (k : ℕ) (l : List (Gate n)) : List (List (Gate n)) := gatherWins k gatherWindow l.length l

/-- **The collected list**: the concatenation of the collected windows. -/
def winGather (k : ℕ) (l : List (Gate n)) : List (Gate n) := (winsG k l).flatten

/-! ## Soundness -/

/-- A successful pull returns a permutation of its input with the same matrix. -/
theorem pullG_sound (p : Gate n → Bool) :
    ∀ (k : ℕ) {l zs : List (Gate n)} {z : Gate n}, pullG p k l = some (z, zs) →
      listMatrix (z :: zs) = listMatrix l ∧ (z :: zs).Perm l
  | 0, _, _, _, h => by simp [pullG] at h
  | _ + 1, [], _, _, h => by simp [pullG] at h
  | k + 1, y :: ys, zs, z, h => by
    by_cases hp : p y = true
    · simp only [pullG, hp, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, List.Perm.refl _⟩
    · simp only [pullG, hp, Bool.false_eq_true, ite_false] at h
      split at h
      · next z' zs' hr =>
        split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ihM, ihP⟩ := pullG_sound p k hr
        refine ⟨?_, (List.Perm.swap _ _ _).trans (ihP.cons y)⟩
        rw [listMatrix_cons, listMatrix_cons, listMatrix_cons y ys, ← ihM, listMatrix_cons,
          mul_assoc, mul_assoc, (commute_of_gComm hc).eq]
      · simp at h

/-- The gates added by `growG` and the gates that remain, concatenated, are a permutation of
the input with the same matrix. -/
theorem growG_sound (k w : ℕ) :
    ∀ (f : ℕ) (ws : List (Fin n)) (l : List (Gate n)),
      listMatrix ((growG k w f ws l).1 ++ (growG k w f ws l).2) = listMatrix l ∧
        ((growG k w f ws l).1 ++ (growG k w f ws l).2).Perm l
  | 0, _, l => by simp [growG]
  | f + 1, ws, l => by
    rcases hp : pullG (fitsW k ws) w l with _ | ⟨z, zs⟩
    · simp [growG, hp]
    · obtain ⟨hM, hP⟩ := pullG_sound _ w hp
      obtain ⟨ihM, ihP⟩ := growG_sound k w f (addWires ws z) zs
      simp only [growG, hp, List.cons_append]
      refine ⟨?_, (ihP.cons z).trans hP⟩
      rw [listMatrix_cons, ihM, ← listMatrix_cons, hM]

/-- The concatenated windows of `gatherWins` are a permutation of the input with the same
matrix. -/
theorem gatherWins_sound (k w : ℕ) :
    ∀ (f : ℕ) (l : List (Gate n)),
      listMatrix (gatherWins k w f l).flatten = listMatrix l ∧ (gatherWins k w f l).flatten.Perm l
  | 0, l => by simp [gatherWins]
  | _ + 1, [] => by simp [gatherWins]
  | f + 1, x :: rest => by
    obtain ⟨gM, gP⟩ := growG_sound k w rest.length (targetQubits x).dedup rest
    obtain ⟨ihM, ihP⟩ := gatherWins_sound k w f
      (growG k w rest.length (targetQubits x).dedup rest).2
    simp only [gatherWins, List.flatten_cons, List.cons_append]
    refine ⟨?_, ((ihP.append_left _).trans gP).cons x⟩
    rw [listMatrix_cons, listMatrix_cons, listMatrix_append, ihM, ← listMatrix_append, gM]

/-- **The collected list has the matrix of the input.** -/
theorem listMatrix_winGather (k : ℕ) (l : List (Gate n)) :
    listMatrix (winGather k l) = listMatrix l :=
  (gatherWins_sound k gatherWindow l.length l).1

/-- **The collected list is a permutation of the input.** -/
theorem perm_winGather (k : ℕ) (l : List (Gate n)) : (winGather k l).Perm l :=
  (gatherWins_sound k gatherWindow l.length l).2

/-- The collection keeps the CNOT count. -/
theorem cnotCount_winGather (k : ℕ) (l : List (Gate n)) :
    cnotCount (winGather k l) = cnotCount l :=
  (perm_winGather k l).countP_eq _

/-- The collection adds no qubit pair. -/
theorem gPairs_winGather_subset (k : ℕ) (l : List (Gate n)) :
    gPairs (winGather k l) ⊆ gPairs l := by
  intro x hx
  simp only [gPairs, List.mem_flatMap] at hx ⊢
  obtain ⟨g, hg, hx⟩ := hx
  exact ⟨g, (perm_winGather k l).subset hg, hx⟩

/-! ## The stage -/

/-- The stage `stage` with its output replaced by the collected list of windows of at most
`k` wires; the payloads are those of the stage. -/
def gatherStage (k : ℕ) (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  { stage c with out := winGather k (stage c).out }

/-- The stage with collected output satisfies its bound when the stage does. -/
theorem stageBound_gatherStage (k : ℕ) {stage : Circuit n → Resynth n}
    (hS : QrunchRound.StageBound stage) : QrunchRound.StageBound (gatherStage k stage) := by
  intro c
  have h := hS c
  have hph : (gatherStage k stage c).phase = (stage c).phase := rfl
  have hep : (gatherStage k stage c).eps = (stage c).eps := rfl
  rw [hph, hep, show (gatherStage k stage c).out = winGather k (stage c).out from rfl,
    listMatrix_winGather]
  exact h

/-- The stage with collected output keeps connectivity when the stage does. -/
theorem stagePairs_gatherStage (k : ℕ) {stage : Circuit n → Resynth n} (hS : StagePairs stage) :
    StagePairs (gatherStage k stage) :=
  fun c => List.Subset.trans (gPairs_winGather_subset k (stage c).out) (hS c)

/-! ## The better of two stages -/

/-- Of two stage values, the one whose output has fewer CNOT gates, then fewer gates; the first
on a tie. -/
def minRes (a b : Resynth n) : Resynth n :=
  if cnotCount b.out < cnotCount a.out ∨
      (cnotCount b.out = cnotCount a.out ∧ b.out.length < a.out.length) then b else a

/-- The stage whose value on a circuit is the better (`minRes`) of the values of `s` and `t`. -/
def minStage (s t : Circuit n → Resynth n) (c : Circuit n) : Resynth n := minRes (s c) (t c)

/-- The better of two stages satisfies its bound when both stages do. -/
theorem stageBound_minStage {s t : Circuit n → Resynth n} (hs : QrunchRound.StageBound s)
    (ht : QrunchRound.StageBound t) : QrunchRound.StageBound (minStage s t) := by
  intro c
  unfold minStage minRes
  split
  · exact ht c
  · exact hs c

/-- The better of two stages keeps connectivity when both stages do. -/
theorem stagePairs_minStage {s t : Circuit n → Resynth n} (hs : StagePairs s)
    (ht : StagePairs t) : StagePairs (minStage s t) := by
  intro c
  unfold minStage minRes
  split
  · exact ht c
  · exact hs c

/-- The better (`minRes`) of the stage transformers `f` and `g` applied to one value of
`stage`: `stage c` is computed once and given to both as a constant stage. -/
def minStageOn (f g : (Circuit n → Resynth n) → Circuit n → Resynth n)
    (stage : Circuit n → Resynth n) (c : Circuit n) : Resynth n :=
  let r := stage c
  minRes (f (fun _ => r) c) (g (fun _ => r) c)

/-- A stage transformer is local when its value at `c` depends on the stage only through its
value at `c`. -/
def LocalStage (f : (Circuit n → Resynth n) → Circuit n → Resynth n) : Prop :=
  ∀ stage c, f stage c = f (fun _ => stage c) c

/-- At local stage transformers the shared form `minStageOn` is `minStage`. -/
theorem minStageOn_eq {f g : (Circuit n → Resynth n) → Circuit n → Resynth n}
    (hf : LocalStage f) (hg : LocalStage g) (stage : Circuit n → Resynth n) :
    minStageOn f g stage = minStage (f stage) (g stage) := by
  funext c
  simp only [minStageOn, minStage]
  rw [← hf, ← hg]

/-- The shared form satisfies its bound when both transformed stages do. -/
theorem stageBound_minStageOn {f g : (Circuit n → Resynth n) → Circuit n → Resynth n}
    (hf : LocalStage f) (hg : LocalStage g) {stage : Circuit n → Resynth n}
    (hs : QrunchRound.StageBound (f stage)) (ht : QrunchRound.StageBound (g stage)) :
    QrunchRound.StageBound (minStageOn f g stage) := by
  rw [minStageOn_eq hf hg]
  exact stageBound_minStage hs ht

/-- The shared form keeps connectivity when both transformed stages do. -/
theorem stagePairs_minStageOn {f g : (Circuit n → Resynth n) → Circuit n → Resynth n}
    (hf : LocalStage f) (hg : LocalStage g) {stage : Circuit n → Resynth n}
    (hs : StagePairs (f stage)) (ht : StagePairs (g stage)) :
    StagePairs (minStageOn f g stage) := by
  rw [minStageOn_eq hf hg]
  exact stagePairs_minStage hs ht

/-! ## The collection fires

A `CNOT` on `(0, 1)` is moved forward across a gate on wire `3` into the window of the first
`CNOT`, which list windows of at most two wires would close at that gate. -/

example : winGather 2 [Gate.CNOT (0 : Fin 4) 1, .CNOT 2 3, .CNOT 0 1] =
    [.CNOT 0 1, .CNOT 0 1, .CNOT 2 3] := by
  rfl

end CatCrypt.Quantum.Optimization.WinGather
