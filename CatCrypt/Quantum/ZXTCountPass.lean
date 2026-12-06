/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXFront
public import CatCrypt.Quantum.Optimization.TCountOpt

/-!
# The pass does not increase a circuit's T-count

`unitaryDenote_zxPass` says the pass preserves the channel. This is the cost
side of the same statement: the T-count of what comes back is at most the
T-count of what went in.

It holds for a structural reason rather than a semantic one. Every candidate
the optimizer considers is obtained by deleting gates, so no candidate carries
a `T` the original did not, and the check only ever accepts a candidate — it
never proposes one.

## Main results

* `tCount_zxOptimize_le`, `tCount_zxPass_le` — the pass does not increase the
  T-count.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.Optimization
open CatCrypt.Quantum.Optimization.TCountOpt (isT)

variable {n : ℕ}

/-- Deleting a gate does not add a `T`. -/
theorem tCount_le_of_mem_dropOne :
    ∀ {c c' : Circuit n}, c' ∈ dropOne c → TCountOpt.tCount c' ≤ TCountOpt.tCount c := by
  intro c
  induction c with
  | empty => intro c' hc; exact absurd hc (by simp [dropOne])
  | gate g k ih =>
    intro c' hc
    rw [dropOne, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact Nat.le_add_left _ _
    · obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hc
      exact Nat.add_le_add_left (ih hk') _
  | seq a b iha ihb =>
    intro c' hc
    rw [dropOne, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hc
      exact Nat.add_le_add_right (iha ha') _
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hc
      exact Nat.add_le_add_left (ihb hb') _

/-- Deleting one or two gates does not add a `T`. -/
theorem tCount_le_of_mem_candidates {c c' : Circuit n}
    (hc : c' ∈ dropOne c ++ (dropOne c).flatMap dropOne) : TCountOpt.tCount c' ≤ TCountOpt.tCount c := by
  rw [List.mem_append] at hc
  rcases hc with hc | hc
  · exact tCount_le_of_mem_dropOne hc
  · obtain ⟨d, hd, hc'⟩ := List.mem_flatMap.1 hc
    exact (tCount_le_of_mem_dropOne hc').trans (tCount_le_of_mem_dropOne hd)

theorem tCount_zxOptimizeStep_le (fuel : ℕ) (c : Circuit n) :
    TCountOpt.tCount (zxOptimizeStep fuel c) ≤ TCountOpt.tCount c := by
  rw [zxOptimizeStep]
  cases hf : (dropOne c ++ (dropOne c).flatMap dropOne).find?
      (fun c' => zxEquivSearch fuel c c') with
  | none => exact Nat.le_refl _
  | some c' => exact tCount_le_of_mem_candidates (List.mem_of_find?_eq_some hf)

/-- **The optimizer does not increase the T-count**, however many rounds it
    runs. -/
theorem tCount_zxOptimize_le (fuel rounds : ℕ) (c : Circuit n) :
    TCountOpt.tCount (zxOptimize fuel rounds c) ≤ TCountOpt.tCount c := by
  induction rounds generalizing c with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact (ih (zxOptimizeStep fuel c)).trans (tCount_zxOptimizeStep_le fuel c)

/-! ## Flattening and reassembly -/

@[simp] lemma tCount_gatesToCircuit_append (l₁ l₂ : List (Gate n)) :
    TCountOpt.tCount (gatesToCircuit (l₁ ++ l₂)) = TCountOpt.tCount (gatesToCircuit l₁) + TCountOpt.tCount (gatesToCircuit l₂) := by
  induction l₁ with
  | nil => show TCountOpt.tCount (gatesToCircuit l₂) = 0 + _; rw [Nat.zero_add]
  | cons g l ih =>
    show (if isT g then 1 else 0) + TCountOpt.tCount (gatesToCircuit (l ++ l₂))
      = ((if isT g then 1 else 0) + TCountOpt.tCount (gatesToCircuit l)) + _
    rw [ih, Nat.add_assoc]

@[simp] lemma tCount_gatesToCircuit_flatten (c : Circuit n) :
    TCountOpt.tCount (gatesToCircuit (flatten c)) = TCountOpt.tCount c := by
  induction c with
  | empty => rfl
  | gate g k ih =>
    show (if isT g then 1 else 0) + TCountOpt.tCount (gatesToCircuit (flatten k)) = _
    rw [ih]
    rfl
  | seq a b iha ihb =>
    rw [flatten, tCount_gatesToCircuit_append, iha, ihb]
    rfl

lemma tCount_zxPassList_le (fuel rounds k : ℕ) (gs : List (Gate n)) :
    TCountOpt.tCount (zxPassList fuel rounds k gs) ≤ TCountOpt.tCount (gatesToCircuit gs) := by
  induction k generalizing gs with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    cases gs with
    | nil => exact Nat.le_refl _
    | cons g gs =>
      rw [zxPassList]
      split
      · refine le_of_le_of_eq
          (Nat.add_le_add (tCount_zxOptimize_le fuel rounds _) (ih _)) ?_
        rw [← tCount_gatesToCircuit_append, List.takeWhile_append_dropWhile]
      · exact Nat.add_le_add_left (ih gs) _

/-- **The pass does not increase the T-count.** With `unitaryDenote_zxPass`,
    which says the channel is unchanged, this is the cost side of the pass's
    contract. -/
theorem tCount_zxPass_le (fuel rounds : ℕ) (c : Circuit n) :
    TCountOpt.tCount (zxPass fuel rounds c) ≤ TCountOpt.tCount c :=
  le_of_le_of_eq (tCount_zxPassList_le fuel rounds _ (flatten c))
    (tCount_gatesToCircuit_flatten c)

end CatCrypt.Quantum.ZXGraph.Builder
