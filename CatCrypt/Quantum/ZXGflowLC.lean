/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGflow

/-!
# What local complementation does to a neighbourhood

`localComplementShift` toggles the edges inside `N(v)` and isolates `v`. Read as
a neighbourhood, that is a symmetric difference: a neighbour of `v` swaps its
neighbourhood with `N(v)`, and everything else keeps its own.

The two removed vertices are what makes the statement not simply `N(w) ∆ N(v)`.
Both `v` and `w` lie in that symmetric difference — `v` because `w ∈ N(v)` puts
`v` in `N(w)` while no vertex neighbours itself, and `w` for the mirror reason —
and neither is a neighbour of `w` afterwards.

`lcAdj` is the result's adjacency read at the original graph's index type. The
two index types are definitionally equal but `totalVertices` is semireducible, so
a statement mentioning both graphs' own neighbourhoods is not type-correct at the
transparency a rewrite uses. Naming the adjacency is what keeps everything below
at one index type.

## Main results

* `lcAdj_iff` — the adjacency after the step, as a proposition.
* `nbrs_lcAdj_of_adj`, `..._of_notAdj`, `..._self` — the three cases of the new
  neighbourhood.
* `card_inter_nbrs_lcAdj_of_adj` — a neighbour of `v` reads a set with `v`'s
  parity added, plus the memberships of the two excluded vertices.
* `oddNbrs_lcAdj` — the same as a set, which is Duncan–Kissinger–Perdrix–van de
  Wetering's Lemma B.4 (arXiv:1902.03178) with the correction the isolation
  adds. This is what a gflow has to be transported across, its conditions being
  read through odd neighbourhoods.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open scoped symmDiff

variable {m n : ℕ}

@[simp] lemma adjF_apply (g : ZXGraph m n) (i j : Fin g.totalVertices) :
    g.adjF i j = g.adj i j := rfl

/-- The adjacency `localComplementShift` produces, read at `g`'s index type. It
    does not depend on the phase shift. -/
def lcAdj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ) :
    Fin g.totalVertices → Fin g.totalVertices → Bool :=
  fun i j => (g.localComplementShift v δ).adj i j

/-- The adjacency after the step, as a proposition. -/
lemma lcAdj_iff (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (w u : Fin g.totalVertices) :
    lcAdj g v δ w u = true ↔
      (w ≠ v ∧ u ≠ v ∧ w ≠ u ∧
        ((w ∈ g.neighbours v ∧ u ∈ g.neighbours v) ↔ g.adj w u = false)) := by
  show (g.localComplementShift v δ).adj w u = true ↔ _
  rw [ZXGraph.localComplementShift_adj]
  by_cases hw : w = v
  · rw [ite_eq_left (Or.inl hw)]; simp [hw]
  by_cases hu : u = v
  · rw [ite_eq_left (Or.inr hu)]; simp [hu]
  rw [ite_eq_right (by tauto)]
  by_cases hwu : w = u
  · subst hwu
    rw [ite_eq_right (by tauto), g.adj_irrefl]
    simp
  by_cases hn : w ∈ g.neighbours v ∧ u ∈ g.neighbours v
  · rw [ite_eq_left ⟨hn.1, hn.2, hwu⟩]
    cases hadj : g.adj w u <;> simp [hw, hu, hwu, hn]
  · rw [ite_eq_right (fun hc => hn ⟨hc.1, hc.2.1⟩)]
    cases hadj : g.adj w u <;> simp [hw, hu, hwu, hn]

lemma mem_neighbours_iff'' (g : ZXGraph m n) (v w : Fin g.totalVertices) :
    w ∈ g.neighbours v ↔ g.adj v w = true := by
  rw [ZXGraph.neighbours, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ w)

/-- The complemented vertex is isolated. -/
@[simp] lemma nbrs_lcAdj_self (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ) :
    nbrs (lcAdj g v δ) v = ∅ := by
  ext u
  rw [mem_nbrs, lcAdj_iff]
  simp

/-- A vertex that is not a neighbour of `v` keeps its neighbourhood. -/
lemma nbrs_lcAdj_of_notAdj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (w : Fin g.totalVertices) (hwv : w ≠ v) (hw : g.adj v w = false) :
    nbrs (lcAdj g v δ) w = g.neighbours w := by
  ext u
  simp only [mem_nbrs, lcAdj_iff, mem_neighbours_iff'']
  have hsym : g.adj w v = false := by rw [g.adj_symm]; exact hw
  constructor
  · rintro ⟨-, -, -, -, h⟩
    cases hadj : g.adj w u
    · exact absurd (h hadj).1 (by rw [hw]; simp)
    · rfl
  · intro h
    have huv : u ≠ v := by rintro rfl; rw [hsym] at h; exact Bool.false_ne_true h
    have hwu : w ≠ u := by rintro rfl; rw [g.adj_irrefl] at h; exact Bool.false_ne_true h
    exact ⟨hwv, huv, hwu, fun hc => absurd hc.1 (by rw [hw]; simp),
      fun hc => absurd (h.symm.trans hc) (by simp)⟩

/-- A neighbour of `v` swaps its neighbourhood with `N(v)`, minus `v` and
    itself. -/
lemma nbrs_lcAdj_of_adj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (w : Fin g.totalVertices) (hw : g.adj v w = true) :
    nbrs (lcAdj g v δ) w = (g.neighbours w ∆ g.neighbours v) \ {v, w} := by
  have hwv : w ≠ v := by
    rintro rfl
    rw [g.adj_irrefl] at hw
    exact Bool.false_ne_true hw
  ext u
  simp only [mem_nbrs, lcAdj_iff, Finset.mem_sdiff, Finset.mem_symmDiff, mem_neighbours_iff'',
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨-, huv, hwu, hiff⟩
    refine ⟨?_, fun hc => hc.elim (fun h => huv h) (fun h => hwu h.symm)⟩
    cases hadj : g.adj w u
    · exact Or.inr ⟨(hiff.2 hadj).2, by simp⟩
    · exact Or.inl ⟨rfl, fun hc => by
        have := hiff.1 ⟨hw, hc⟩; rw [hadj] at this; exact Bool.noConfusion this⟩
  · rintro ⟨h, hne⟩
    have huv : u ≠ v := fun hc => hne (Or.inl hc)
    have hwu : w ≠ u := fun hc => hne (Or.inr hc.symm)
    refine ⟨hwv, huv, hwu, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun hc => absurd hc.2 h2, fun hc => absurd (h1.symm.trans hc) (by simp)⟩
    · refine ⟨fun _ => ?_, fun _ => ⟨hw, h1⟩⟩
      cases hadj : g.adj w u
      · rfl
      · exact absurd hadj h2

/-! ## The odd neighbourhood after the step

The three neighbourhood cases give three parity statements, and the middle one
is the whole content of the step: a neighbour of `v` reads a set through the
symmetric difference, so its parity picks up `v`'s, and the two vertices the
symmetric difference must exclude each contribute their own membership. -/

lemma card_sdiff_pair {α : Type*} [DecidableEq α] (S : Finset α) (a b : α) (hab : a ≠ b) :
    (S \ {a, b}).card + (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) = S.card := by
  have h : S \ {a, b} = (S.erase a).erase b := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hcard : ∀ x ∈ S, 1 ≤ S.card := fun x hx => Finset.card_pos.2 ⟨x, hx⟩
  rw [h]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
  · have h2 : 2 ≤ S.card := Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩),
      Finset.card_erase_of_mem ha, ite_eq_left ha, ite_eq_left hb]
    omega
  · rw [Finset.erase_eq_of_notMem (fun hc => hb (Finset.mem_of_mem_erase hc)),
      Finset.card_erase_of_mem ha, ite_eq_left ha, ite_eq_right hb]
    have := hcard a ha
    omega
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩),
      Finset.erase_eq_of_notMem ha, ite_eq_right ha, ite_eq_left hb]
    have := hcard b hb
    omega
  · rw [Finset.erase_eq_of_notMem (fun hc => hb (Finset.mem_of_mem_erase hc)),
      Finset.erase_eq_of_notMem ha, ite_eq_right ha, ite_eq_right hb]
    omega

/-- A non-neighbour of `v` reads every set with the parity it had. -/
theorem oddNbrs_lcAdj_of_notAdj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (A : Finset (Fin g.totalVertices)) (w : Fin g.totalVertices) (hwv : w ≠ v)
    (hw : g.adj v w = false) :
    (w ∈ oddNbrs (lcAdj g v δ) A ↔ w ∈ oddNbrs g.adjF A) := by
  rw [mem_oddNbrs, mem_oddNbrs, nbrs_lcAdj_of_notAdj g v δ w hwv hw, ZXGraph.nbrs_adjF]

/-- The complemented vertex reads every set as even, being isolated. -/
@[simp] theorem not_mem_oddNbrs_lcAdj_self (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (A : Finset (Fin g.totalVertices)) : v ∉ oddNbrs (lcAdj g v δ) A := by
  rw [mem_oddNbrs, nbrs_lcAdj_self, Finset.inter_empty, Finset.card_empty]
  simp

/-- **A neighbour of `v` picks up `v`'s parity, and the two excluded vertices.** -/
theorem card_inter_nbrs_lcAdj_of_adj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (A : Finset (Fin g.totalVertices)) (w : Fin g.totalVertices) (hw : g.adj v w = true) :
    (A ∩ nbrs (lcAdj g v δ) w).card % 2 =
      ((A ∩ nbrs g.adjF w).card + (A ∩ nbrs g.adjF v).card
        + (if v ∈ A then 1 else 0) + (if w ∈ A then 1 else 0)) % 2 := by
  have hwv : w ≠ v := by
    rintro rfl; rw [g.adj_irrefl] at hw; exact Bool.false_ne_true hw
  have hvw : v ≠ w := Ne.symm hwv
  rw [nbrs_lcAdj_of_adj g v δ w hw]
  have hsplit : A ∩ ((g.neighbours w ∆ g.neighbours v) \ {v, w}) =
      (A ∩ (g.neighbours w ∆ g.neighbours v)) \ {v, w} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdist : A ∩ (g.neighbours w ∆ g.neighbours v) =
      (A ∩ g.neighbours w) ∆ (A ∩ g.neighbours v) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  -- `v` and `w` both lie in the symmetric difference, so each is in the intersection
  -- exactly when it is in `A`.
  have hvmem : ∀ x : Fin g.totalVertices,
      x ∈ (A ∩ g.neighbours w) ∆ (A ∩ g.neighbours v) → x ∈ A := by
    intro x hx
    rcases Finset.mem_symmDiff.1 hx with ⟨h, -⟩ | ⟨h, -⟩ <;> exact (Finset.mem_inter.1 h).1
  have hv : v ∈ (A ∩ g.neighbours w) ∆ (A ∩ g.neighbours v) ↔ v ∈ A := by
    refine ⟨hvmem v, fun hvA => Finset.mem_symmDiff.2 (Or.inl ⟨Finset.mem_inter.2 ⟨hvA, ?_⟩, ?_⟩)⟩
    · rw [mem_neighbours_iff'', g.adj_symm]; exact hw
    · intro hc
      have := (mem_neighbours_iff'' g v v).1 (Finset.mem_inter.1 hc).2
      rw [g.adj_irrefl] at this
      exact Bool.false_ne_true this
  have hwm : w ∈ (A ∩ g.neighbours w) ∆ (A ∩ g.neighbours v) ↔ w ∈ A := by
    refine ⟨hvmem w, fun hwA => Finset.mem_symmDiff.2 (Or.inr ⟨Finset.mem_inter.2 ⟨hwA, ?_⟩, ?_⟩)⟩
    · rw [mem_neighbours_iff'']; exact hw
    · intro hc
      have := (mem_neighbours_iff'' g w w).1 (Finset.mem_inter.1 hc).2
      rw [g.adj_irrefl] at this
      exact Bool.false_ne_true this
  rw [hsplit, hdist]
  have hpair := card_sdiff_pair ((A ∩ g.neighbours w) ∆ (A ∩ g.neighbours v)) v w hvw
  simp only [hv, hwm] at hpair
  have hsym := card_symmDiff_add (A ∩ g.neighbours w) (A ∩ g.neighbours v)
  rw [ZXGraph.nbrs_adjF, ZXGraph.nbrs_adjF]
  omega

/-- **The odd neighbourhood after the step**, as a set.

    Duncan–Kissinger–Perdrix–van de Wetering give this for `G ⋆ v` (Lemma B.4 of
    arXiv:1902.03178), where the two branches are selected by `v ∈ Odd(A)` alone.
    Ours also isolates `v`, which drops `v` from the result and flips the branch
    when `v ∈ A`: a neighbour of `v` loses the edge to `v`, so it loses `v`'s own
    contribution to the parity. -/
theorem oddNbrs_lcAdj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (A : Finset (Fin g.totalVertices)) :
    oddNbrs (lcAdj g v δ) A =
      (oddNbrs g.adjF A ∆
        (if (v ∈ oddNbrs g.adjF A ↔ v ∈ A) then g.neighbours v ∩ A
          else g.neighbours v \ A)) \ {v} := by
  ext w
  rw [Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases hwv : w = v
  · subst hwv
    exact ⟨fun h => absurd h (not_mem_oddNbrs_lcAdj_self g w δ A), fun h => absurd rfl h.2⟩
  by_cases hadj : g.adj v w = true
  · -- `w` is a neighbour of `v`: its parity picks up `v`'s, and the two
    -- memberships the isolation and the symmetric difference remove.
    have hwmem : w ∈ g.neighbours v := (mem_neighbours_iff'' g v w).2 hadj
    have hin : w ∈ g.neighbours v ∩ A ↔ w ∈ A := by
      rw [Finset.mem_inter]; exact and_iff_right hwmem
    have hout : w ∈ g.neighbours v \ A ↔ w ∉ A := by
      rw [Finset.mem_sdiff]; exact and_iff_right hwmem
    have hw' : w ∈ oddNbrs (lcAdj g v δ) A ↔ (A ∩ nbrs (lcAdj g v δ) w).card % 2 = 1 := by
      rw [mem_oddNbrs, Nat.odd_iff]
    have hwo : w ∈ oddNbrs g.adjF A ↔ (A ∩ nbrs g.adjF w).card % 2 = 1 := by
      rw [mem_oddNbrs, Nat.odd_iff]
    have hvo : v ∈ oddNbrs g.adjF A ↔ (A ∩ nbrs g.adjF v).card % 2 = 1 := by
      rw [mem_oddNbrs, Nat.odd_iff]
    -- The branch of the correction that `w` falls in, as a proposition about `w`.
    have hwS : (w ∈ if (v ∈ oddNbrs g.adjF A ↔ v ∈ A) then g.neighbours v ∩ A
        else g.neighbours v \ A) ↔ ((v ∈ oddNbrs g.adjF A ↔ v ∈ A) ↔ w ∈ A) := by
      split_ifs with hcond
      · rw [hin]; exact (iff_true_left hcond).symm
      · rw [hout]; exact (iff_false_left hcond).symm
    rw [hw', card_inter_nbrs_lcAdj_of_adj g v δ A w hadj, hwo, iff_true_intro hwv,
      and_true, hwS, hvo]
    by_cases hvA : v ∈ A <;> by_cases hwA : w ∈ A <;>
      by_cases hcv : (A ∩ nbrs g.adjF v).card % 2 = 1 <;>
      by_cases hcw : (A ∩ nbrs g.adjF w).card % 2 = 1 <;>
      simp only [hvA, hwA, hcv, hcw, ite_true, ite_false, iff_true, iff_false, true_iff,
        false_iff, not_true_eq_false, not_false_eq_true, and_true, and_false, true_and,
        false_and, or_false, false_or, or_true, true_or, ite_true, ite_false] <;>
      omega
  · -- `w` is not a neighbour of `v`: it keeps every parity, and lies in neither
    -- branch of the correction.
    have hnw : g.adj v w = false := by simpa using hadj
    have hwmem : w ∉ g.neighbours v := fun hc => hadj ((mem_neighbours_iff'' g v w).1 hc)
    rw [oddNbrs_lcAdj_of_notAdj g v δ A w hwv hnw]
    have hno : ¬ (w ∈ (if (v ∈ oddNbrs g.adjF A ↔ v ∈ A) then g.neighbours v ∩ A
        else g.neighbours v \ A)) := by
      split_ifs
      · exact fun hc => hwmem (Finset.mem_inter.1 hc).1
      · exact fun hc => hwmem (Finset.mem_sdiff.1 hc).1
    tauto

end CatCrypt.Quantum.ZXGraph
