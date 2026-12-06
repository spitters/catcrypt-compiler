/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGflowLC

/-!
# A focused flow survives a local complementation

Duncan–Kissinger–Perdrix–van de Wetering's Remark B.6 (arXiv:1902.03178): a
focused generalised flow on `G` gives a generalised flow on `G ⋆ u` with `u`
removed. The correction sets change by a symmetric difference — a vertex whose
correction set contains `u` takes on `u`'s own correction set, and drops `u` —
and the numbering does not change at all.

Focus is what makes the transformation work. `oddNbrs_lcAdj` branches on whether
the complemented vertex lies in the odd neighbourhood of the set being read, and
focus decides that branch: `u` lies in no other live non-output's odd
neighbourhood, and lies in its own.

## Main definitions

* `lcCorr` — the correction sets after the step.

## Main results

* `gflowAdjLcAdj` — the transported flow, and `nonempty_gflowAdj_lcAdj` its
  existence form.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open scoped symmDiff

variable {m n : ℕ}

/-- On a symmetric adjacency the odd neighbourhood of a singleton is that
    vertex's own neighbourhood. -/
lemma oddNbrs_adjF_singleton (g : ZXGraph m n) (u : Fin g.totalVertices) :
    oddNbrs g.adjF {u} = nbrs g.adjF u := by
  ext w
  simp only [mem_oddNbrs_singleton, mem_nbrs, adjF_apply]
  rw [g.adj_symm w u]

/-- The correction sets a local complementation at `u` gives: a vertex whose
    correction set contains `u` takes on `u`'s, and drops `u`. -/
def lcCorr {N : ℕ} (corr : Fin N → Finset (Fin N)) (u w : Fin N) : Finset (Fin N) :=
  if u ∈ corr w then (corr w ∆ {u}) ∆ corr u else corr w

variable {N : ℕ}

lemma mem_lcCorr {corr : Fin N → Finset (Fin N)} {u w x : Fin N} (h : u ∈ corr w) :
    x ∈ lcCorr corr u w ↔ ((x ∈ corr w ↔ x = u) ↔ x ∈ corr u) := by
  rw [lcCorr, ite_eq_left h, Finset.mem_symmDiff, Finset.mem_symmDiff, Finset.mem_singleton]
  by_cases h2 : x = u
  · rw [h2]
    by_cases h3 : u ∈ corr u <;> simp [h, h3]
  · by_cases h1 : x ∈ corr w <;> by_cases h3 : x ∈ corr u <;> simp [h1, h2, h3]

/-- The complemented vertex is not in any transported correction set. -/
lemma not_mem_lcCorr {corr : Fin N → Finset (Fin N)} {u w : Fin N} (hu : u ∉ corr u) :
    u ∉ lcCorr corr u w := by
  by_cases h : u ∈ corr w
  · rw [mem_lcCorr h]
    simp [h, hu]
  · rw [lcCorr, ite_eq_right h]
    exact h

/-- Every member of a transported correction set comes from one of the two it is
    built from, or is `u` itself. -/
lemma lcCorr_cases {corr : Fin N → Finset (Fin N)} {u w x : Fin N}
    (h : x ∈ lcCorr corr u w) : x ∈ corr w ∨ x = u ∨ x ∈ corr u := by
  by_cases hu : u ∈ corr w
  · rw [mem_lcCorr hu] at h
    by_cases h1 : x ∈ corr w
    · exact Or.inl h1
    · by_cases h3 : x ∈ corr u
      · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl (by simpa [h1, h3] using h))
  · rw [lcCorr, ite_eq_right hu] at h
    exact Or.inl h

/-! ## The transported flow -/

variable (g : ZXGraph m n) (u : Fin g.totalVertices) (δ : ℝ)
  (live : Finset (Fin g.totalVertices))

/-- **A focused flow survives a local complementation.** The correction sets are
    `lcCorr`, the numbering is unchanged, and the complemented vertex leaves the
    live set. -/
def gflowAdjLcAdj (G : GflowAdj g.adjF (isOutputVertex g) live)
    (hfoc : G.IsFocused) (hu : u ∈ live) (hunot : ¬ isOutputVertex g u) :
    GflowAdj (lcAdj g u δ) (isOutputVertex g) (live.erase u) := by
  have hucorr : u ∉ G.corr u := not_mem_corr_self G u hu hunot
  have hoddu : u ∈ oddNbrs g.adjF (G.corr u) := G.mem_odd_self u hu hunot
  have hnbru : u ∉ nbrs g.adjF u := by
    rw [mem_nbrs, adjF_apply, g.adj_irrefl]
    exact Bool.false_ne_true
  -- Focus at `w` says the complemented vertex is in no other live non-output's
  -- odd neighbourhood.
  have hfocu : ∀ w, w ∈ live → ¬ isOutputVertex g w → w ≠ u →
      u ∉ oddNbrs g.adjF (G.corr w) :=
    fun w hw hwn hwu hc => hwu (hfoc w u hw hwn hu hunot hc).symm
  have hfocw : ∀ w, w ∈ live → ¬ isOutputVertex g w → w ≠ u →
      w ∉ oddNbrs g.adjF (G.corr u) :=
    fun w hw hwn hwu hc => hwu (hfoc u w hu hunot hw hwn hc)
  -- Unpack a live non-output of the new flow.
  have hlive : ∀ w, w ∈ live.erase u → w ∈ live ∧ w ≠ u := fun w hw =>
    ⟨Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  -- Every member of a transported correction set is preceded by `w`.
  have hcorr : ∀ w x, w ∈ live → ¬ isOutputVertex g w → w ≠ u →
      x ∈ lcCorr G.corr u w → G.ord w < G.ord x := by
    intro w x hw hwn hwu hx
    by_cases hc : u ∈ G.corr w
    · have hwu' : G.ord w < G.ord u := G.ord_lt_corr w u hw hwn hc
      rcases lcCorr_cases hx with h | h | h
      · exact G.ord_lt_corr w x hw hwn h
      · rw [h]; exact hwu'
      · have := G.ord_lt_corr u x hu hunot h; omega
    · rw [lcCorr, ite_eq_right hc] at hx
      exact G.ord_lt_corr w x hw hwn hx
  -- The odd neighbourhood after the step, with both branches resolved.
  have hodd : ∀ w, w ∈ live → ¬ isOutputVertex g w → w ≠ u →
      oddNbrs (lcAdj g u δ) (lcCorr G.corr u w) =
        (oddNbrs g.adjF (lcCorr G.corr u w) ∆
          (if u ∈ G.corr w then nbrs g.adjF u \ lcCorr G.corr u w
            else nbrs g.adjF u ∩ lcCorr G.corr u w)) \ {u} := by
    intro w hw hwn hwu
    have hnA : u ∉ lcCorr G.corr u w := not_mem_lcCorr hucorr
    rw [oddNbrs_lcAdj, ← ZXGraph.nbrs_adjF]
    by_cases hc : u ∈ G.corr w
    · have hin : u ∈ oddNbrs g.adjF (lcCorr G.corr u w) := by
        rw [lcCorr, ite_eq_left hc, oddNbrs_symmDiff, oddNbrs_symmDiff,
          oddNbrs_adjF_singleton, Finset.mem_symmDiff, Finset.mem_symmDiff]
        exact Or.inr ⟨hoddu, fun hcc => hcc.elim (fun h => hfocu w hw hwn hwu h.1)
          (fun h => hnbru h.1)⟩
      rw [ite_eq_right (fun hiff : (u ∈ oddNbrs g.adjF (lcCorr G.corr u w) ↔
        u ∈ lcCorr G.corr u w) => hnA (hiff.1 hin)), ite_eq_left hc]
    · have hout : u ∉ oddNbrs g.adjF (lcCorr G.corr u w) := by
        rw [lcCorr, ite_eq_right hc]; exact hfocu w hw hwn hwu
      rw [ite_eq_left (iff_of_false hout hnA), ite_eq_right hc]
  refine ⟨lcCorr G.corr u, G.ord, ?_, ?_, ?_, ?_⟩
  · intro w hwe hwn x hx
    obtain ⟨hw, hwu⟩ := hlive w hwe
    refine Finset.mem_erase.2 ⟨?_, ?_⟩
    · rintro rfl
      exact not_mem_lcCorr hucorr hx
    · rcases lcCorr_cases hx with h | h | h
      · exact G.corr_subset w hw hwn h
      · subst h; exact hu
      · exact G.corr_subset u hu hunot h
  · intro w x hwe hwn hx
    obtain ⟨hw, hwu⟩ := hlive w hwe
    exact hcorr w x hw hwn hwu hx
  · intro w x hwe hwn hx hxw
    obtain ⟨hw, hwu⟩ := hlive w hwe
    rw [hodd w hw hwn hwu, Finset.mem_sdiff, Finset.mem_symmDiff] at hx
    obtain ⟨hx, hxu⟩ := hx
    rw [Finset.mem_singleton] at hxu
    by_cases hxA : x ∈ lcCorr G.corr u w
    · exact hcorr w x hw hwn hwu hxA
    -- `x` is outside the transported set, so the two `nbrs u` contributions
    -- cancel and it lies in one of the two original odd neighbourhoods.
    · by_cases hc : u ∈ G.corr w
      · have hAodd : ∀ y : Fin g.totalVertices,
            y ∈ oddNbrs g.adjF (lcCorr G.corr u w) ↔
              y ∈ (oddNbrs g.adjF (G.corr w) ∆ nbrs g.adjF u) ∆
                oddNbrs g.adjF (G.corr u) := by
          intro y
          rw [lcCorr, ite_eq_left hc, oddNbrs_symmDiff, oddNbrs_symmDiff, oddNbrs_adjF_singleton]
        by_cases hoW : x ∈ oddNbrs g.adjF (G.corr w)
        · exact G.ord_lt_odd w x hw hwn hoW hxw
        by_cases hoU : x ∈ oddNbrs g.adjF (G.corr u)
        · have h1 : G.ord u < G.ord x := G.ord_lt_odd u x hu hunot hoU hxu
          have h2 : G.ord w < G.ord u := G.ord_lt_corr w u hw hwn hc
          omega
        · exfalso
          have hA : x ∈ oddNbrs g.adjF (lcCorr G.corr u w) ↔ x ∈ nbrs g.adjF u := by
            rw [hAodd, Finset.mem_symmDiff, Finset.mem_symmDiff]
            constructor
            · rintro (⟨h, -⟩ | ⟨h, -⟩)
              · rcases h with ⟨h, -⟩ | ⟨h, -⟩
                · exact absurd h hoW
                · exact h
              · exact absurd h hoU
            · intro h
              exact Or.inl ⟨Or.inr ⟨h, hoW⟩, hoU⟩
          have hB : x ∈ (if u ∈ G.corr w then nbrs g.adjF u \ lcCorr G.corr u w
              else nbrs g.adjF u ∩ lcCorr G.corr u w) ↔ x ∈ nbrs g.adjF u := by
            rw [ite_eq_left hc, Finset.mem_sdiff]
            exact and_iff_left hxA
          rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2 (hB.2 (hA.1 h1))
          · exact h2 (hA.2 (hB.1 h1))
      · have hoW : x ∈ oddNbrs g.adjF (G.corr w) := by
          rcases hx with ⟨h, -⟩ | ⟨h, -⟩
          · rwa [lcCorr, ite_eq_right hc] at h
          · rw [ite_eq_right hc, Finset.mem_inter] at h
            exact absurd h.2 hxA
        exact G.ord_lt_odd w x hw hwn hoW hxw
  · intro w hwe hwn
    obtain ⟨hw, hwu⟩ := hlive w hwe
    rw [hodd w hw hwn hwu, Finset.mem_sdiff, Finset.mem_symmDiff, Finset.mem_singleton]
    refine ⟨?_, hwu⟩
    have hwW : w ∉ G.corr w := not_mem_corr_self G w hw hwn
    by_cases hc : u ∈ G.corr w
    · -- `w` is not in the transported set: it is in neither original one.
      have hwU : w ∉ G.corr u := by
        intro hcc
        have h1 : G.ord u < G.ord w := G.ord_lt_corr u w hu hunot hcc
        have h2 : G.ord w < G.ord u := G.ord_lt_corr w u hw hwn hc
        omega
      have hwA : w ∉ lcCorr G.corr u w := by
        rw [mem_lcCorr hc]
        simp [hwW, hwu, hwU]
      have hmw : w ∈ oddNbrs g.adjF (G.corr w) := G.mem_odd_self w hw hwn
      have hmu : w ∉ oddNbrs g.adjF (G.corr u) := hfocw w hw hwn hwu
      have hAodd : w ∈ oddNbrs g.adjF (lcCorr G.corr u w) ↔ w ∉ nbrs g.adjF u := by
        rw [lcCorr, ite_eq_left hc, oddNbrs_symmDiff, oddNbrs_symmDiff, oddNbrs_adjF_singleton,
          Finset.mem_symmDiff, Finset.mem_symmDiff]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · rcases h with ⟨-, hn⟩ | ⟨-, hp⟩
            · exact hn
            · exact absurd hmw hp
          · exact absurd h hmu
        · intro hn
          exact Or.inl ⟨Or.inl ⟨hmw, hn⟩, hmu⟩
      by_cases hn : w ∈ nbrs g.adjF u
      · refine Or.inr ⟨?_, ?_⟩
        · rw [ite_eq_left hc, Finset.mem_sdiff]
          exact ⟨hn, hwA⟩
        · rw [hAodd]
          exact fun hcc => hcc hn
      · refine Or.inl ⟨hAodd.2 hn, ?_⟩
        rw [ite_eq_left hc, Finset.mem_sdiff]
        exact fun hcc => hn hcc.1

    · refine Or.inl ⟨?_, ?_⟩
      · rw [lcCorr, ite_eq_right hc]
        exact G.mem_odd_self w hw hwn
      · rw [ite_eq_right hc, Finset.mem_inter, lcCorr, ite_eq_right hc]
        exact fun hcc => hwW hcc.2

/-- **Local complementation preserves the existence of a flow**, on the vertices
    that remain live. -/
theorem nonempty_gflowAdj_lcAdj (G : GflowAdj g.adjF (isOutputVertex g) live)
    (hfoc : G.IsFocused) (hu : u ∈ live) (hunot : ¬ isOutputVertex g u) :
    Nonempty (GflowAdj (lcAdj g u δ) (isOutputVertex g) (live.erase u)) :=
  ⟨gflowAdjLcAdj g u δ live G hfoc hu hunot⟩

end CatCrypt.Quantum.ZXGraph
