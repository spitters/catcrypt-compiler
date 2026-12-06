/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXResGraph

/-!
# Pivoting on residues

`reduce` fires only at a proper Clifford vertex, since local complementation's
domain is a `±π/2` phase. A Pauli vertex — residue `0` or `2` — is removed by
pivoting on an edge between two of them, which is a different rule with a
different domain.

`pivotResidue` is that rule on the residue representation, mirroring
`lcResidueShift`: the adjacency is the rule's, and the phase shift is a residue
`2` where the rule adds `π`. `graphDenote_pivotResidue` says the two denote the
same, and `graphEquiv_pivotResidue` carries `pivotLC_preserves` across.

## Main definitions

* `pivotResidue` — the pivot on residues.
* `IsPivotResidueSite` — the edge the rule applies at, decidable.
* `reducePivot` — fire the pivot one site at a time.
* `pivotStep`, `pivotBatch`, `pivotTable`, `pivotStepT` — the pivot at a pair
  when it is a site, a pass of such pivots, the pivot on the adjacency table,
  and the step on the arrays.
* `findPivotSites` — a set of sites whose touched vertex sets are pairwise
  disjoint.
* `reducePivotBatch` — fire the pivot a pass at a time, with one table rebuild
  per pass.
* `scanPivot`, `rewindPivot`, `reducePivotOrderedT`, `reducePivotOrdered` —
  `reducePivot`'s site order on the arrays: the search resumes at the least
  vertex the last pivot could have affected.
* `reduceFull` — extend the boundary, then run local complementation and the
  pivot, each in its one-site order on the arrays.

## Main results

* `graphDenote_pivotResidue` — the residue step is the rule's step.
* `graphEquiv_pivotResidue` — a step preserves the denotation up to a nonzero
  scalar.
* `graphEquiv_reducePivot`, `graphEquiv_reducePivotBatch`,
  `graphEquiv_reduceFull` — and so do the loops.
* `toRes_reducePivotOrderedT`, `reducePivotOrdered_eq`, `reduceFull_eq` — the
  ordered loop on the arrays is `reducePivot`, and `reduceFull` is the one-site
  loops in sequence.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-- The pivot on residues: isolate `u` and `v`, toggle the cross edges between
    their neighbourhoods, and add `π` — residue `2` — on their common
    neighbours. -/
def pivotResidue (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) :
    ResGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    if g.adj u (vertexOfInterior g i) = true ∧ g.adj v (vertexOfInterior g i) = true
      then g.phase i + 4 else g.phase i
  adj := fun i j =>
    if i = u ∨ j = u ∨ i = v ∨ j = v then false
    else if (g.adj u i = true ∨ g.adj v i = true) ∧ (g.adj u j = true ∨ g.adj v j = true)
        ∧ ((g.adj u i ≠ g.adj u j) ∨ (g.adj v i ≠ g.adj v j))
      then !g.adj i j
      else g.adj i j
  adj_symm := by
    intro i j
    by_cases h1 : i = u ∨ j = u ∨ i = v ∨ j = v
    · rw [ite_eq_left h1, ite_eq_left (by tauto : j = u ∨ i = u ∨ j = v ∨ i = v)]
    · rw [ite_eq_right h1, ite_eq_right (by tauto : ¬(j = u ∨ i = u ∨ j = v ∨ i = v))]
      by_cases h3 : (g.adj u i = true ∨ g.adj v i = true) ∧
          (g.adj u j = true ∨ g.adj v j = true)
          ∧ ((g.adj u i ≠ g.adj u j) ∨ (g.adj v i ≠ g.adj v j))
      · rw [ite_eq_left h3, ite_eq_left (⟨h3.2.1, h3.1, by tauto⟩ :
          (g.adj u j = true ∨ g.adj v j = true) ∧ (g.adj u i = true ∨ g.adj v i = true)
            ∧ ((g.adj u j ≠ g.adj u i) ∨ (g.adj v j ≠ g.adj v i))), g.adj_symm]
      · rw [ite_eq_right h3, ite_eq_right (by intro ⟨a, b, c⟩; exact h3 ⟨b, a, by tauto⟩ :
          ¬((g.adj u j = true ∨ g.adj v j = true) ∧ (g.adj u i = true ∨ g.adj v i = true)
            ∧ ((g.adj u j ≠ g.adj u i) ∨ (g.adj v j ≠ g.adj v i)))), g.adj_symm]
  adj_irrefl := by
    intro i
    by_cases h : i = u ∨ i = u ∨ i = v ∨ i = v
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by intro ⟨_, _, c⟩; rcases c with c | c <;> exact c rfl :
        ¬((g.adj u i = true ∨ g.adj v i = true) ∧ (g.adj u i = true ∨ g.adj v i = true)
          ∧ ((g.adj u i ≠ g.adj u i) ∨ (g.adj v i ≠ g.adj v i))))]
      exact g.adj_irrefl i

@[simp] lemma pivotResidue_numInterior (g : ResGraph m n)
    (u v : Fin (m + n + g.numInterior)) : (pivotResidue g u v).numInterior = g.numInterior :=
  rfl

/-- The residue pivot's adjacency is the rule's. -/
lemma pivotResidue_adj_eq (g : ResGraph m n) (u v i j : Fin (m + n + g.numInterior)) :
    (pivotResidue g u v).adj i j = (g.toZXGraph.pivotLC u v).adj i j := rfl

/-- The residue pivot's phase is the rule's, as `graphDenote` reads it. The two
    differ by a multiple of `2π`, which the exponential does not see. -/
lemma expPhase_pivotResidue (g : ResGraph m n) (u v : Fin (m + n + g.numInterior))
    (k : Fin g.numInterior) :
    Complex.exp (Complex.I * (phaseOfResidue ((pivotResidue g u v).phase k) : ℝ)) =
      Complex.exp (Complex.I * ((g.toZXGraph.pivotLC u v).phase k : ℝ)) := by
  show Complex.exp (Complex.I *
      ((phaseOfResidue (if g.adj u (vertexOfInterior g k) = true ∧
        g.adj v (vertexOfInterior g k) = true then g.phase k + 4 else g.phase k)) : ℝ)) =
    Complex.exp (Complex.I *
      ((if g.adj u (vertexOfInterior g k) = true ∧ g.adj v (vertexOfInterior g k) = true
        then phaseOfResidue (g.phase k) + Real.pi else phaseOfResidue (g.phase k)) : ℝ))
  by_cases hn : g.adj u (vertexOfInterior g k) = true ∧ g.adj v (vertexOfInterior g k) = true
  · rw [ite_eq_left hn, ite_eq_left hn, expPhase_phaseOfResidue_add]
    show Complex.exp (Complex.I * ((phaseOfResidue (g.phase k) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((phaseOfResidue 4 : ℝ) : ℂ)) = _
    rw [show phaseOfResidue 4 = Real.pi from rfl]
    push_cast
    rw [mul_add, Complex.exp_add]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **The residue pivot is the rule's pivot.** -/
theorem graphDenote_pivotResidue (g : ResGraph m n)
    (u v : Fin (m + n + g.numInterior)) :
    graphDenote (pivotResidue g u v).toZXGraph =
      graphDenote (g.toZXGraph.pivotLC u v) :=
  graphDenote_congr_exp _ _ rfl (fun i j => pivotResidue_adj_eq g u v i j)
    (fun w hw => expPhase_pivotResidue g u v
      (interiorIndex (pivotResidue g u v).toZXGraph w hw))

/-! ## The site -/

-- `toZXGraph` and `pivotResidue` keep `numInterior`; unfolding them (and
-- `isInterior`) when implicit arguments are checked lets the residue graph's
-- index type and `Fin g.toZXGraph.totalVertices` be identified.
attribute [local implicit_reducible] ResGraph.toZXGraph ZXGraph.isInterior pivotResidue

/-- The edge the pivot applies at: two adjacent interior vertices, both of
    residue `0`, with every neighbour of each interior. -/
def IsPivotResidueSite (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) : Prop :=
  m + n ≤ u.val ∧ m + n ≤ v.val ∧ g.adj u v = true ∧
    residueAt g u = 0 ∧ residueAt g v = 0 ∧
    (∀ w, g.adj u w = true → m + n ≤ w.val) ∧ (∀ w, g.adj v w = true → m + n ≤ w.val)

instance (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) :
    Decidable (IsPivotResidueSite g u v) := by
  unfold IsPivotResidueSite
  infer_instance

/-- The site test as a list traversal, for the same reason `isLCSiteB` is one:
    the two `∀` over vertices decide the same thing through `Fintype`, which
    rebuilds the vertex set for every candidate pair, and there are quadratically
    many pairs. -/
def isPivotSiteB (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) : Bool :=
  decide (m + n ≤ u.val) && decide (m + n ≤ v.val) && g.adj u v &&
    decide (residueAt g u = 0) && decide (residueAt g v = 0) &&
    (List.finRange (m + n + g.numInterior)).all
      (fun w => !g.adj u w || decide (m + n ≤ w.val)) &&
    (List.finRange (m + n + g.numInterior)).all
      (fun w => !g.adj v w || decide (m + n ≤ w.val))

theorem isPivotResidueSite_of_isPivotSiteB (g : ResGraph m n)
    (u v : Fin (m + n + g.numInterior)) (h : isPivotSiteB g u v = true) :
    IsPivotResidueSite g u v := by
  rw [isPivotSiteB] at h
  obtain ⟨h6, h7⟩ := Bool.and_eq_true .. ▸ h
  obtain ⟨h5, h6'⟩ := Bool.and_eq_true .. ▸ h6
  obtain ⟨h4, h5'⟩ := Bool.and_eq_true .. ▸ h5
  obtain ⟨h3, h4'⟩ := Bool.and_eq_true .. ▸ h4
  obtain ⟨h2, h3'⟩ := Bool.and_eq_true .. ▸ h3
  obtain ⟨h1, h2'⟩ := Bool.and_eq_true .. ▸ h2
  refine ⟨of_decide_eq_true h1, of_decide_eq_true h2', h3', of_decide_eq_true h4',
    of_decide_eq_true h5', ?_, ?_⟩
  · intro w hw
    have := (List.all_eq_true.1 h6') w (List.mem_finRange w)
    rw [hw] at this
    simpa using this
  · intro w hw
    have := (List.all_eq_true.1 h7) w (List.mem_finRange w)
    rw [hw] at this
    simpa using this

/-- **A pivot step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotResidue (g : ResGraph m n) (u v : Fin (m + n + g.numInterior))
    (h : IsPivotResidueSite g u v) :
    ZXGraph.GraphEquiv (graphDenote (pivotResidue g u v).toZXGraph)
      (graphDenote g.toZXGraph) := by
  obtain ⟨hu, hv, huv, hpu, hpv, hnu, hnv⟩ := h
  have hiu : g.toZXGraph.isInterior u := hu
  have hiv : g.toZXGraph.isInterior v := hv
  have hphu : g.toZXGraph.phase (interiorIndex g.toZXGraph u hiu) = 0 := by
    rw [ResGraph.toZXGraph_phase]
    rw [residueAt, dite_eq_left hu] at hpu
    exact congrArg phaseOfResidue hpu
  have hphv : g.toZXGraph.phase (interiorIndex g.toZXGraph v hiv) = 0 := by
    rw [ResGraph.toZXGraph_phase]
    rw [residueAt, dite_eq_left hv] at hpv
    exact congrArg phaseOfResidue hpv
  rw [graphDenote_pivotResidue]
  exact pivotLC_preserves g.toZXGraph u v hiu hiv huv hphu hphv
    (fun w hw => hnu w hw) (fun w hw => hnv w hw)

/-- Search the vertex pairs for an edge the pivot applies at. -/
def findPivotSite (g : ResGraph m n) :
    Option (Fin (m + n + g.numInterior) × Fin (m + n + g.numInterior)) :=
  ((List.finRange (m + n + g.numInterior)) ×ˢ
    (List.finRange (m + n + g.numInterior))).find?
      (fun p => isPivotSiteB g p.1 p.2)

/-- What the search returns is a site. -/
theorem isPivotResidueSite_of_findPivotSite (g : ResGraph m n)
    {p : Fin (m + n + g.numInterior) × Fin (m + n + g.numInterior)}
    (h : findPivotSite g = some p) : IsPivotResidueSite g p.1 p.2 := by
  rw [findPivotSite] at h
  have hp := List.find?_some h
  exact isPivotResidueSite_of_isPivotSiteB g p.1 p.2 hp

/-- **The pivot reduction.** Fire an available edge until none is left or the
    fuel runs out. -/
def reducePivot : ℕ → ResGraph m n → ResGraph m n
  | 0, g => g
  | k + 1, g =>
    match findPivotSite g with
    | none => g
    | some p => reducePivot k (tabulate (pivotResidue g p.1 p.2))

/-- **The pivot reduction preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reducePivot (k : ℕ) (g : ResGraph m n) :
    ZXGraph.GraphEquiv (graphDenote (reducePivot k g).toZXGraph)
      (graphDenote g.toZXGraph) := by
  induction k generalizing g with
  | zero => exact ZXGraph.GraphEquiv.refl _
  | succ k ih =>
    rw [reducePivot]
    cases hf : findPivotSite g with
    | none => exact ZXGraph.GraphEquiv.refl _
    | some p =>
      show ZXGraph.GraphEquiv (graphDenote (reducePivot k (tabulate
        (pivotResidue g p.1 p.2))).toZXGraph) _
      rw [tabulate_eq]
      exact ZXGraph.GraphEquiv.trans (ih (pivotResidue g p.1 p.2))
        (graphEquiv_pivotResidue g p.1 p.2 (isPivotResidueSite_of_findPivotSite g hf))

/-! ## The batched pivot reduction

The pivot at `u, v` changes the table only in the rows of `u`, `v` and their
neighbours, so a pass of pivots whose touched vertex sets are pairwise disjoint
costs at most one table rebuild, as `reduceBatch` does for local
complementation. `pivotTable` rewrites the touched rows, `pivotStepT` is the
step on `TabGraph`, and `toRes_pivotStepT` says it is `pivotStep` on the graph
the arrays describe. Each step re-runs the site test on the graph in front of it
and fires only where the test passes. -/

/-- The pivot at `p` when `p` is a site, and the graph itself otherwise. The
    pair is of natural numbers, so that the argument type does not mention the
    graph. -/
def pivotStep (g : ResGraph m n) (p : ℕ × ℕ) : ResGraph m n :=
  if h : p.1 < m + n + g.numInterior ∧ p.2 < m + n + g.numInterior then
    if isPivotSiteB g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ then pivotResidue g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else g
  else g

/-- **A step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotStep (g : ResGraph m n) (p : ℕ × ℕ) :
    ZXGraph.GraphEquiv (graphDenote (pivotStep g p).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [pivotStep]
  split_ifs with h hs
  · exact graphEquiv_pivotResidue g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
      (isPivotResidueSite_of_isPivotSiteB g _ _ hs)
  · exact ZXGraph.GraphEquiv.refl _
  · exact ZXGraph.GraphEquiv.refl _

/-- The pivots at each pair of a list, in order. -/
def pivotBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) : ResGraph m n :=
  ps.foldl pivotStep g

/-- **A pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) :
    ZXGraph.GraphEquiv (graphDenote (pivotBatch g ps).toZXGraph) (graphDenote g.toZXGraph) := by
  induction ps generalizing g with
  | nil => exact ZXGraph.GraphEquiv.refl _
  | cons p rest ih =>
    show ZXGraph.GraphEquiv (graphDenote (pivotBatch (pivotStep g p) rest).toZXGraph) _
    exact ZXGraph.GraphEquiv.trans (ih (pivotStep g p)) (graphEquiv_pivotStep g p)

/-- The pivot at `u, v` on an adjacency table of `N` rows: rows `u` and `v` are
    cleared, the row of each neighbour of either is rebuilt, and every other row
    is kept. -/
def pivotTable (t : Array (Array Bool)) (N u v : ℕ) : Array (Array Bool) :=
  let ru := t.getD u #[]
  let rv := t.getD v #[]
  Array.ofFn (n := N) fun i =>
    if i.val = u ∨ i.val = v then Array.replicate N false
    else if ru.getD i.val false || rv.getD i.val false then
      Array.ofFn (n := N) fun j =>
        if j.val = u ∨ j.val = v then false
        else if (ru.getD j.val false = true ∨ rv.getD j.val false = true) ∧
            ((ru.getD i.val false ≠ ru.getD j.val false) ∨
              (rv.getD i.val false ≠ rv.getD j.val false))
          then !(t.getD i.val #[]).getD j.val false
          else (t.getD i.val #[]).getD j.val false
    else t.getD i.val #[]

/-- The rewritten table reads as `pivotResidue`'s adjacency. -/
theorem adjOfTable_pivotTable {N : ℕ} (t : Array (Array Bool))
    (hs : ∀ i j : Fin N, adjOfTable t i j = adjOfTable t j i) (u v i j : Fin N) :
    adjOfTable (pivotTable t N u.val v.val) i j =
      if i = u ∨ j = u ∨ i = v ∨ j = v then false
      else if (adjOfTable t u i = true ∨ adjOfTable t v i = true) ∧
          (adjOfTable t u j = true ∨ adjOfTable t v j = true) ∧
          ((adjOfTable t u i ≠ adjOfTable t u j) ∨ (adjOfTable t v i ≠ adjOfTable t v j))
        then !adjOfTable t i j
        else adjOfTable t i j := by
  have hru : ∀ a : Fin N, (t.getD u.val #[]).getD a.val false = adjOfTable t u a :=
    fun a => rfl
  have hrv : ∀ a : Fin N, (t.getD v.val #[]).getD a.val false = adjOfTable t v a :=
    fun a => rfl
  show ((pivotTable t N u.val v.val).getD i.val #[]).getD j.val false = _
  rw [pivotTable, getD_ofFn]
  simp only [hru, hrv]
  by_cases hi : i = u ∨ i = v
  · rw [ite_eq_left (show i.val = u.val ∨ i.val = v.val from
      hi.elim (fun h => Or.inl (congrArg Fin.val h)) (fun h => Or.inr (congrArg Fin.val h))),
      ite_eq_left (by tauto : i = u ∨ j = u ∨ i = v ∨ j = v)]
    simp
  · rw [ite_eq_right (show ¬ (i.val = u.val ∨ i.val = v.val) from
      fun h => hi (h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))))]
    by_cases hj : j = u ∨ j = v
    · rw [ite_eq_left (by tauto : i = u ∨ j = u ∨ i = v ∨ j = v)]
      split_ifs with hn
      · rw [getD_ofFn, ite_eq_left (show j.val = u.val ∨ j.val = v.val from
          hj.elim (fun h => Or.inl (congrArg Fin.val h))
            (fun h => Or.inr (congrArg Fin.val h)))]
      · show adjOfTable t i j = false
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
        rcases hj with hj | hj
        · subst hj; rw [hs]; exact hn.1
        · subst hj; rw [hs]; exact hn.2
    · rw [ite_eq_right (by tauto : ¬ (i = u ∨ j = u ∨ i = v ∨ j = v))]
      by_cases hn : adjOfTable t u i = true ∨ adjOfTable t v i = true
      · rw [ite_eq_left (by simpa using hn), getD_ofFn,
          ite_eq_right (show ¬ (j.val = u.val ∨ j.val = v.val) from
            fun h => hj (h.elim (fun h => Or.inl (Fin.ext h)) (fun h => Or.inr (Fin.ext h))))]
        by_cases hc : (adjOfTable t u j = true ∨ adjOfTable t v j = true) ∧
            ((adjOfTable t u i ≠ adjOfTable t u j) ∨ (adjOfTable t v i ≠ adjOfTable t v j))
        · rw [ite_eq_left hc, ite_eq_left (show (adjOfTable t u i = true ∨ adjOfTable t v i = true) ∧
            (adjOfTable t u j = true ∨ adjOfTable t v j = true) ∧
            ((adjOfTable t u i ≠ adjOfTable t u j) ∨ (adjOfTable t v i ≠ adjOfTable t v j))
            from ⟨hn, hc.1, hc.2⟩)]
          rfl
        · rw [ite_eq_right hc, ite_eq_right (show ¬ ((adjOfTable t u i = true ∨ adjOfTable t v i = true) ∧
            (adjOfTable t u j = true ∨ adjOfTable t v j = true) ∧
            ((adjOfTable t u i ≠ adjOfTable t u j) ∨ (adjOfTable t v i ≠ adjOfTable t v j)))
            from fun h => hc ⟨h.2.1, h.2.2⟩)]
          rfl
      · rw [ite_eq_right (by simpa using hn), ite_eq_right (show ¬ ((adjOfTable t u i = true ∨
            adjOfTable t v i = true) ∧ (adjOfTable t u j = true ∨ adjOfTable t v j = true) ∧
            ((adjOfTable t u i ≠ adjOfTable t u j) ∨ (adjOfTable t v i ≠ adjOfTable t v j)))
            from fun h => hn h.1)]
        rfl

/-- The pivot at `u, v` on the arrays. -/
def pivotT (t : TabGraph m n) (u v : Fin (m + n + t.numInterior)) : TabGraph m n where
  numInterior := t.numInterior
  phases := Array.ofFn (n := t.numInterior) fun i =>
    if adjOfTable t.table u (vertexOfInterior t.toRes i) = true ∧
        adjOfTable t.table v (vertexOfInterior t.toRes i) = true
      then t.phases.getD i.val 0 + 4 else t.phases.getD i.val 0
  table := pivotTable t.table (m + n + t.numInterior) u.val v.val
  symm := fun i j => by
    rw [adjOfTable_pivotTable t.table t.symm, adjOfTable_pivotTable t.table t.symm]
    exact (pivotResidue t.toRes u v).adj_symm i j
  irrefl := fun i => by
    rw [adjOfTable_pivotTable t.table t.symm]
    exact (pivotResidue t.toRes u v).adj_irrefl i

/-- **The array pivot is the residue pivot.** -/
theorem toRes_pivotT (t : TabGraph m n) (u v : Fin (m + n + t.numInterior)) :
    (pivotT t u v).toRes = pivotResidue t.toRes u v := by
  show ResGraph.mk t.numInterior _ _ _ _ = ResGraph.mk t.numInterior _ _ _ _
  congr 1
  · funext i; exact getD_ofFn _ i 0
  · funext i j; exact adjOfTable_pivotTable t.table t.symm u v i j

/-- The step at pair `p` on the arrays: `pivotStep` on the graph they
    describe. -/
def pivotStepT (t : TabGraph m n) (p : ℕ × ℕ) : TabGraph m n :=
  if h : p.1 < m + n + t.numInterior ∧ p.2 < m + n + t.numInterior then
    if isPivotSiteB t.toRes ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ then pivotT t ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ else t
  else t

theorem toRes_pivotStepT (t : TabGraph m n) (p : ℕ × ℕ) :
    (pivotStepT t p).toRes = pivotStep t.toRes p := by
  rw [pivotStepT, pivotStep]
  show _ = if h : p.1 < m + n + t.numInterior ∧ p.2 < m + n + t.numInterior then
      if isPivotSiteB t.toRes ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ then pivotResidue t.toRes ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
      else t.toRes
    else t.toRes
  split_ifs with h hs
  · exact toRes_pivotT t ⟨p.1, h.1⟩ ⟨p.2, h.2⟩
  · rfl
  · rfl

/-- **A pass on the arrays is the pass on the graph they describe.** -/
theorem toRes_foldl_pivotStepT (t : TabGraph m n) (ps : List (ℕ × ℕ)) :
    (ps.foldl pivotStepT t).toRes = pivotBatch t.toRes ps := by
  induction ps generalizing t with
  | nil => rfl
  | cons p rest ih =>
    show (rest.foldl pivotStepT (pivotStepT t p)).toRes = pivotBatch (pivotStep t.toRes p) rest
    rw [ih, toRes_pivotStepT]

/-- Scan the candidate vertices; at an unmarked vertex `u` none of whose
    neighbours is marked, keep the first neighbour `v` with `u, v` a site and no
    neighbour of `v` marked, and mark `u`, `v` and both neighbourhoods. -/
def findPivotSitesFrom (g : ResGraph m n) :
    List (Fin (m + n + g.numInterior)) → Array Bool → List (ℕ × ℕ)
  | [], _ => []
  | u :: rest, claimed =>
    if claimed.getD u.val false then findPivotSitesFrom g rest claimed
    else
      let nu := neighbourList g u
      if anyClaimed claimed nu then findPivotSitesFrom g rest claimed
      else
        match nu.find? (fun v => isPivotSiteB g u v &&
            !anyClaimed claimed (neighbourList g v)) with
        | none => findPivotSitesFrom g rest claimed
        | some v =>
          (u.val, v.val) :: findPivotSitesFrom g rest
            (claimAll (claimAll (claimed.setIfInBounds u.val true) nu) (neighbourList g v))

/-- A set of pivot sites whose touched vertex sets are pairwise disjoint, taken
    greedily in vertex order. -/
def findPivotSites (g : ResGraph m n) : List (ℕ × ℕ) :=
  findPivotSitesFrom g (List.finRange (m + n + g.numInterior))
    (Array.replicate (m + n + g.numInterior) false)

/-- **Fire the pivot a pass at a time until no site is left**, or the fuel runs
    out, on the arrays. The fuel counts passes. -/
def reducePivotBatchT : ℕ → TabGraph m n → TabGraph m n
  | 0, t => t
  | k + 1, t =>
    match findPivotSites t.toRes with
    | [] => t
    | ps => reducePivotBatchT k (ps.foldl pivotStepT t)

/-- **The batched pivot loop on the arrays preserves the denotation up to a
    nonzero scalar.** -/
theorem graphEquiv_reducePivotBatchT (k : ℕ) (t : TabGraph m n) :
    ZXGraph.GraphEquiv (graphDenote (reducePivotBatchT k t).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction k generalizing t with
  | zero => exact ZXGraph.GraphEquiv.refl _
  | succ k ih =>
    rw [reducePivotBatchT]
    cases hf : findPivotSites t.toRes with
    | nil => exact ZXGraph.GraphEquiv.refl _
    | cons p ps =>
      show ZXGraph.GraphEquiv (graphDenote
        (reducePivotBatchT k ((p :: ps).foldl pivotStepT t)).toRes.toZXGraph) _
      refine ZXGraph.GraphEquiv.trans (ih _) ?_
      rw [toRes_foldl_pivotStepT]
      exact graphEquiv_pivotBatch t.toRes (p :: ps)

/-- **Fire the pivot a pass at a time until no site is left**, or the fuel runs
    out. The fuel counts passes, not steps. -/
def reducePivotBatch (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  (reducePivotBatchT k g.toTab).toRes

/-- **The batched pivot loop preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reducePivotBatch (k : ℕ) (g : ResGraph m n) :
    ZXGraph.GraphEquiv (graphDenote (reducePivotBatch k g).toZXGraph)
      (graphDenote g.toZXGraph) := by
  have h := graphEquiv_reducePivotBatchT k g.toTab
  rw [toRes_toTab] at h
  exact h

/-! ## The one-site order on the arrays

`reducePivot` fires the first site in row-major order of the vertex pairs.
`reducePivotOrderedT` fires the same sites in the same order on `TabGraph`: a
pivot at `u, v` changes whether a pair `a, b` is a site only when `a` is one of
the touched vertices — `u`, `v` and their neighbours — or a neighbour of one,
so the next search starts at the least such vertex rather than at row `0`.
`toRes_reducePivotOrderedT` says the two loops agree. -/

/-- `find?` over a product is the first row holding a hit, then the first hit
    in that row. -/
lemma find?_product {α β : Type} (l : List α) (r : List β) (P : α × β → Bool) :
    (l ×ˢ r).find? P =
      (l.find? (fun a => (r.find? (fun b => P (a, b))).isSome)).bind
        (fun a => (r.find? (fun b => P (a, b))).map (fun b => (a, b))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.product_cons, List.find?_append, List.find?_map, List.find?_cons]
    have hc : (P ∘ fun b => (a, b)) = fun b => P (a, b) := rfl
    rw [hc]
    cases hr : r.find? (fun b => P (a, b)) with
    | none => simp [ih]
    | some b => simp [hr]

/-- The site test at natural-number indices, `false` out of range. -/
def pivotSiteAtNat (g : ResGraph m n) (a b : ℕ) : Bool :=
  if h : a < m + n + g.numInterior ∧ b < m + n + g.numInterior then
    isPivotSiteB g ⟨a, h.1⟩ ⟨b, h.2⟩
  else false

/-- No pair whose first vertex is below `p` is a site. -/
def NoPivotSiteBelow (g : ResGraph m n) (p : ℕ) : Prop :=
  ∀ a b, a < p → pivotSiteAtNat g a b = false

/-- The first vertex `b` with `a, b` a site. -/
def rowSite (g : ResGraph m n) (a : Fin (m + n + g.numInterior)) :
    Option (Fin (m + n + g.numInterior)) :=
  (List.finRange (m + n + g.numInterior)).find? (fun b => isPivotSiteB g a b)

/-- The first site, in row-major order, whose first vertex is at or above `p`. -/
def scanPivot (g : ResGraph m n) (p : ℕ) :
    Option (Fin (m + n + g.numInterior) × Fin (m + n + g.numInterior)) :=
  (((List.finRange (m + n + g.numInterior)).drop p).find? (fun a => (rowSite g a).isSome)).bind
    (fun a => (rowSite g a).map (fun b => (a, b)))

/-- The search, row by row. -/
theorem findPivotSite_eq_rows (g : ResGraph m n) :
    findPivotSite g =
      ((List.finRange (m + n + g.numInterior)).find? (fun a => (rowSite g a).isSome)).bind
        (fun a => (rowSite g a).map (fun b => (a, b))) := by
  rw [findPivotSite, find?_product]
  rfl

/-- When no row below `p` holds a site, the scan from `p` is the search. -/
theorem scanPivot_eq_findPivotSite (g : ResGraph m n) (p : ℕ) (h : NoPivotSiteBelow g p) :
    scanPivot g p = findPivotSite g := by
  rw [scanPivot, findPivotSite_eq_rows]
  conv_rhs => rw [← List.take_append_drop p (List.finRange (m + n + g.numInterior))]
  rw [List.find?_append]
  have hnone : ((List.finRange (m + n + g.numInterior)).take p).find?
      (fun a => (rowSite g a).isSome) = none := by
    rw [List.find?_eq_none]
    intro a ha
    obtain ⟨i, hi, hia⟩ := List.mem_take_iff_getElem.1 ha
    have hi' : i < p ∧ i < m + n + g.numInterior := by simpa using hi
    rw [List.getElem_finRange] at hia
    subst hia
    have hrow : rowSite g ⟨i, hi'.2⟩ = none := by
      rw [rowSite, List.find?_eq_none]
      intro b _
      have := h i b.val hi'.1
      rw [pivotSiteAtNat, dite_eq_left ⟨hi'.2, b.isLt⟩] at this
      simpa using this
    simp [hrow]
  rw [hnone, Option.none_or]

/-- No row below what the search returns holds a site. -/
theorem isPivotSiteB_eq_false_of_lt_findPivotSite (g : ResGraph m n)
    {q : Fin (m + n + g.numInterior) × Fin (m + n + g.numInterior)}
    (h : findPivotSite g = some q) (a b : Fin (m + n + g.numInterior))
    (ha : a.val < q.1.val) : isPivotSiteB g a b = false := by
  rw [findPivotSite_eq_rows, Option.bind_eq_some_iff] at h
  obtain ⟨u, hfind, hmap⟩ := h
  rw [Option.map_eq_some_iff] at hmap
  obtain ⟨v, -, huv⟩ := hmap
  have hu : u = q.1 := by rw [← huv]
  subst hu
  rw [List.find?_eq_some_iff_getElem] at hfind
  obtain ⟨-, i, hi, hiu, hb⟩ := hfind
  rw [List.getElem_finRange] at hiu
  have hai : a.val < i := by rw [← hiu] at ha; simpa using ha
  have hrow := hb a.val (by simpa using hai)
  rw [List.getElem_finRange] at hrow
  have hrow' : rowSite g a = none := by
    simp only [Fin.cast_mk, Fin.eta] at hrow
    cases hr : rowSite g a
    · rfl
    · rw [hr] at hrow; exact absurd hrow (by simp)
  rw [rowSite, List.find?_eq_none] at hrow'
  simpa using hrow' b (List.mem_finRange b)

/-- The vertices a pivot at `u, v` touches: `u`, `v` and their neighbours. -/
def pivotTouched (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) :
    List (Fin (m + n + g.numInterior)) :=
  u :: v :: (neighbourList g u ++ neighbourList g v)

/-- The least vertex among the touched vertices and their neighbours. -/
def rewindPivot (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) : ℕ :=
  ((pivotTouched g u v ++ (pivotTouched g u v).flatMap (neighbourList g)).map Fin.val).foldl
    min u.val

lemma rewindPivot_le (g : ResGraph m n) (u v : Fin (m + n + g.numInterior)) :
    rewindPivot g u v ≤ u.val :=
  foldl_min_le_init _ _

/-- A vertex a pivot at `u, v` leaves alone, together with its whole
    neighbourhood: neither `u` nor `v`, adjacent to neither, and with no
    neighbour that is `u`, `v` or adjacent to either. -/
def Untouched (g : ResGraph m n) (u v a : Fin (m + n + g.numInterior)) : Prop :=
  a ≠ u ∧ a ≠ v ∧ g.adj u a = false ∧ g.adj v a = false ∧
    ∀ b, g.adj a b = true → b ≠ u ∧ b ≠ v ∧ g.adj u b = false ∧ g.adj v b = false

lemma mem_pivotTouched_of_adj (g : ResGraph m n) (u v x : Fin (m + n + g.numInterior))
    (h : g.adj u x = true ∨ g.adj v x = true) : x ∈ pivotTouched g u v := by
  rw [pivotTouched, List.mem_cons, List.mem_cons, List.mem_append,
    mem_neighbourList, mem_neighbourList]
  tauto

/-- A vertex below the rewind point is untouched. -/
lemma untouched_of_lt_rewindPivot (g : ResGraph m n) (u v a : Fin (m + n + g.numInterior))
    (ha : a.val < rewindPivot g u v) : Untouched g u v a := by
  have hnot : a ∉ pivotTouched g u v ++ (pivotTouched g u v).flatMap (neighbourList g) := by
    intro hmem
    exact absurd (foldl_min_le_of_mem u.val (List.mem_map.2 ⟨a, hmem, rfl⟩)) (Nat.not_le.2 ha)
  have hT : a ∉ pivotTouched g u v := fun h => hnot (List.mem_append_left _ h)
  have hN : ∀ b ∈ pivotTouched g u v, g.adj a b = false := by
    intro b hb
    cases hadj : g.adj a b
    · rfl
    · exact absurd (List.mem_append_right _ (List.mem_flatMap.2
        ⟨b, hb, (mem_neighbourList g b a).2 (by rw [g.adj_symm]; exact hadj)⟩)) hnot
  have hnotu : a ≠ u := fun h => hT (h ▸ List.mem_cons_self)
  have hnotv : a ≠ v := fun h => hT (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨hnotu, hnotv, ?_, ?_, ?_⟩
  · cases hadj : g.adj u a
    · rfl
    · exact absurd (mem_pivotTouched_of_adj g u v a (Or.inl hadj)) hT
  · cases hadj : g.adj v a
    · rfl
    · exact absurd (mem_pivotTouched_of_adj g u v a (Or.inr hadj)) hT
  · intro b hab
    have hbT : b ∉ pivotTouched g u v := fun hb => by
      rw [hN b hb] at hab; exact Bool.false_ne_true hab
    refine ⟨fun h => hbT (h ▸ List.mem_cons_self),
      fun h => hbT (h ▸ List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_⟩
    · cases hadj : g.adj u b
      · rfl
      · exact absurd (mem_pivotTouched_of_adj g u v b (Or.inl hadj)) hbT
    · cases hadj : g.adj v b
      · rfl
      · exact absurd (mem_pivotTouched_of_adj g u v b (Or.inr hadj)) hbT

/-- The pivot leaves the row of a vertex adjacent to neither `u` nor `v`. -/
lemma pivotResidue_adj_of_far (g : ResGraph m n) (u v x : Fin (m + n + g.numInterior))
    (hxu : x ≠ u) (hxv : x ≠ v) (hu : g.adj u x = false) (hv : g.adj v x = false)
    (z : Fin (m + n + g.numInterior)) : (pivotResidue g u v).adj x z = g.adj x z := by
  show (if x = u ∨ z = u ∨ x = v ∨ z = v then false
    else if (g.adj u x = true ∨ g.adj v x = true) ∧ (g.adj u z = true ∨ g.adj v z = true)
        ∧ ((g.adj u x ≠ g.adj u z) ∨ (g.adj v x ≠ g.adj v z))
      then !g.adj x z else g.adj x z) = g.adj x z
  by_cases hz : z = u ∨ z = v
  · rw [ite_eq_left (by tauto)]
    rcases hz with rfl | rfl
    · rw [g.adj_symm, hu]
    · rw [g.adj_symm, hv]
  · rw [ite_eq_right (by tauto), ite_eq_right (fun h => h.1.elim
      (fun h1 => by rw [hu] at h1; exact Bool.false_ne_true h1)
      (fun h1 => by rw [hv] at h1; exact Bool.false_ne_true h1))]

/-- The pivot leaves the residue of a vertex not adjacent to both `u` and `v`. -/
lemma residueAt_pivotResidue_of_not_both (g : ResGraph m n)
    (u v x : Fin (m + n + g.numInterior)) (hx : ¬ (g.adj u x = true ∧ g.adj v x = true)) :
    residueAt (pivotResidue g u v) x = residueAt g x := by
  rw [residueAt, residueAt]
  split_ifs with h
  · show (if g.adj u (vertexOfInterior g ⟨x.val - (m + n), _⟩) = true ∧
      g.adj v (vertexOfInterior g ⟨x.val - (m + n), _⟩) = true then _ else _) = _
    have hv : vertexOfInterior g ⟨x.val - (m + n), by have := x.isLt; omega⟩ = x :=
      Fin.ext (by show m + n + (x.val - (m + n)) = x.val; omega)
    rw [hv, ite_eq_right hx]
  · rfl

/-- A pivot does not change whether a pair at an untouched vertex is a site. -/
lemma isPivotSiteB_pivotResidue_of_untouched (g : ResGraph m n)
    (u v a : Fin (m + n + g.numInterior)) (ha : Untouched g u v a)
    (b : Fin (m + n + g.numInterior)) :
    isPivotSiteB (pivotResidue g u v) a b = isPivotSiteB g a b := by
  obtain ⟨hau, hav, hu, hv, hnb⟩ := ha
  have hrowa : ∀ z : Fin (m + n + g.numInterior), (pivotResidue g u v).adj a z = g.adj a z :=
    pivotResidue_adj_of_far g u v a hau hav hu hv
  have hresa : residueAt (pivotResidue g u v) a = residueAt g a :=
    residueAt_pivotResidue_of_not_both g u v a
      (fun h => by rw [hu] at h; exact Bool.false_ne_true h.1)
  show (decide (m + n ≤ a.val) && decide (m + n ≤ b.val) && (pivotResidue g u v).adj a b &&
      decide (residueAt (pivotResidue g u v) a = 0) &&
      decide (residueAt (pivotResidue g u v) b = 0) &&
      (List.finRange (m + n + g.numInterior)).all
        (fun w => !(pivotResidue g u v).adj a w || decide (m + n ≤ w.val)) &&
      (List.finRange (m + n + g.numInterior)).all
        (fun w => !(pivotResidue g u v).adj b w || decide (m + n ≤ w.val))) =
    isPivotSiteB g a b
  cases hab : g.adj a b with
  | false =>
    rw [isPivotSiteB, hrowa, hab]
    simp
  | true =>
    obtain ⟨hbu, hbv, hub, hvb⟩ := hnb b hab
    have hrowb : ∀ z : Fin (m + n + g.numInterior),
        (pivotResidue g u v).adj b z = g.adj b z :=
      pivotResidue_adj_of_far g u v b hbu hbv hub hvb
    have hresb : residueAt (pivotResidue g u v) b = residueAt g b :=
      residueAt_pivotResidue_of_not_both g u v b
        (fun h => by rw [hub] at h; exact Bool.false_ne_true h.1)
    simp only [isPivotSiteB, hrowa, hrowb, hresa, hresb]

/-- A pivot does not change whether a pair at an untouched vertex is a site,
    at natural-number indices. -/
lemma pivotSiteAtNat_pivotResidue (g : ResGraph m n) (u v : Fin (m + n + g.numInterior))
    (a b : ℕ) (ha : ∀ h : a < m + n + g.numInterior, Untouched g u v ⟨a, h⟩) :
    pivotSiteAtNat (pivotResidue g u v) a b = pivotSiteAtNat g a b := by
  show (if h : a < m + n + g.numInterior ∧ b < m + n + g.numInterior then
      isPivotSiteB (pivotResidue g u v) ⟨a, h.1⟩ ⟨b, h.2⟩ else false) = _
  rw [pivotSiteAtNat]
  split_ifs with h
  · exact isPivotSiteB_pivotResidue_of_untouched g u v ⟨a, h.1⟩ (ha h.1) ⟨b, h.2⟩
  · rfl

/-- **`reducePivot`'s order on the arrays.** Fire the first site in row-major
    order, then search again from the least vertex the pivot could have
    affected. The fuel counts steps. -/
def reducePivotOrderedT : ℕ → ℕ → TabGraph m n → TabGraph m n
  | 0, _, t => t
  | k + 1, p, t =>
    match scanPivot t.toRes p with
    | none => t
    | some q =>
      reducePivotOrderedT k (rewindPivot t.toRes q.1 q.2) (pivotStepT t (q.1.val, q.2.val))

/-- **The ordered loop on the arrays is `reducePivot`.** -/
theorem toRes_reducePivotOrderedT (k : ℕ) : ∀ (p : ℕ) (t : TabGraph m n),
    NoPivotSiteBelow t.toRes p →
    (reducePivotOrderedT k p t).toRes = reducePivot k t.toRes := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p t hp
    rw [reducePivotOrderedT, reducePivot, scanPivot_eq_findPivotSite _ _ hp]
    cases hf : findPivotSite t.toRes with
    | none => rfl
    | some q =>
      obtain ⟨u, v⟩ := q
      have hsite : isPivotSiteB t.toRes u v = true := by
        rw [findPivotSite] at hf
        have h1 := List.find?_some hf
        exact h1
      have hstep : (pivotStepT t (u.val, v.val)).toRes = pivotResidue t.toRes u v := by
        rw [toRes_pivotStepT, pivotStep, dite_eq_left ⟨u.isLt, v.isLt⟩]
        simp only [Fin.eta, hsite, ite_true]
      show (reducePivotOrderedT k (rewindPivot t.toRes u v)
        (pivotStepT t (u.val, v.val))).toRes = reducePivot k (tabulate (pivotResidue t.toRes u v))
      rw [tabulate_eq, ih _ _ ?_, hstep]
      intro a b ha
      rw [hstep, pivotSiteAtNat_pivotResidue _ u v a b
        (fun h => untouched_of_lt_rewindPivot _ u v ⟨a, h⟩ ha), pivotSiteAtNat]
      split_ifs with h
      · exact isPivotSiteB_eq_false_of_lt_findPivotSite _ hf ⟨a, h.1⟩ ⟨b, h.2⟩
          (lt_of_lt_of_le ha (rewindPivot_le _ u v))
      · rfl

/-- **`reducePivot` on the arrays.** -/
def reducePivotOrdered (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  (reducePivotOrderedT k 0 g.toTab).toRes

/-- **The ordered loop is `reducePivot`.** -/
theorem reducePivotOrdered_eq (k : ℕ) (g : ResGraph m n) :
    reducePivotOrdered k g = reducePivot k g := by
  rw [reducePivotOrdered,
    toRes_reducePivotOrderedT k 0 _ (fun a b ha => absurd ha (Nat.not_lt_zero _)), toRes_toTab]

/-! ## Boundary extension on residues

Both rules require every neighbour of the vertex to be interior, so neither has a
site next to the boundary. Subdividing each boundary edge pushes the boundary out
and makes the vertices behind it eligible. The new vertices carry phase `0`,
which is residue `0`, and the subdivision costs no scalar. -/

/-- A residue graph's adjacency at natural-number indices, `false` outside the
    vertex range. -/
def sAdjNat (g : ResGraph m n) (a b : ℕ) : Bool :=
  if ha : a < m + n + g.numInterior then
    if hb : b < m + n + g.numInterior then g.adj ⟨a, ha⟩ ⟨b, hb⟩ else false
  else false

/-- The adjacency the subdivision of `{x, y}` produces, on residues. -/
def sExtendAdj (g : ResGraph m n) (x y : ℕ) (a b : ℕ) : Bool :=
  if ((a = m + n + g.numInterior ∧ b = m + n + g.numInterior + 1) ∨
        (a = m + n + g.numInterior ∧ b = x) ∨
        (a = m + n + g.numInterior + 1 ∧ b = y)) ∨
      ((b = m + n + g.numInterior ∧ a = m + n + g.numInterior + 1) ∨
        (b = m + n + g.numInterior ∧ a = x) ∨
        (b = m + n + g.numInterior + 1 ∧ a = y)) then
    true
  else if (a = x ∧ b = y) ∨ (b = x ∧ a = y) then
    false
  else
    sAdjNat g a b

/-- Subdivide the edge `{x, y}` with two fresh residue-`0` vertices. -/
def extendResidue (g : ResGraph m n) (x y : Fin (m + n + g.numInterior)) :
    ResGraph m n where
  numInterior := g.numInterior + 2
  phase := fun i => if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0
  adj := fun i j => sExtendAdj g x.val y.val i.val j.val
  adj_symm := fun i j => ZXGraph.extendAdjNat_symm g.toZXGraph x y i.val j.val
  adj_irrefl := fun i => ZXGraph.extendAdjNat_irrefl g.toZXGraph x y i.val

/-- **The residue subdivision is the rule's subdivision.** The new vertices carry
    residue `0`, which denotes phase `0`, so the graphs are equal outright. -/
theorem toZXGraph_extendResidue (g : ResGraph m n)
    (x y : Fin (m + n + g.numInterior)) :
    (extendResidue g x y).toZXGraph = g.toZXGraph.extendEdge x y := by
  show (⟨g.numInterior + 2,
      fun i => phaseOfResidue (if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0),
      _, _, _⟩ : ZXGraph m n)
    = ⟨g.numInterior + 2,
      fun i => if h : i.val < g.numInterior then g.toZXGraph.phase ⟨i.val, h⟩ else 0, _, _, _⟩
  congr 1
  funext i
  split_ifs with h
  · rfl
  · rfl

/-- Subdivide an edge given by natural-number indices, when it is one. -/
def extendResidueNat (g : ResGraph m n) (a b : ℕ) : ResGraph m n :=
  if h : a < m + n + g.numInterior ∧ b < m + n + g.numInterior then
    if g.adj ⟨a, h.1⟩ ⟨b, h.2⟩ = true then extendResidue g ⟨a, h.1⟩ ⟨b, h.2⟩ else g
  else g

theorem graphDenote_extendResidueNat (g : ResGraph m n) (a b : ℕ) :
    graphDenote (extendResidueNat g a b).toZXGraph = graphDenote g.toZXGraph := by
  rw [extendResidueNat]
  split_ifs with h hadj
  · rw [toZXGraph_extendResidue]
    exact ZXGraph.graphDenote_extendEdge g.toZXGraph ⟨a, h.1⟩ ⟨b, h.2⟩ hadj
  · rfl
  · rfl

/-- Subdivide each edge of a list in turn. -/
def insulateResidue (g : ResGraph m n) : List (ℕ × ℕ) → ResGraph m n
  | [] => g
  | p :: rest => insulateResidue (extendResidueNat g p.1 p.2) rest

/-- **Subdivision costs no scalar**, so a reduction that runs it first reports
    the scalar of the rewrites alone. -/
theorem graphDenote_insulateResidue (g : ResGraph m n) (l : List (ℕ × ℕ)) :
    graphDenote (insulateResidue g l).toZXGraph = graphDenote g.toZXGraph := by
  induction l generalizing g with
  | nil => rfl
  | cons p rest ih => rw [insulateResidue, ih, graphDenote_extendResidueNat]

/-- Every edge with a boundary endpoint. -/
def boundaryEdges (g : ResGraph m n) : List (ℕ × ℕ) :=
  (List.range (m + n)).flatMap fun a =>
    (List.range (m + n + g.numInterior)).filterMap fun b =>
      if sAdjNat g a b = true then some (a, b) else none

/-- **Extend the boundary, then run both rules**, each in `reduce`'s and
    `reducePivot`'s site order on the arrays. The fuel counts steps of each
    rule. -/
def reduceFull (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  reducePivotOrdered k (reduceOrdered k (insulateResidue g (boundaryEdges g)))

/-- **The combined reduction is the one-site loops in sequence.** -/
theorem reduceFull_eq (k : ℕ) (g : ResGraph m n) :
    reduceFull k g =
      reducePivot k (tabulate (reduce k (tabulate (insulateResidue g (boundaryEdges g))))) := by
  rw [reduceFull, reducePivotOrdered_eq, reduceOrdered_eq, tabulate_eq, tabulate_eq]

/-- **The combined reduction preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reduceFull (k : ℕ) (g : ResGraph m n) :
    ZXGraph.GraphEquiv (graphDenote (reduceFull k g).toZXGraph)
      (graphDenote g.toZXGraph) := by
  rw [reduceFull_eq, tabulate_eq, tabulate_eq]
  refine ZXGraph.GraphEquiv.trans (ZXGraph.GraphEquiv.trans
    (graphEquiv_reducePivot k _) (graphEquiv_reduce k _)) ?_
  rw [graphDenote_insulateResidue]

end CatCrypt.Quantum.ZXGraph
