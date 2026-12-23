/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXIdFuseRes

/-!
# Reduction on adjacency lists

`reduceFusedBatch` keeps the graph as a `V × V` table: every rewrite rebuilds
the table's outer array, and every search for the next site tests vertices
against whole rows. `SpGraph` keeps one neighbour list per vertex instead, so a
site test reads the lists of the vertices it names, and a rewrite rewrites the
lists of the vertices it touches and nothing else. A worklist of candidate
vertices replaces the search: after a rewrite, only the vertices whose list or
residue it changed can have become sites, and those are the ones it queues.

Each rewrite on the lists is the residue rewrite (`lcResidueShift`,
`pivotResidue`, `idFuseResidue`) on the graph the lists describe, applied at a
site of that graph; soundness and the T-count bound are those of the residue
rules.

## Main definitions

* `SpGraph` — a residue graph as neighbour lists; `SpGraph.toRes` is the graph
  they describe and `ResGraph.toSp` builds the lists of a residue graph.
* `lcStepS`, `pivotStepS`, `fuseStepS` — one rewrite of each rule at a vertex,
  when its local site test passes.
* `lcLoopS`, `pivotLoopS`, `fuseLoopS` — each rule run over a worklist.
* `roundS`, `roundsS` — the three loops in sequence, repeated until a round
  changes nothing.
* `extendS`, `insulateS` — boundary-edge subdivision on the lists.
* `reduceSparse` — boundary extension, then rounds of the three worklist loops
  in the order `reduceFusedBatch` runs the rules.

## Main results

* `toRes_toSp` — building the lists changes nothing.
* `graphEquiv_lcStepS`, `graphEquiv_pivotStepS`, `graphEquiv_fuseStepS` — a
  rewrite preserves the denotation up to a nonzero scalar.
* `toRes_insulateS` — subdivision on the lists is `insulateResidue`.
* `graphEquiv_reduceSparse` — so does the whole reduction.
* `tCount_reduceSparse_le` — the reduction does not raise the T-count.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-! ## Arrays written at a list of indices -/

lemma size_foldl_setIfInBounds {α : Type} (l : List (ℕ × α)) (arr : Array α) :
    (l.foldl (fun r p => r.setIfInBounds p.1 p.2) arr).size = arr.size := by
  induction l generalizing arr with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

lemma getD_setIfInBounds {α : Type} (arr : Array α) (k : ℕ) (v : α) (i : ℕ) (d : α) :
    (arr.setIfInBounds k v).getD i d = if i = k ∧ k < arr.size then v else arr.getD i d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hk : k = i
  · subst hk
    by_cases hs : k < arr.size
    · simp [hs]
    · simp [hs]
  · simp [hk, Ne.symm hk]

/-- Writing a list of entries, each the value a fixed function gives at its
    index, reads as that function on the indices written and as the old array
    elsewhere. -/
lemma getD_foldl_setIfInBounds {α : Type} (f : ℕ → α) (l : List (ℕ × α))
    (hl : ∀ p ∈ l, p.2 = f p.1) (arr : Array α) (i : ℕ) (d : α) :
    (l.foldl (fun r p => r.setIfInBounds p.1 p.2) arr).getD i d =
      if i < arr.size ∧ ∃ p ∈ l, p.1 = i then f i else arr.getD i d := by
  induction l generalizing arr with
  | nil => simp
  | cons p l ih =>
    rw [List.foldl_cons, ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)),
      Array.size_setIfInBounds, getD_setIfInBounds]
    have hp := hl p List.mem_cons_self
    by_cases hi : i < arr.size
    · by_cases hpi : p.1 = i
      · subst hpi
        simp [hi, hp]
      · simp only [hi, true_and, List.mem_cons, exists_eq_or_imp, hpi, false_or]
        split_ifs <;> first | rfl | (exfalso; omega)
    · have hsz : arr.getD i d = d := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hi)]
      simp only [hi, false_and, ite_false]
      split_ifs with h
      · exact absurd (h.1 ▸ h.2) hi
      · rfl

/-- Two residue graphs on the same interior count are equal when their phases
    and adjacencies are. -/
lemma ResGraph.mk_eq_mk {N : ℕ} {p p' : Fin N → Fin 8}
    {a a' : Fin (m + n + N) → Fin (m + n + N) → Bool}
    {hs : ∀ i j, a i j = a j i} {hi : ∀ i, a i i = false}
    {hs' : ∀ i j, a' i j = a' j i} {hi' : ∀ i, a' i i = false}
    (hp : p = p') (ha : a = a') :
    (ResGraph.mk N p a hs hi : ResGraph m n) = ResGraph.mk N p' a' hs' hi' := by
  subst hp; subst ha; rfl

/-! ## Neighbour lists -/

/-- A residue graph whose adjacency is a list of neighbours per vertex. -/
structure SpGraph (m n : ℕ) where
  /-- Number of interior vertices. -/
  numInterior : ℕ
  /-- The residue of each interior vertex's phase, by interior index. -/
  phases : Array (Fin 8)
  /-- The neighbours of each vertex. -/
  rows : Array (List ℕ)
  /-- One residue per interior vertex. -/
  phases_size : phases.size = numInterior
  /-- One list per vertex. -/
  rows_size : rows.size = m + n + numInterior
  /-- The lists describe a symmetric relation. -/
  symm : ∀ i j : ℕ, j ∈ rows.getD i [] ↔ i ∈ rows.getD j []
  /-- No vertex lists itself. -/
  irrefl : ∀ i : ℕ, i ∉ rows.getD i []

namespace SpGraph

/-- The neighbours of `i`, empty out of range. -/
def nbrs (t : SpGraph m n) (i : ℕ) : List ℕ := t.rows.getD i []

/-- The residue of the vertex `v`, `0` on the boundary and out of range. -/
def resAt (t : SpGraph m n) (v : ℕ) : Fin 8 := t.phases.getD (v - (m + n)) 0

lemma nbrs_eq_nil_of_le (t : SpGraph m n) {i : ℕ} (hi : m + n + t.numInterior ≤ i) :
    t.nbrs i = [] := by
  rw [nbrs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (t.rows_size ▸ hi)]
  rfl

/-- A listed neighbour is a vertex. -/
lemma lt_of_mem (t : SpGraph m n) {i j : ℕ} (h : j ∈ t.nbrs i) :
    j < m + n + t.numInterior := by
  by_contra hj
  have := (t.symm i j).1 h
  rw [← nbrs, t.nbrs_eq_nil_of_le (Nat.le_of_not_lt hj)] at this
  exact List.not_mem_nil this

/-- The residue graph the lists describe. -/
def toRes (t : SpGraph m n) : ResGraph m n where
  numInterior := t.numInterior
  phase := fun i => t.phases.getD i.val 0
  adj := fun i j => decide (j.val ∈ t.nbrs i.val)
  adj_symm := fun i j => decide_eq_decide.2 (t.symm i.val j.val)
  adj_irrefl := fun i => decide_eq_false (t.irrefl i.val)

@[simp] lemma toRes_numInterior (t : SpGraph m n) : t.toRes.numInterior = t.numInterior := rfl

lemma toRes_adj (t : SpGraph m n) (i j : Fin (m + n + t.numInterior)) :
    t.toRes.adj i j = decide (j.val ∈ t.nbrs i.val) := rfl

lemma residueAt_toRes (t : SpGraph m n) (v : Fin (m + n + t.numInterior))
    (hv : m + n ≤ v.val) : residueAt t.toRes v = t.resAt v.val := by
  unfold residueAt
  rw [dite_eq_left hv]
  rfl

end SpGraph

/-- The neighbour lists of a residue graph, by vertex. -/
def ResGraph.spRows (g : ResGraph m n) : Array (List ℕ) :=
  Array.ofFn fun i =>
    ((List.finRange (m + n + g.numInterior)).filter (fun j => g.adj i j)).map Fin.val

lemma ResGraph.mem_spRows (g : ResGraph m n) (i j : ℕ) :
    j ∈ g.spRows.getD i [] ↔ ∃ (hi : i < m + n + g.numInterior)
      (hj : j < m + n + g.numInterior), g.adj ⟨i, hi⟩ ⟨j, hj⟩ = true := by
  simp only [spRows, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases hi : i < m + n + g.numInterior
  · simp only [hi, dite_eq_left, Option.getD_some, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and, exists_true_left]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.isLt, hx⟩
    · rintro ⟨hj, h⟩; exact ⟨⟨j, hj⟩, h, rfl⟩
  · simp [hi]

/-- The neighbour lists of a residue graph. -/
def ResGraph.toSp (g : ResGraph m n) : SpGraph m n where
  numInterior := g.numInterior
  phases := Array.ofFn g.phase
  rows := g.spRows
  phases_size := Array.size_ofFn
  rows_size := Array.size_ofFn
  symm := by
    intro i j
    rw [g.mem_spRows, g.mem_spRows]
    exact ⟨fun ⟨hi, hj, h⟩ => ⟨hj, hi, (g.adj_symm _ _).trans h⟩,
      fun ⟨hj, hi, h⟩ => ⟨hi, hj, (g.adj_symm _ _).trans h⟩⟩
  irrefl := by
    intro i
    rw [g.mem_spRows]
    rintro ⟨hi, hj, h⟩
    exact Bool.false_ne_true ((g.adj_irrefl ⟨i, hi⟩).symm.trans h)

/-- **Building the lists changes nothing.** -/
theorem toRes_toSp (g : ResGraph m n) : g.toSp.toRes = g := by
  obtain ⟨N, ph, adj, hs, hi⟩ := g
  show ResGraph.mk N _ _ _ _ = _
  congr 1
  · funext i; exact getD_ofFn ph i 0
  · funext i j
    have key := (ResGraph.mk (m := m) (n := n) N ph adj hs hi).mem_spRows i.val j.val
    show decide (j.val ∈ (ResGraph.mk (m := m) (n := n) N ph adj hs hi).spRows.getD i.val []) =
      adj i j
    rw [Bool.eq_iff_iff, decide_eq_true_iff, key]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i.isLt, j.isLt, h⟩⟩

/-! ## Local complementation -/

namespace SpGraph

lemma mem_nbrs_comm (t : SpGraph m n) (i j : ℕ) : j ∈ t.nbrs i ↔ i ∈ t.nbrs j := t.symm i j

lemma not_mem_nbrs_self (t : SpGraph m n) (i : ℕ) : i ∉ t.nbrs i := t.irrefl i

/-- The list of `a`, a neighbour of `u`, after local complementation at `u`: its
    edges to the other neighbours of `u` toggled and its edge to `u` dropped. -/
def lcRow (t : SpGraph m n) (u a : ℕ) : List ℕ :=
  (t.nbrs a).filter (fun j => decide (j ≠ u ∧ j ∉ t.nbrs u)) ++
    (t.nbrs u).filter (fun j => decide (j ≠ a ∧ j ∉ t.nbrs a))

lemma mem_lcRow (t : SpGraph m n) (u a j : ℕ) :
    j ∈ t.lcRow u a ↔
      j ≠ u ∧ (if j ∈ t.nbrs u ∧ a ≠ j then j ∉ t.nbrs a else j ∈ t.nbrs a) := by
  simp only [lcRow, List.mem_append, List.mem_filter, decide_eq_true_eq]
  have hu := t.not_mem_nbrs_self u
  have ha := t.not_mem_nbrs_self a
  by_cases hj : j ∈ t.nbrs u
  · have hju : j ≠ u := fun h => hu (h ▸ hj)
    by_cases haj : a = j
    · subst haj; simp [ha]
    · simp only [hj, hju, haj, Ne.symm haj, not_true_eq_false, and_false, false_or, true_and,
        ne_eq, not_false_eq_true, and_self, ite_true]
  · simp only [hj, false_and, ite_false, or_false, not_false_eq_true, and_true]
    exact and_comm

/-- The lists after local complementation at `u`. -/
def lcRows (t : SpGraph m n) (u : ℕ) : Array (List ℕ) :=
  (((t.nbrs u).map fun a => (a, t.lcRow u a)).foldl
    (fun r p => r.setIfInBounds p.1 p.2) t.rows).setIfInBounds u []

lemma mem_lcRows (t : SpGraph m n) (u i j : ℕ) :
    j ∈ (t.lcRows u).getD i [] ↔ i ≠ u ∧ j ≠ u ∧
      (if i ∈ t.nbrs u ∧ j ∈ t.nbrs u ∧ i ≠ j then j ∉ t.nbrs i else j ∈ t.nbrs i) := by
  rw [lcRows, getD_setIfInBounds, size_foldl_setIfInBounds,
    getD_foldl_setIfInBounds (fun a => t.lcRow u a) _ (by simp)]
  by_cases hiu : i = u
  · subst hiu
    by_cases hs : i < t.rows.size
    · simp [hs]
    · rw [ite_eq_right (fun h => hs h.2), ite_eq_right (fun h => hs h.1)]
      have : t.rows.getD i [] = [] := t.nbrs_eq_nil_of_le (t.rows_size ▸ Nat.le_of_not_lt hs)
      simp [this]
  · rw [ite_eq_right (fun h => hiu h.1)]
    by_cases hi : i ∈ t.nbrs u
    · have hlt : i < t.rows.size := t.rows_size ▸ t.lt_of_mem hi
      rw [ite_eq_left ⟨hlt, by simpa using hi⟩, mem_lcRow]
      simp only [hi, true_and, ne_eq, hiu, not_false_eq_true]
    · rw [ite_eq_right (fun h => hi (by simpa using h.2))]
      simp only [hi, false_and, ite_false, ne_eq, hiu, not_false_eq_true, true_and]
      constructor
      · intro hj
        refine ⟨fun hju => hi ?_, hj⟩
        exact (t.mem_nbrs_comm i u).1 (hju ▸ hj)
      · exact fun h => h.2

/-- The residues with each interior vertex of `l` shifted by `d`. -/
def shiftPhases (t : SpGraph m n) (l : List ℕ) (d : Fin 8) : Array (Fin 8) :=
  (l.filterMap fun a =>
      if m + n ≤ a then some (a - (m + n), t.phases.getD (a - (m + n)) 0 + d) else none).foldl
    (fun r p => r.setIfInBounds p.1 p.2) t.phases

lemma size_shiftPhases (t : SpGraph m n) (l : List ℕ) (d : Fin 8) :
    (t.shiftPhases l d).size = t.numInterior := by
  rw [shiftPhases, size_foldl_setIfInBounds, t.phases_size]

lemma getD_shiftPhases (t : SpGraph m n) (l : List ℕ) (d : Fin 8) {i : ℕ}
    (hi : i < t.numInterior) :
    (t.shiftPhases l d).getD i 0 =
      if m + n + i ∈ l then t.phases.getD i 0 + d else t.phases.getD i 0 := by
  rw [shiftPhases, getD_foldl_setIfInBounds (fun k => t.phases.getD k 0 + d)]
  · have hex : (i < t.phases.size ∧ ∃ p ∈ l.filterMap (fun a =>
        if m + n ≤ a then some (a - (m + n), t.phases.getD (a - (m + n)) 0 + d) else none),
        p.1 = i) ↔ m + n + i ∈ l := by
      simp only [List.mem_filterMap, t.phases_size, hi, true_and]
      constructor
      · rintro ⟨p, ⟨a, ha, hap⟩, rfl⟩
        split_ifs at hap with hmn
        cases hap
        simpa [Nat.add_sub_cancel' hmn] using ha
      · intro h
        exact ⟨_, ⟨m + n + i, h, by rw [ite_eq_left (Nat.le_add_right _ _)]⟩, by simp⟩
    by_cases h : m + n + i ∈ l
    · rw [ite_eq_left (hex.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hex.1 h')), ite_eq_right h]
  · intro p hp
    simp only [List.mem_filterMap] at hp
    obtain ⟨a, -, hap⟩ := hp
    split_ifs at hap
    cases hap
    rfl

/-- Local complementation at `u` with residue shift `d`, on the lists. -/
def lcApplyS (t : SpGraph m n) (u : ℕ) (d : Fin 8) : SpGraph m n where
  numInterior := t.numInterior
  phases := t.shiftPhases (t.nbrs u) d
  rows := t.lcRows u
  phases_size := t.size_shiftPhases _ d
  rows_size := by rw [lcRows, Array.size_setIfInBounds, size_foldl_setIfInBounds, t.rows_size]
  symm := fun i j => by
    rw [mem_lcRows, mem_lcRows]
    have := t.mem_nbrs_comm i j
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h2, h1, ?_⟩ <;>
      split_ifs at h3 ⊢ <;> tauto
  irrefl := fun i => by
    rw [mem_lcRows]
    have := t.not_mem_nbrs_self i
    rintro ⟨-, -, h⟩
    split_ifs at h with hc
    · exact hc.2.2 rfl
    · exact this h

/-- **The list step is the residue step.** -/
theorem toRes_lcApplyS (t : SpGraph m n) (u : ℕ) (hu : u < m + n + t.numInterior)
    (d : Fin 8) : (t.lcApplyS u d).toRes = lcResidueShift t.toRes ⟨u, hu⟩ d := by
  show ResGraph.mk t.numInterior _ _ _ _ = ResGraph.mk t.numInterior _ _ _ _
  congr 1
  · funext (i : Fin t.numInterior)
    show (t.shiftPhases (t.nbrs u) d).getD i.val 0 =
      if decide (m + n + i.val ∈ t.nbrs u) = true then t.phases.getD i.val 0 + d
      else t.phases.getD i.val 0
    rw [getD_shiftPhases t _ d i.isLt]
    simp only [decide_eq_true_eq]
  · funext (i : Fin (m + n + t.numInterior)) (j : Fin (m + n + t.numInterior))
    show decide (j.val ∈ (t.lcRows u).getD i.val []) =
      if i = ⟨u, hu⟩ ∨ j = ⟨u, hu⟩ then false
      else if decide (i.val ∈ t.nbrs u) = true ∧ decide (j.val ∈ t.nbrs u) = true ∧ i ≠ j
        then !decide (j.val ∈ t.nbrs i.val) else decide (j.val ∈ t.nbrs i.val)
    have hij : i ≠ j ↔ i.val ≠ j.val := Fin.val_ne_iff.symm
    simp only [Fin.ext_iff, hij, decide_eq_true_eq]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_lcRows]
    split_ifs with h1 h2 <;> simp_all <;> tauto

/-- A test over all vertices of `x`'s neighbours is a test over `x`'s list. -/
lemma all_finRange_toRes (t : SpGraph m n) (x : Fin (m + n + t.numInterior)) (p : ℕ → Bool) :
    (List.finRange (m + n + t.numInterior)).all (fun w => !t.toRes.adj x w || p w.val) =
      (t.nbrs x.val).all p := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h w hw
    have := h ⟨w, t.lt_of_mem hw⟩ (List.mem_finRange _)
    simpa [toRes_adj, hw] using this
  · intro h w _
    by_cases hw : w.val ∈ t.nbrs x.val
    · simp [toRes_adj, hw, h w.val hw]
    · simp [toRes_adj, hw]

/-- Whether `x` has a neighbour is whether its list is nonempty. -/
lemma any_finRange_toRes (t : SpGraph m n) (x : Fin (m + n + t.numInterior)) :
    (List.finRange (m + n + t.numInterior)).any (fun w => t.toRes.adj x w) =
      !(t.nbrs x.val).isEmpty := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [toRes_adj, decide_eq_true_eq, List.mem_finRange, true_and, Bool.not_eq_true',
    List.isEmpty_eq_false_iff_exists_mem]
  exact ⟨fun ⟨w, hw⟩ => ⟨w.val, hw⟩, fun ⟨w, hw⟩ => ⟨⟨w, t.lt_of_mem hw⟩, hw⟩⟩

/-- The local-complementation site test, reading only `u`'s list. -/
def lcSiteS (t : SpGraph m n) (u : ℕ) : Bool :=
  decide (m + n ≤ u) && (t.nbrs u).all (fun w => decide (m + n ≤ w)) &&
    !(t.nbrs u).isEmpty && (decide (t.resAt u = 2) || decide (t.resAt u = 6))

/-- **The list test is the site test.** -/
theorem isLCSiteB_toRes (t : SpGraph m n) (u : Fin (m + n + t.numInterior)) :
    isLCSiteB t.toRes u = t.lcSiteS u.val := by
  show (decide (m + n ≤ u.val) &&
      (List.finRange (m + n + t.numInterior)).all
        (fun w => !t.toRes.adj u w || decide (m + n ≤ w.val)) &&
      (List.finRange (m + n + t.numInterior)).any (fun w => t.toRes.adj u w) &&
      (decide (residueAt t.toRes u = 2) || decide (residueAt t.toRes u = 6))) = _
  rw [lcSiteS, all_finRange_toRes t u (fun w => decide (m + n ≤ w)), any_finRange_toRes t u]
  by_cases hu : m + n ≤ u.val
  · rw [residueAt_toRes t u hu]
  · simp [hu]

/-- Local complementation at `u` when its list test passes. -/
def lcStepS (t : SpGraph m n) (u : ℕ) : SpGraph m n :=
  if t.lcSiteS u then t.lcApplyS u (if t.resAt u = 2 then 6 else 2) else t

lemma lcSiteS_lt (t : SpGraph m n) {u : ℕ} (h : t.lcSiteS u = true) :
    u < m + n + t.numInterior := by
  by_contra hu
  rw [lcSiteS, t.nbrs_eq_nil_of_le (Nat.le_of_not_lt hu)] at h
  simp at h

/-- **The list step is `lcStep`.** -/
theorem toRes_lcStepS (t : SpGraph m n) (u : ℕ) : (t.lcStepS u).toRes = lcStep t.toRes u := by
  rw [lcStepS, lcStep]
  by_cases hs : t.lcSiteS u = true
  · have hu := t.lcSiteS_lt hs
    have hb : isLCSiteB t.toRes ⟨u, hu⟩ = true := (isLCSiteB_toRes t ⟨u, hu⟩).trans hs
    have hm : m + n ≤ u := by
      simp only [lcSiteS, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1.1.1
    have hr : residueAt t.toRes (⟨u, hu⟩ : Fin (m + n + t.toRes.numInterior)) = t.resAt u :=
      residueAt_toRes t ⟨u, hu⟩ hm
    rw [ite_eq_left hs, dite_eq_left (show u < m + n + t.toRes.numInterior from hu), ite_eq_left hb, stepAt, hr]
    split_ifs with hr
    · exact toRes_lcApplyS t u hu 6
    · exact toRes_lcApplyS t u hu 2
  · rw [ite_eq_right hs]
    split_ifs with hu hb
    · exact absurd ((isLCSiteB_toRes t ⟨u, hu⟩).symm.trans hb) hs
    · rfl
    · rfl

/-! ## The pivot -/

/-- Whether the pivot at `u, v` toggles the pair `a, j`: both lie in
    `N(u) ∪ N(v)` and they differ in their adjacency to `u` or to `v`. -/
def pivTog (t : SpGraph m n) (u v a j : ℕ) : Bool :=
  (decide (a ∈ t.nbrs u) || decide (a ∈ t.nbrs v)) &&
    (decide (j ∈ t.nbrs u) || decide (j ∈ t.nbrs v)) &&
    (decide (a ∈ t.nbrs u) != decide (j ∈ t.nbrs u) ||
      decide (a ∈ t.nbrs v) != decide (j ∈ t.nbrs v))

lemma pivTog_comm (t : SpGraph m n) (u v a j : ℕ) : t.pivTog u v a j = t.pivTog u v j a := by
  simp only [pivTog]
  cases decide (a ∈ t.nbrs u) <;> cases decide (a ∈ t.nbrs v) <;>
    cases decide (j ∈ t.nbrs u) <;> cases decide (j ∈ t.nbrs v) <;> rfl

lemma pivTog_eq_false (t : SpGraph m n) (u v a j : ℕ) (ha : a ∉ t.nbrs u)
    (hb : a ∉ t.nbrs v) : t.pivTog u v a j = false := by
  simp [pivTog, ha, hb]

/-- The vertices adjacent to `u` or to `v`. -/
def pivCands (t : SpGraph m n) (u v : ℕ) : List ℕ :=
  t.nbrs u ++ (t.nbrs v).filter (fun j => decide (j ∉ t.nbrs u))

lemma mem_pivCands (t : SpGraph m n) (u v j : ℕ) :
    j ∈ t.pivCands u v ↔ j ∈ t.nbrs u ∨ j ∈ t.nbrs v := by
  simp only [pivCands, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

/-- The list of `a` after the pivot at `u, v`. -/
def pivotRow (t : SpGraph m n) (u v a : ℕ) : List ℕ :=
  (t.nbrs a).filter (fun j => decide (j ≠ u ∧ j ≠ v) && !t.pivTog u v a j) ++
    (t.pivCands u v).filter
      (fun j => decide (j ≠ u ∧ j ≠ v) && t.pivTog u v a j && decide (j ∉ t.nbrs a))

lemma mem_pivotRow (t : SpGraph m n) (u v a j : ℕ) :
    j ∈ t.pivotRow u v a ↔ j ≠ u ∧ j ≠ v ∧
      (if t.pivTog u v a j = true then j ∉ t.nbrs a else j ∈ t.nbrs a) := by
  simp only [pivotRow, List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', mem_pivCands]
  have hc : t.pivTog u v a j = true → j ∈ t.nbrs u ∨ j ∈ t.nbrs v := by
    intro h
    simp only [pivTog, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.1.2
  by_cases hp : t.pivTog u v a j = true
  · have := hc hp
    simp only [hp, ite_true, Bool.true_eq_false, and_false, false_or, and_true]
    tauto
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ite_false, and_true, and_false]
    tauto

/-- The lists after the pivot at `u, v`. -/
def pivotRows (t : SpGraph m n) (u v : ℕ) : Array (List ℕ) :=
  (((((t.pivCands u v).filter fun a => decide (a ≠ u ∧ a ≠ v)).map
      fun a => (a, t.pivotRow u v a)).foldl
    (fun r p => r.setIfInBounds p.1 p.2) t.rows).setIfInBounds u []).setIfInBounds v []

lemma mem_pivotRows (t : SpGraph m n) (u v i j : ℕ) :
    j ∈ (t.pivotRows u v).getD i [] ↔ i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v ∧
      (if t.pivTog u v i j = true then j ∉ t.nbrs i else j ∈ t.nbrs i) := by
  have hnil : ∀ k, ¬ k < t.rows.size → t.rows.getD k [] = [] := fun k hk =>
    t.nbrs_eq_nil_of_le (t.rows_size ▸ Nat.le_of_not_lt hk)
  rw [pivotRows, getD_setIfInBounds, Array.size_setIfInBounds, getD_setIfInBounds,
    size_foldl_setIfInBounds,
    getD_foldl_setIfInBounds (fun a => t.pivotRow u v a) _ (by
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨a, -, rfl⟩ := hp
      rfl)]
  have hmem : (∃ p ∈ ((t.pivCands u v).filter fun a => decide (a ≠ u ∧ a ≠ v)).map
      (fun a => (a, t.pivotRow u v a)), p.1 = i) ↔
      ((i ∈ t.nbrs u ∨ i ∈ t.nbrs v) ∧ i ≠ u ∧ i ≠ v) := by
    simp only [List.mem_map, List.mem_filter, mem_pivCands, decide_eq_true_eq]
    constructor
    · rintro ⟨p, ⟨a, ha, hpa⟩, hpi⟩
      have hai : a = i := by rw [← hpi, ← hpa]
      exact hai ▸ ha
    · intro h; exact ⟨_, ⟨i, h, rfl⟩, rfl⟩
  simp only [hmem]
  by_cases hiv : i = v
  · subst hiv
    by_cases hs : i < t.rows.size
    · simp [hs]
    · rw [hnil i hs]
      split_ifs <;> simp_all
  · rw [ite_eq_right (fun h => hiv h.1)]
    by_cases hiu : i = u
    · subst hiu
      by_cases hs : i < t.rows.size
      · simp [hs]
      · rw [hnil i hs]
        split_ifs <;> simp_all
    · rw [ite_eq_right (fun h => hiu h.1)]
      by_cases hi : i ∈ t.nbrs u ∨ i ∈ t.nbrs v
      · have hlt : i < t.rows.size := t.rows_size ▸ (hi.elim t.lt_of_mem t.lt_of_mem)
        rw [ite_eq_left ⟨hlt, hi, hiu, hiv⟩, mem_pivotRow]
        simp [hiu, hiv]
      · rw [ite_eq_right (fun h => hi h.2.1)]
        have hn := not_or.1 hi
        rw [t.pivTog_eq_false u v i j hn.1 hn.2]
        simp only [hiu, hiv, Bool.false_eq_true, ite_false, ne_eq, not_false_eq_true, true_and]
        constructor
        · intro hj
          refine ⟨fun h => hn.1 ?_, fun h => hn.2 ?_, hj⟩
          · exact (t.mem_nbrs_comm i u).1 (h ▸ hj)
          · exact (t.mem_nbrs_comm i v).1 (h ▸ hj)
        · exact fun h => h.2.2

/-- The pivot at `u, v`, on the lists: rows of `u`, `v` cleared, the cross edges
    between their neighbourhoods toggled, `4` added to the common neighbours. -/
def pivotApplyS (t : SpGraph m n) (u v : ℕ) : SpGraph m n where
  numInterior := t.numInterior
  phases := t.shiftPhases ((t.nbrs u).filter fun a => decide (a ∈ t.nbrs v)) 4
  rows := t.pivotRows u v
  phases_size := t.size_shiftPhases _ 4
  rows_size := by
    rw [pivotRows, Array.size_setIfInBounds, Array.size_setIfInBounds,
      size_foldl_setIfInBounds, t.rows_size]
  symm := fun i j => by
    rw [mem_pivotRows, mem_pivotRows, t.pivTog_comm u v j i]
    have := t.mem_nbrs_comm i j
    constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> refine ⟨h3, h4, h1, h2, ?_⟩ <;>
      split_ifs at h5 ⊢ <;> tauto
  irrefl := fun i => by
    rw [mem_pivotRows]
    have := t.not_mem_nbrs_self i
    rintro ⟨-, -, -, -, h⟩
    have ht : t.pivTog u v i i = false := by
      simp [pivTog]
    rw [ht] at h
    exact this (by simpa using h)

/-- **The list pivot is the residue pivot.** -/
theorem toRes_pivotApplyS (t : SpGraph m n) (u v : ℕ) (hu : u < m + n + t.numInterior)
    (hv : v < m + n + t.numInterior) :
    (t.pivotApplyS u v).toRes = pivotResidue t.toRes ⟨u, hu⟩ ⟨v, hv⟩ := by
  refine ResGraph.mk_eq_mk (N := t.numInterior) ?_ ?_
  · funext (i : Fin t.numInterior)
    show (t.shiftPhases ((t.nbrs u).filter fun a => decide (a ∈ t.nbrs v)) 4).getD i.val 0 =
      if decide (m + n + i.val ∈ t.nbrs u) = true ∧ decide (m + n + i.val ∈ t.nbrs v) = true
      then t.phases.getD i.val 0 + 4 else t.phases.getD i.val 0
    rw [getD_shiftPhases t _ 4 i.isLt]
    simp only [List.mem_filter, decide_eq_true_eq]
  · funext (i : Fin (m + n + t.numInterior)) (j : Fin (m + n + t.numInterior))
    unfold SpGraph.nbrs pivotApplyS
    dsimp only
    show _ = if i = ⟨u, hu⟩ ∨ j = ⟨u, hu⟩ ∨ i = ⟨v, hv⟩ ∨ j = ⟨v, hv⟩ then false
      else if (decide (i.val ∈ t.nbrs u) = true ∨ decide (i.val ∈ t.nbrs v) = true) ∧
          (decide (j.val ∈ t.nbrs u) = true ∨ decide (j.val ∈ t.nbrs v) = true) ∧
          (decide (i.val ∈ t.nbrs u) ≠ decide (j.val ∈ t.nbrs u) ∨
            decide (i.val ∈ t.nbrs v) ≠ decide (j.val ∈ t.nbrs v))
        then !decide (j.val ∈ t.nbrs i.val) else decide (j.val ∈ t.nbrs i.val)
    have key : (t.pivTog u v i.val j.val = true) ↔
        ((decide (i.val ∈ t.nbrs u) = true ∨ decide (i.val ∈ t.nbrs v) = true) ∧
          (decide (j.val ∈ t.nbrs u) = true ∨ decide (j.val ∈ t.nbrs v) = true) ∧
          (decide (i.val ∈ t.nbrs u) ≠ decide (j.val ∈ t.nbrs u) ∨
            decide (i.val ∈ t.nbrs v) ≠ decide (j.val ∈ t.nbrs v))) := by
      simp only [pivTog, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, and_assoc]
    simp only [Fin.ext_iff, ← key]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_pivotRows]
    by_cases h1 : i.val = u ∨ j.val = u ∨ i.val = v ∨ j.val = v
    · rw [ite_eq_left h1]
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨a, b, c, d, -⟩
      rcases h1 with h | h | h | h <;> contradiction
    · rw [ite_eq_right h1]
      obtain ⟨a, b, c, d⟩ : i.val ≠ u ∧ j.val ≠ u ∧ i.val ≠ v ∧ j.val ≠ v := by tauto
      simp only [a, b, c, d, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp

/-- The pivot site test, reading only the lists of `u` and `v`. -/
def pivotSiteS (t : SpGraph m n) (u v : ℕ) : Bool :=
  decide (m + n ≤ u) && decide (m + n ≤ v) && decide (v ∈ t.nbrs u) &&
    decide (t.resAt u = 0) && decide (t.resAt v = 0) &&
    (t.nbrs u).all (fun w => decide (m + n ≤ w)) && (t.nbrs v).all (fun w => decide (m + n ≤ w))

/-- **The list test is the pivot site test.** -/
theorem isPivotSiteB_toRes (t : SpGraph m n) (u v : Fin (m + n + t.numInterior)) :
    isPivotSiteB t.toRes u v = t.pivotSiteS u.val v.val := by
  show (decide (m + n ≤ u.val) && decide (m + n ≤ v.val) && decide (v.val ∈ t.nbrs u.val) &&
      decide (residueAt t.toRes u = 0) && decide (residueAt t.toRes v = 0) &&
      (List.finRange (m + n + t.numInterior)).all
        (fun w => !t.toRes.adj u w || decide (m + n ≤ w.val)) &&
      (List.finRange (m + n + t.numInterior)).all
        (fun w => !t.toRes.adj v w || decide (m + n ≤ w.val))) = _
  rw [pivotSiteS, all_finRange_toRes t u (fun w => decide (m + n ≤ w)),
    all_finRange_toRes t v (fun w => decide (m + n ≤ w))]
  by_cases hu : m + n ≤ u.val
  · by_cases hv : m + n ≤ v.val
    · rw [residueAt_toRes t u hu, residueAt_toRes t v hv]
    · simp [hv]
  · simp [hu]

lemma pivotSiteS_lt (t : SpGraph m n) {u v : ℕ} (h : t.pivotSiteS u v = true) :
    u < m + n + t.numInterior ∧ v < m + n + t.numInterior := by
  simp only [pivotSiteS, Bool.and_eq_true, decide_eq_true_eq] at h
  have hvu := h.1.1.1.1.2
  exact ⟨t.lt_of_mem ((t.mem_nbrs_comm u v).1 hvu), t.lt_of_mem hvu⟩

/-- The pivot at `p` when its list test passes. -/
def pivotStepS (t : SpGraph m n) (p : ℕ × ℕ) : SpGraph m n :=
  if t.pivotSiteS p.1 p.2 then t.pivotApplyS p.1 p.2 else t

/-- **The list step is `pivotStep`.** -/
theorem toRes_pivotStepS (t : SpGraph m n) (p : ℕ × ℕ) :
    (t.pivotStepS p).toRes = pivotStep t.toRes p := by
  rw [pivotStepS, pivotStep]
  by_cases hs : t.pivotSiteS p.1 p.2 = true
  · obtain ⟨hu, hv⟩ := t.pivotSiteS_lt hs
    have hb : isPivotSiteB t.toRes ⟨p.1, hu⟩ ⟨p.2, hv⟩ = true :=
      (isPivotSiteB_toRes t ⟨p.1, hu⟩ ⟨p.2, hv⟩).trans hs
    rw [ite_eq_left hs, dite_eq_left (show p.1 < m + n + t.toRes.numInterior ∧
      p.2 < m + n + t.toRes.numInterior from ⟨hu, hv⟩), ite_eq_left hb]
    exact toRes_pivotApplyS t p.1 p.2 hu hv
  · rw [ite_eq_right hs]
    split_ifs with h hb
    · exact absurd ((isPivotSiteB_toRes t ⟨p.1, h.1⟩ ⟨p.2, h.2⟩).symm.trans hb) hs
    · rfl
    · rfl

/-! ## Identity removal -/

/-- The identity site at `u`: `u` interior with residue `0` and exactly two
    neighbours `a ≠ w`, both interior. -/
def fuseSiteS (t : SpGraph m n) (u : ℕ) : Option (ℕ × ℕ) :=
  if m + n ≤ u ∧ t.resAt u = 0 then
    match t.nbrs u with
    | [a, w] => if m + n ≤ a ∧ m + n ≤ w ∧ a ≠ w then some (a, w) else none
    | _ => none
  else none

/-- What the identity site test returns is a site. -/
theorem fuseSiteS_spec (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteS u = some (a, w)) :
    m + n ≤ u ∧ t.resAt u = 0 ∧ m + n ≤ a ∧ m + n ≤ w ∧ a ≠ w ∧
      (∀ z, z ∈ t.nbrs u ↔ z = a ∨ z = w) := by
  rw [fuseSiteS] at h
  split_ifs at h with hc
  split at h
  · next x y hl =>
    split_ifs at h with hxy
    cases h
    refine ⟨hc.1, hc.2, hxy.1, hxy.2.1, hxy.2.2, fun z => ?_⟩
    rw [hl]
    simp
  · cases h

/-- The vertices a site names are vertices, and pairwise distinct. -/
theorem fuseSiteS_lt (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteS u = some (a, w)) :
    u < m + n + t.numInterior ∧ a < m + n + t.numInterior ∧ w < m + n + t.numInterior ∧
      a ≠ u ∧ w ≠ u := by
  obtain ⟨-, -, -, -, -, hN⟩ := t.fuseSiteS_spec h
  have ha := (hN a).2 (Or.inl rfl)
  have hw := (hN w).2 (Or.inr rfl)
  exact ⟨t.lt_of_mem ((t.mem_nbrs_comm u a).1 ha), t.lt_of_mem ha, t.lt_of_mem hw,
    fun h => t.not_mem_nbrs_self u (h ▸ ha), fun h => t.not_mem_nbrs_self u (h ▸ hw)⟩

/-- The list of the surviving vertex `a`: the symmetric difference of the lists
    of `a` and `w`, without `u`, `w` and `a`. -/
def fuseRowA (t : SpGraph m n) (u a w : ℕ) : List ℕ :=
  (t.nbrs a).filter (fun j => decide (j ≠ u ∧ j ≠ w ∧ j ≠ a ∧ j ∉ t.nbrs w)) ++
    (t.nbrs w).filter (fun j => decide (j ≠ u ∧ j ≠ w ∧ j ≠ a ∧ j ∉ t.nbrs a))

/-- The list of a neighbour `x` of `a` or `w`: its edges to `u` and `w` dropped
    and its edge to `a` set to whether `x` was adjacent to exactly one of them. -/
def fuseRowX (t : SpGraph m n) (u a w x : ℕ) : List ℕ :=
  (t.nbrs x).filter (fun j => decide (j ≠ u ∧ j ≠ w ∧ j ≠ a)) ++
    (if (decide (x ∈ t.nbrs a) ^^ decide (x ∈ t.nbrs w)) then [a] else [])

/-- The vertices adjacent to `a` or `w`, other than `u`, `a`, `w`. -/
def fuseCands (t : SpGraph m n) (u a w : ℕ) : List ℕ :=
  (t.nbrs a ++ (t.nbrs w).filter (fun j => decide (j ∉ t.nbrs a))).filter
    (fun x => decide (x ≠ u ∧ x ≠ a ∧ x ≠ w))

lemma mem_fuseCands (t : SpGraph m n) (u a w x : ℕ) :
    x ∈ t.fuseCands u a w ↔ (x ∈ t.nbrs a ∨ x ∈ t.nbrs w) ∧ x ≠ u ∧ x ≠ a ∧ x ≠ w := by
  simp only [fuseCands, List.mem_filter, List.mem_append, decide_eq_true_eq]
  tauto

/-- The lists after removing the identity at `u` between `a` and `w`. -/
def fuseRows (t : SpGraph m n) (u a w : ℕ) : Array (List ℕ) :=
  (((((t.fuseCands u a w).map fun x => (x, t.fuseRowX u a w x)).foldl
    (fun r p => r.setIfInBounds p.1 p.2) t.rows).setIfInBounds a
      (t.fuseRowA u a w)).setIfInBounds u []).setIfInBounds w []

/-- The adjacency `fuseRows` describes. -/
def FuseAdj (t : SpGraph m n) (u a w i j : ℕ) : Prop :=
  i ≠ u ∧ i ≠ w ∧ j ≠ u ∧ j ≠ w ∧ i ≠ j ∧
    (if i = a then (decide (j ∈ t.nbrs a) ^^ decide (j ∈ t.nbrs w)) = true
     else if j = a then (decide (i ∈ t.nbrs a) ^^ decide (i ∈ t.nbrs w)) = true
     else j ∈ t.nbrs i)

lemma mem_fuseRows (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteS u = some (a, w))
    (i j : ℕ) : j ∈ (t.fuseRows u a w).getD i [] ↔ t.FuseAdj u a w i j := by
  obtain ⟨-, -, -, -, haw, hN⟩ := t.fuseSiteS_spec h
  obtain ⟨hu, ha, hw, hau, hwu⟩ := t.fuseSiteS_lt h
  have hsz := t.rows_size
  rw [fuseRows, getD_setIfInBounds, Array.size_setIfInBounds, getD_setIfInBounds,
    Array.size_setIfInBounds, getD_setIfInBounds, size_foldl_setIfInBounds,
    getD_foldl_setIfInBounds (fun x => t.fuseRowX u a w x) _ (by
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨x, -, rfl⟩ := hp
      rfl)]
  have hmem : (∃ p ∈ (t.fuseCands u a w).map (fun x => (x, t.fuseRowX u a w x)), p.1 = i) ↔
      i ∈ t.fuseCands u a w := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨p, ⟨x, hx, hpx⟩, hpi⟩
      have hxi : x = i := by rw [← hpi, ← hpx]
      exact hxi ▸ hx
    · intro hx; exact ⟨(i, t.fuseRowX u a w i), ⟨i, hx, rfl⟩, rfl⟩
  simp only [hmem, mem_fuseCands]
  unfold FuseAdj
  by_cases hiw : i = w
  · subst hiw; simp [hsz, hw]
  · rw [ite_eq_right (fun h' => hiw h'.1)]
    by_cases hiu : i = u
    · subst hiu; simp [hsz, hu]
    · rw [ite_eq_right (fun h' => hiu h'.1)]
      by_cases hia : i = a
      · subst hia
        rw [ite_eq_left ⟨rfl, hsz ▸ ha⟩]
        simp only [fuseRowA, List.mem_append, List.mem_filter, decide_eq_true_eq, ite_true,
          ne_eq, hiu, hiw, not_false_eq_true, true_and]
        have := t.not_mem_nbrs_self i
        by_cases h1 : j ∈ t.nbrs i <;> by_cases h2 : j ∈ t.nbrs w <;> simp [h1, h2] <;> tauto
      · rw [ite_eq_right (fun h' => hia h'.1)]
        by_cases hc : (i ∈ t.nbrs a ∨ i ∈ t.nbrs w)
        · rw [ite_eq_left ⟨hsz ▸ (hc.elim t.lt_of_mem t.lt_of_mem), hc, hiu, hia, hiw⟩]
          simp only [fuseRowX, List.mem_append, List.mem_filter, decide_eq_true_eq,
            ne_eq, hiu, hiw, hia, not_false_eq_true, true_and, ite_false,
            t.mem_nbrs_comm a i, t.mem_nbrs_comm w i]
          have := t.not_mem_nbrs_self i
          by_cases hja : j = a
          · rw [hja]
            split_ifs with hx <;> simp_all
          · have key : (j ∈ t.nbrs i ∧ ¬j = u ∧ ¬j = w) ↔
                (¬j = u ∧ ¬j = w ∧ ¬i = j ∧ j ∈ t.nbrs i) :=
              ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, fun h' => this (h' ▸ h1), h1⟩,
                fun ⟨h2, h3, _, h1⟩ => ⟨h1, h2, h3⟩⟩
            split_ifs with hx <;> simpa [hja] using key
        · rw [ite_eq_right (fun h' => hc h'.2.1)]
          simp only [ne_eq, hiu, hiw, hia, not_false_eq_true, true_and, ite_false]
          have hia' : i ∉ t.nbrs a := fun h' => hc (Or.inl h')
          have hiw' : i ∉ t.nbrs w := fun h' => hc (Or.inr h')
          constructor
          · intro hj
            refine ⟨?_, ?_, fun h' => t.not_mem_nbrs_self i (h' ▸ hj), ?_⟩
            · rintro rfl
              have := (hN i).1 ((t.mem_nbrs_comm i j).1 hj)
              tauto
            · rintro rfl
              exact hiw' ((t.mem_nbrs_comm i j).1 hj)
            · split_ifs with hja
              · subst hja; exact absurd ((t.mem_nbrs_comm i j).1 hj) hia'
              · exact hj
          · rintro ⟨-, -, -, h'⟩
            split_ifs at h' with hja
            · simp [hia', hiw'] at h'
            · exact h'

lemma fuseAdj_comm (t : SpGraph m n) (u a w i j : ℕ) :
    t.FuseAdj u a w i j ↔ t.FuseAdj u a w j i := by
  unfold FuseAdj
  have hs := t.mem_nbrs_comm i j
  by_cases hia : i = a
  · subst hia
    by_cases hja : j = i
    · subst hja; simp
    · simp only [ite_true, hja, ite_false]
      tauto
  · by_cases hja : j = a
    · subst hja; simp only [hia, ite_false, ite_true]; tauto
    · simp only [hia, hja, ite_false]; tauto

/-- The residues after removing the identity at `u`: `a` carries the sum of the
    residues of `a` and `w`, plus `4` when they were adjacent; `u` and `w`
    carry `0`. -/
def fusePhases (t : SpGraph m n) (u a w : ℕ) : Array (Fin 8) :=
  ((t.phases.setIfInBounds (a - (m + n))
      (t.resAt a + t.resAt w + (if w ∈ t.nbrs a then 4 else 0))).setIfInBounds
    (u - (m + n)) 0).setIfInBounds (w - (m + n)) 0

lemma getD_fusePhases (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteS u = some (a, w))
    {i : ℕ} (hi : i < t.numInterior) :
    (t.fusePhases u a w).getD i 0 =
      if m + n + i = a then t.resAt a + t.resAt w + (if w ∈ t.nbrs a then 4 else 0)
      else if m + n + i = u ∨ m + n + i = w then 0 else t.phases.getD i 0 := by
  obtain ⟨hmu, -, hma, hmw, haw, -⟩ := t.fuseSiteS_spec h
  obtain ⟨hu, ha, hw, hau, hwu⟩ := t.fuseSiteS_lt h
  have hsz := t.phases_size
  rw [fusePhases, getD_setIfInBounds, Array.size_setIfInBounds, getD_setIfInBounds,
    Array.size_setIfInBounds, getD_setIfInBounds]
  by_cases h1 : m + n + i = a
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : m + n + i = w
    · rw [ite_eq_left (by omega), ite_eq_left (Or.inr h2)]
    · by_cases h3 : m + n + i = u
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (Or.inl h3)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]

/-- Identity removal at `u` between `a` and `w`, on the lists. -/
def fuseApplyS (t : SpGraph m n) (u a w : ℕ) (h : t.fuseSiteS u = some (a, w)) :
    SpGraph m n where
  numInterior := t.numInterior
  phases := t.fusePhases u a w
  rows := t.fuseRows u a w
  phases_size := by
    rw [fusePhases, Array.size_setIfInBounds, Array.size_setIfInBounds,
      Array.size_setIfInBounds, t.phases_size]
  rows_size := by
    rw [fuseRows, Array.size_setIfInBounds, Array.size_setIfInBounds,
      Array.size_setIfInBounds, size_foldl_setIfInBounds, t.rows_size]
  symm := fun i j => by
    rw [t.mem_fuseRows h, t.mem_fuseRows h]
    exact t.fuseAdj_comm u a w i j
  irrefl := fun i => by
    rw [t.mem_fuseRows h]
    exact fun hh => hh.2.2.2.2.1 rfl

lemma nbrs_fuseApplyS (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteS u = some (a, w))
    (i : ℕ) : (t.fuseApplyS u a w h).nbrs i = (t.fuseRows u a w).getD i [] := by
  unfold SpGraph.nbrs fuseApplyS
  dsimp only

/-- **The list step is the residue step.** -/
theorem toRes_fuseApplyS (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteS u = some (a, w)) :
    (t.fuseApplyS u a w h).toRes =
      idFuseResidue t.toRes ⟨u, (t.fuseSiteS_lt h).1⟩ ⟨a, (t.fuseSiteS_lt h).2.1⟩
        ⟨w, (t.fuseSiteS_lt h).2.2.1⟩ := by
  obtain ⟨-, -, hma, hmw, -, -⟩ := t.fuseSiteS_spec h
  have hra : residueAt t.toRes (⟨a, (t.fuseSiteS_lt h).2.1⟩ : Fin (m + n + t.toRes.numInterior))
      = t.resAt a := residueAt_toRes t _ hma
  have hrw : residueAt t.toRes (⟨w, (t.fuseSiteS_lt h).2.2.1⟩ :
      Fin (m + n + t.toRes.numInterior)) = t.resAt w := residueAt_toRes t _ hmw
  refine ResGraph.mk_eq_mk (N := t.numInterior) ?_ ?_
  · funext (i : Fin t.numInterior)
    show (t.fusePhases u a w).getD i.val 0 =
      if m + n + i.val = a then
        residueAt t.toRes (⟨a, (t.fuseSiteS_lt h).2.1⟩ : Fin (m + n + t.toRes.numInterior)) +
          residueAt t.toRes (⟨w, (t.fuseSiteS_lt h).2.2.1⟩ : Fin (m + n + t.toRes.numInterior)) +
          (if decide (w ∈ t.nbrs a) = true then 4 else 0)
      else if m + n + i.val = u ∨ m + n + i.val = w then 0 else t.phases.getD i.val 0
    rw [getD_fusePhases t h i.isLt, hra, hrw]
    simp only [decide_eq_true_eq]
  · funext (i : Fin (m + n + t.numInterior)) (j : Fin (m + n + t.numInterior))
    simp only [nbrs_fuseApplyS]
    obtain ⟨hu, ha, hw, -, -⟩ := t.fuseSiteS_lt h
    show _ = if i = ⟨u, hu⟩ ∨ j = ⟨u, hu⟩ ∨ i = ⟨w, hw⟩ ∨ j = ⟨w, hw⟩ ∨ i = j then false
      else if i = ⟨a, ha⟩ then (decide (j.val ∈ t.nbrs a) ^^ decide (j.val ∈ t.nbrs w))
      else if j = ⟨a, ha⟩ then (decide (i.val ∈ t.nbrs a) ^^ decide (i.val ∈ t.nbrs w))
      else decide (j.val ∈ t.nbrs i.val)
    simp only [Fin.ext_iff]
    refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ?_)
    rw [t.mem_fuseRows h]
    unfold FuseAdj
    by_cases h1 : i.val = u ∨ j.val = u ∨ i.val = w ∨ j.val = w ∨ i.val = j.val
    · rw [ite_eq_left h1]
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨h2, h3, h4, h5, h6, -⟩
      rcases h1 with h' | h' | h' | h' | h' <;> contradiction
    · rw [ite_eq_right h1]
      obtain ⟨h2, h3, h4, h5, h6⟩ :
          i.val ≠ u ∧ j.val ≠ u ∧ i.val ≠ w ∧ j.val ≠ w ∧ i.val ≠ j.val := by tauto
      simp only [h2, h3, h4, h5, h6, ne_eq, not_false_eq_true, true_and]
      split_ifs <;> simp

/-- Identity removal at `u` when its list test finds a site. -/
def fuseStepS (t : SpGraph m n) (u : ℕ) : SpGraph m n :=
  match h : t.fuseSiteS u with
  | some (a, w) => t.fuseApplyS u a w h
  | none => t

/-- **An identity removal preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_fuseStepS (t : SpGraph m n) (u : ℕ) :
    GraphEquiv (graphDenote (t.fuseStepS u).toRes.toZXGraph) (graphDenote t.toRes.toZXGraph) := by
  unfold fuseStepS
  split
  · next a w h =>
    obtain ⟨hmu, hpu, hma, hmw, haw, hN⟩ := t.fuseSiteS_spec h
    obtain ⟨hu, ha, hw, hau, hwu⟩ := t.fuseSiteS_lt h
    rw [toRes_fuseApplyS t h]
    refine graphEquiv_idFuseResidue t.toRes _ _ _ hma hmw hmu ?_
      (fun h' => hau (congrArg Fin.val h')) (fun h' => hwu (congrArg Fin.val h'))
      (fun h' => haw (congrArg Fin.val h')) ?_
    · exact (residueAt_toRes t ⟨u, hu⟩ hmu).trans hpu
    · intro z
      show decide (z.val ∈ t.nbrs u) = true ↔ _
      rw [decide_eq_true_iff, hN, Fin.ext_iff, Fin.ext_iff]
  · exact GraphEquiv.refl _

/-- **An identity removal does not raise the T-count.** -/
theorem tCount_fuseStepS_le (t : SpGraph m n) (u : ℕ) :
    tCount (t.fuseStepS u).toRes ≤ tCount t.toRes := by
  unfold fuseStepS
  split
  · next a w h =>
    obtain ⟨hmu, hpu, hma, hmw, haw, -⟩ := t.fuseSiteS_spec h
    rw [toRes_fuseApplyS t h]
    refine tCount_idFuseResidue_le t.toRes _ _ _ hmu ?_ hma hmw
      (fun h' => haw (congrArg Fin.val h'))
    exact (residueAt_toRes t ⟨u, (t.fuseSiteS_lt h).1⟩ hmu).trans hpu
  · exact le_rfl

/-! ## The worklist loops

Each loop pops a vertex, tests it with the rule's list test, and on a hit
rewrites and queues the vertices whose list or residue the rewrite changed.
Only those can have become sites, so the queue holds every candidate. The fuel
counts vertices popped. -/

/-- Local complementation over a worklist. -/
def lcLoopS : ℕ → SpGraph m n → List ℕ → SpGraph m n
  | 0, t, _ => t
  | _ + 1, t, [] => t
  | k + 1, t, u :: rest =>
    if t.lcSiteS u then lcLoopS k (t.lcStepS u) (t.nbrs u ++ rest) else lcLoopS k t rest

/-- The pivot over a worklist: a popped vertex is paired with the first
    neighbour the pivot test accepts. -/
def pivotLoopS : ℕ → SpGraph m n → List ℕ → SpGraph m n
  | 0, t, _ => t
  | _ + 1, t, [] => t
  | k + 1, t, u :: rest =>
    match (t.nbrs u).find? (fun v => t.pivotSiteS u v) with
    | some v => pivotLoopS k (t.pivotStepS (u, v)) (t.pivCands u v ++ rest)
    | none => pivotLoopS k t rest

/-- Identity removal over a worklist. -/
def fuseLoopS : ℕ → SpGraph m n → List ℕ → SpGraph m n
  | 0, t, _ => t
  | _ + 1, t, [] => t
  | k + 1, t, u :: rest =>
    match t.fuseSiteS u with
    | some (a, w) => fuseLoopS k (t.fuseStepS u) (a :: t.nbrs a ++ t.nbrs w ++ rest)
    | none => fuseLoopS k t rest

/-- **Local complementation over a worklist is a sequence of `lcStep`s**, and so
    preserves the denotation up to a nonzero scalar. -/
theorem graphEquiv_lcLoopS (k : ℕ) (t : SpGraph m n) (l : List ℕ) :
    GraphEquiv (graphDenote (lcLoopS k t l).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction k generalizing t l with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    cases l with
    | nil => exact GraphEquiv.refl _
    | cons u rest =>
      rw [lcLoopS]
      split_ifs
      · refine GraphEquiv.trans (ih _ _) ?_
        rw [toRes_lcStepS]
        exact graphEquiv_lcStep _ u
      · exact ih _ _

theorem tCount_lcLoopS (k : ℕ) (t : SpGraph m n) (l : List ℕ) :
    tCount (lcLoopS k t l).toRes = tCount t.toRes := by
  induction k generalizing t l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons u rest =>
      rw [lcLoopS]
      split_ifs
      · rw [ih, toRes_lcStepS, tCount_lcStep]
      · exact ih _ _

/-- **The pivot over a worklist preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_pivotLoopS (k : ℕ) (t : SpGraph m n) (l : List ℕ) :
    GraphEquiv (graphDenote (pivotLoopS k t l).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction k generalizing t l with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    cases l with
    | nil => exact GraphEquiv.refl _
    | cons u rest =>
      rw [pivotLoopS]
      split
      · refine GraphEquiv.trans (ih _ _) ?_
        rw [toRes_pivotStepS]
        exact graphEquiv_pivotStep _ _
      · exact ih _ _

theorem tCount_pivotLoopS (k : ℕ) (t : SpGraph m n) (l : List ℕ) :
    tCount (pivotLoopS k t l).toRes = tCount t.toRes := by
  induction k generalizing t l with
  | zero => rfl
  | succ k ih =>
    cases l with
    | nil => rfl
    | cons u rest =>
      rw [pivotLoopS]
      split
      · rw [ih, toRes_pivotStepS, tCount_pivotStep]
      · exact ih _ _

/-- **Identity removal over a worklist preserves the denotation up to a
    nonzero scalar.** -/
theorem graphEquiv_fuseLoopS (k : ℕ) (t : SpGraph m n) (l : List ℕ) :
    GraphEquiv (graphDenote (fuseLoopS k t l).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction k generalizing t l with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    cases l with
    | nil => exact GraphEquiv.refl _
    | cons u rest =>
      rw [fuseLoopS]
      split
      · exact GraphEquiv.trans (ih _ _) (graphEquiv_fuseStepS t u)
      · exact ih _ _

theorem tCount_fuseLoopS_le (k : ℕ) (t : SpGraph m n) (l : List ℕ) :
    tCount (fuseLoopS k t l).toRes ≤ tCount t.toRes := by
  induction k generalizing t l with
  | zero => exact le_rfl
  | succ k ih =>
    cases l with
    | nil => exact le_rfl
    | cons u rest =>
      rw [fuseLoopS]
      split
      · exact (ih _ _).trans (tCount_fuseStepS_le t u)
      · exact ih _ _

/-! ## Rounds

A round runs the three worklist loops once, each over all vertices. A rewrite of
one rule can create a site of another rule at a vertex that rule's loop has
already passed, so rounds repeat until a round leaves the lists and the residues
unchanged, or the round fuel runs out. -/

/-- One round: local complementation, the pivot and identity removal, each over
    a worklist of all vertices. Each loop may pop `k` times the vertex count plus
    one. -/
def roundS (k : ℕ) (t : SpGraph m n) : SpGraph m n :=
  let vs := List.range (m + n + t.numInterior)
  let f := k * (m + n + t.numInterior + 1)
  fuseLoopS f (pivotLoopS f (lcLoopS f t vs) vs) vs

/-- Rounds until one leaves the lists and the residues unchanged, at most `r`
    of them. -/
def roundsS (k : ℕ) : ℕ → SpGraph m n → SpGraph m n
  | 0, t => t
  | r + 1, t =>
    let t' := t.roundS k
    if t'.rows == t.rows && t'.phases == t.phases then t' else roundsS k r t'

/-- **A round preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_roundS (k : ℕ) (t : SpGraph m n) :
    GraphEquiv (graphDenote (t.roundS k).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  refine GraphEquiv.trans (graphEquiv_fuseLoopS _ _ _) ?_
  refine GraphEquiv.trans (graphEquiv_pivotLoopS _ _ _) ?_
  exact graphEquiv_lcLoopS _ _ _

theorem tCount_roundS_le (k : ℕ) (t : SpGraph m n) :
    tCount (t.roundS k).toRes ≤ tCount t.toRes := by
  refine (tCount_fuseLoopS_le _ _ _).trans (le_of_eq ?_)
  rw [tCount_pivotLoopS, tCount_lcLoopS]

/-- **Repeated rounds preserve the denotation up to a nonzero scalar.** -/
theorem graphEquiv_roundsS (k r : ℕ) (t : SpGraph m n) :
    GraphEquiv (graphDenote (roundsS k r t).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction r generalizing t with
  | zero => exact GraphEquiv.refl _
  | succ r ih =>
    rw [roundsS]
    dsimp only
    split
    · exact graphEquiv_roundS k t
    · exact GraphEquiv.trans (ih _) (graphEquiv_roundS k t)

theorem tCount_roundsS_le (k r : ℕ) (t : SpGraph m n) :
    tCount (roundsS k r t).toRes ≤ tCount t.toRes := by
  induction r generalizing t with
  | zero => exact le_rfl
  | succ r ih =>
    rw [roundsS]
    dsimp only
    split
    · exact tCount_roundS_le k t
    · exact (ih _).trans (tCount_roundS_le k t)

/-! ## Boundary extension on the lists

Subdividing an edge `{x, y}` rewrites the lists of `x` and `y` and appends the
lists of the two fresh vertices, so extending the boundary costs the degrees of
the endpoints per edge. -/

/-- The adjacency at natural-number indices of the graph the lists describe is
    membership in the lists. -/
lemma sAdjNat_toRes (t : SpGraph m n) (a b : ℕ) :
    sAdjNat t.toRes a b = decide (b ∈ t.nbrs a) := by
  unfold sAdjNat
  split_ifs with ha hb
  · rfl
  · exact (decide_eq_false fun h => hb (t.lt_of_mem h)).symm
  · exact (decide_eq_false fun h => ha (t.lt_of_mem ((t.mem_nbrs_comm a b).1 h))).symm

/-- The lists after subdividing the edge `{x, y}`, where `V` is the vertex
    count: `x` lists `V` in place of `y`, `y` lists `V + 1` in place of `x`, and
    the fresh vertices `V` and `V + 1` list each other and `x`, `y`
    respectively. -/
def extendRows (t : SpGraph m n) (x y : ℕ) : Array (List ℕ) :=
  (((t.rows.setIfInBounds x ((m + n + t.numInterior) :: (t.nbrs x).filter (· != y))).setIfInBounds
      y ((m + n + t.numInterior + 1) :: (t.nbrs y).filter (· != x))).push
      [m + n + t.numInterior + 1, x]).push [m + n + t.numInterior, y]

lemma size_extendRows (t : SpGraph m n) (x y : ℕ) :
    (t.extendRows x y).size = m + n + (t.numInterior + 2) := by
  simp only [extendRows, Array.size_push, Array.size_setIfInBounds, t.rows_size]
  omega

lemma getD_extendRows (t : SpGraph m n) {x y : ℕ} (hx : x < m + n + t.numInterior)
    (hy : y < m + n + t.numInterior) (hxy : x ≠ y) (i : ℕ) :
    (t.extendRows x y).getD i [] =
      if i = x then (m + n + t.numInterior) :: (t.nbrs x).filter (· != y)
      else if i = y then (m + n + t.numInterior + 1) :: (t.nbrs y).filter (· != x)
      else if i = m + n + t.numInterior then [m + n + t.numInterior + 1, x]
      else if i = m + n + t.numInterior + 1 then [m + n + t.numInterior, y]
      else t.nbrs i := by
  simp only [extendRows, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push,
    Array.size_setIfInBounds, Array.getElem?_setIfInBounds, t.rows_size, nbrs]
  split_ifs <;> first | rfl | omega

/-- Membership in the subdivided lists is the subdivided adjacency. -/
lemma adj_extendRows (t : SpGraph m n) {x y : ℕ} (h : y ∈ t.nbrs x) (i j : ℕ) :
    decide (j ∈ (t.extendRows x y).getD i []) = sExtendAdj t.toRes x y i j := by
  have hx : x < m + n + t.numInterior := t.lt_of_mem ((t.mem_nbrs_comm x y).1 h)
  have hy : y < m + n + t.numInterior := t.lt_of_mem h
  have hxy : x ≠ y := fun e => t.not_mem_nbrs_self x (e ▸ h)
  have hV := t.nbrs_eq_nil_of_le (le_refl (m + n + t.numInterior))
  have hV1 := t.nbrs_eq_nil_of_le (Nat.le_succ (m + n + t.numInterior))
  rw [t.getD_extendRows hx hy hxy, sExtendAdj, sAdjNat_toRes, toRes_numInterior]
  split_ifs <;> simp_all <;> omega

/-- Subdivide the edge `{x, y}` of the lists, which must be an edge, with two
    fresh residue-`0` vertices. -/
def extendApplyS (t : SpGraph m n) (x y : ℕ) (h : y ∈ t.nbrs x) : SpGraph m n where
  numInterior := t.numInterior + 2
  phases := (t.phases.push 0).push 0
  rows := t.extendRows x y
  phases_size := by simp only [Array.size_push, t.phases_size]
  rows_size := t.size_extendRows x y
  symm := fun i j => by
    have hs : sExtendAdj t.toRes x y i j = sExtendAdj t.toRes x y j i :=
      ZXGraph.extendAdjNat_symm t.toRes.toZXGraph ⟨x, t.lt_of_mem ((t.mem_nbrs_comm x y).1 h)⟩
        ⟨y, t.lt_of_mem h⟩ i j
    have h1 := t.adj_extendRows h i j
    rw [hs, ← t.adj_extendRows h j i] at h1
    exact decide_eq_decide.1 h1
  irrefl := fun i hm => by
    have hi : sExtendAdj t.toRes x y i i = false :=
      ZXGraph.extendAdjNat_irrefl t.toRes.toZXGraph ⟨x, t.lt_of_mem ((t.mem_nbrs_comm x y).1 h)⟩
        ⟨y, t.lt_of_mem h⟩ i
    have h1 := t.adj_extendRows h i i
    rw [hi, decide_eq_false_iff_not] at h1
    exact h1 hm

/-- Subdivide the edge `{x, y}` of the lists when it is one. -/
def extendS (t : SpGraph m n) (x y : ℕ) : SpGraph m n :=
  if h : y ∈ t.nbrs x then t.extendApplyS x y h else t

/-- **The list subdivision is the residue subdivision.** -/
theorem toRes_extendS (t : SpGraph m n) (x y : ℕ) :
    (t.extendS x y).toRes = extendResidueNat t.toRes x y := by
  unfold extendS extendResidueNat
  by_cases h : y ∈ t.nbrs x
  · have hx : x < m + n + t.numInterior := t.lt_of_mem ((t.mem_nbrs_comm x y).1 h)
    have hy : y < m + n + t.numInterior := t.lt_of_mem h
    rw [dite_eq_left h, dite_eq_left (show x < m + n + t.toRes.numInterior ∧
      y < m + n + t.toRes.numInterior from ⟨hx, hy⟩),
      ite_eq_left (show t.toRes.adj ⟨x, hx⟩ ⟨y, hy⟩ = true from decide_eq_true h)]
    show ResGraph.mk (t.numInterior + 2) _ _ _ _ = ResGraph.mk (t.numInterior + 2) _ _ _ _
    apply ResGraph.mk_eq_mk
    · funext i
      show ((t.phases.push 0).push 0).getD i.val 0 = _
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push,
        t.phases_size, toRes_numInterior]
      split_ifs <;> first | rfl | omega | simp_all [SpGraph.toRes]
    · funext i j
      exact t.adj_extendRows h i j
  · rw [dite_eq_right h]
    split_ifs with hb ha
    · exact absurd (of_decide_eq_true ha) h
    · rfl
    · rfl

/-- Subdivide each edge of a list in turn. -/
def insulateS (t : SpGraph m n) : List (ℕ × ℕ) → SpGraph m n
  | [] => t
  | p :: rest => (t.extendS p.1 p.2).insulateS rest

/-- **Extending the boundary on the lists is extending it on the residue
    graph.** -/
theorem toRes_insulateS (t : SpGraph m n) (l : List (ℕ × ℕ)) :
    (t.insulateS l).toRes = insulateResidue t.toRes l := by
  induction l generalizing t with
  | nil => rfl
  | cons p rest ih => rw [insulateS, insulateResidue, ih, toRes_extendS]

end SpGraph

/-! ## The reduction -/

/-- **Extend the boundary, then run rounds of local complementation, the pivot
    and identity removal until a round changes nothing**, each rule over a
    worklist of all vertices in the order `reduceFusedBatch` runs the rules.
    Each loop may pop `k` times the vertex count plus one, at most the vertex
    count plus one rounds run, and the result is returned as a table. -/
def reduceSparse (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  let t := g.toSp.insulateS (boundaryEdges g)
  tabulate (SpGraph.roundsS k (m + n + t.numInterior + 1) t).toRes

/-- **The reduction preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reduceSparse (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceSparse k g).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [reduceSparse, tabulate_eq]
  refine GraphEquiv.trans (SpGraph.graphEquiv_roundsS _ _ _) ?_
  rw [SpGraph.toRes_insulateS, toRes_toSp, graphDenote_insulateResidue]

/-- **The reduction does not raise the T-count.** -/
theorem tCount_reduceSparse_le (k : ℕ) (g : ResGraph m n) :
    tCount (reduceSparse k g) ≤ tCount g := by
  rw [reduceSparse, tCount_tabulate]
  refine (SpGraph.tCount_roundsS_le _ _ _).trans (le_of_eq ?_)
  rw [SpGraph.toRes_insulateS, toRes_toSp, tCount_insulateResidue]

end CatCrypt.Quantum.ZXGraph
