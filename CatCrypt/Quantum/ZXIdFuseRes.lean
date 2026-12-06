/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXIdFuse
public import CatCrypt.Quantum.ZXPivotResidue
public import CatCrypt.Quantum.ZXTCount

/-!
# Identity removal on residues

`idFuse` states the rule over real phases, where the site test is equality of
reals and so undecidable. On residues the same rule computes: the removed
vertex's residue is `0`, and the phase the survivor carries is the sum of two
residues rather than a sum of reals, plus `4` (the residue of `π`) when the two
fused vertices were adjacent, since fusing across an edge cancels the edge and
adds `π`. The two descriptions differ by a multiple of `2π`, which
`graphDenote` does not see.

## Main definitions

* `idFuseResidue` — the rule on residues.
* `findFuseSite` — the search for a vertex it applies at.
* `reduceFuse` — fire it until no site is left.
* `findFuseSites` — a set of sites no two of which share a vertex.
* `idFuseBatch` — fire the rule at each of a list of vertices in one pass.
* `reduceFuseBatch` — fire a whole pass at a time, tabulating once per pass.

## Main results

* `graphEquiv_idFuseResidue` — the rule preserves the denotation up to a
  nonzero scalar.
* `graphEquiv_reduceFuse` — and so does the loop.
* `graphEquiv_idFuseBatch` — and so does a pass.
* `graphEquiv_reduceFuseBatch` — and so does the batched loop.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-! ## The rule -/

/-- The adjacency after the fusion, on residues: the same formula `fusedAdj`
    uses. -/
def fusedAdjR (g : ResGraph m n) (u a w : Fin (m + n + g.numInterior)) :
    Fin (m + n + g.numInterior) → Fin (m + n + g.numInterior) → Bool :=
  fun i j =>
    if i = u ∨ j = u ∨ i = w ∨ j = w ∨ i = j then false
    else if i = a then xor (g.adj a j) (g.adj w j)
    else if j = a then xor (g.adj a i) (g.adj w i)
    else g.adj i j

lemma fusedAdjR_symm (g : ResGraph m n) (u a w i j : Fin (m + n + g.numInterior)) :
    fusedAdjR g u a w i j = fusedAdjR g u a w j i := by
  simp only [fusedAdjR]
  by_cases h1 : i = u ∨ j = u ∨ i = w ∨ j = w ∨ i = j
  · rw [ite_eq_left h1, ite_eq_left (by tauto : j = u ∨ i = u ∨ j = w ∨ i = w ∨ j = i)]
  · have h2 : ¬(j = u ∨ i = u ∨ j = w ∨ i = w ∨ j = i) := by
      intro h; exact h1 (by tauto)
    have hij : i ≠ j := fun h => h1 (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hia : i = a
    · rw [ite_eq_left hia, ite_eq_right (fun h => hij (hia.trans h.symm)), ite_eq_left hia]
    · by_cases hja : j = a
      · rw [ite_eq_right hia, ite_eq_left hja, ite_eq_left hja]
      · rw [ite_eq_right hia, ite_eq_right hja, ite_eq_right hja, ite_eq_right hia, g.adj_symm]

lemma fusedAdjR_irrefl (g : ResGraph m n) (u a w i : Fin (m + n + g.numInterior)) :
    fusedAdjR g u a w i i = false := by
  simp only [fusedAdjR]
  simp

/-- **Identity removal with spider fusion, on residues.** `u` and `w` are
    isolated with residue `0`, `a` carries both residues plus `4` (the residue
    of `π`) when `a` and `w` were adjacent, and `a`'s neighbourhood becomes the
    symmetric difference of the two. -/
def idFuseResidue (g : ResGraph m n) (u a w : Fin (m + n + g.numInterior)) :
    ResGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    if m + n + i.val = a.val then
      residueAt g a + residueAt g w + (if g.adj a w then 4 else 0)
    else if m + n + i.val = u.val ∨ m + n + i.val = w.val then 0
    else g.phase i
  adj := fusedAdjR g u a w
  adj_symm := fusedAdjR_symm g u a w
  adj_irrefl := fusedAdjR_irrefl g u a w

-- `idFuseResidue` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets its index type and the source graph's be identified.
attribute [local implicit_reducible] idFuseResidue

@[simp] lemma idFuseResidue_numInterior (g : ResGraph m n)
    (u a w : Fin (m + n + g.numInterior)) :
    (idFuseResidue g u a w).numInterior = g.numInterior := rfl

/-! ## The rule denotes the rule over reals -/
lemma residueAt_eq_phase (g : ResGraph m n) {v : Fin (m + n + g.numInterior)}
    (hv : g.toZXGraph.isInterior v) :
    residueAt g v = g.phase (interiorIndex g.toZXGraph v hv) := by
  rw [residueAt, dite_eq_left (show m + n ≤ v.val from hv)]
  rfl

/-- The two descriptions of the fused graph have the same denotation: their
    phases agree modulo `2π`, the residue `4` denoting the `π` the real rule
    adds across an edge. -/
theorem graphDenote_idFuseResidue (g : ResGraph m n)
    (u a w : Fin (m + n + g.numInterior))
    (ha : g.toZXGraph.isInterior a) (hw : g.toZXGraph.isInterior w) :
    graphDenote (idFuseResidue g u a w).toZXGraph
      = graphDenote (idFuse g.toZXGraph u a w ha hw) := by
  have key : ∀ i : Fin g.numInterior,
      Complex.exp (Complex.I *
          ((phaseOfResidue
            (if m + n + i.val = a.val then
                residueAt g a + residueAt g w + (if g.adj a w then 4 else 0)
              else if m + n + i.val = u.val ∨ m + n + i.val = w.val then 0
              else g.phase i) : ℝ) : ℂ))
        = Complex.exp (Complex.I *
          ((if m + n + i.val = a.val then
              phaseOfResidue (g.phase (interiorIndex g.toZXGraph a ha))
                + phaseOfResidue (g.phase (interiorIndex g.toZXGraph w hw))
                + (if g.adj a w then Real.pi else 0)
            else if m + n + i.val = u.val ∨ m + n + i.val = w.val then 0
            else phaseOfResidue (g.phase i) : ℝ) : ℂ)) := by
    intro i
    by_cases hva : m + n + i.val = a.val
    · rw [ite_eq_left hva, ite_eq_left hva, residueAt_eq_phase g ha, residueAt_eq_phase g hw,
        expPhase_phaseOfResidue_add, expPhase_phaseOfResidue_add,
        Complex.ofReal_add, Complex.ofReal_add, mul_add, mul_add,
        Complex.exp_add, Complex.exp_add]
      by_cases hadj : g.adj a w = true
      · rw [ite_eq_left hadj, ite_eq_left hadj]
        rfl
      · rw [ite_eq_right hadj, ite_eq_right hadj]
        norm_num [phaseOfResidue]
    · rw [ite_eq_right hva, ite_eq_right hva]
      by_cases hvu : m + n + i.val = u.val ∨ m + n + i.val = w.val
      · rw [ite_eq_left hvu, ite_eq_left hvu]
        norm_num [phaseOfResidue]
      · rw [ite_eq_right hvu, ite_eq_right hvu]
  exact graphDenote_congr_exp _ _ rfl (fun i j => rfl) (fun v hv => key _)
/-- **The rule preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_idFuseResidue (g : ResGraph m n)
    (u a w : Fin (m + n + g.numInterior))
    (ha : g.toZXGraph.isInterior a) (hw : g.toZXGraph.isInterior w)
    (hu : g.toZXGraph.isInterior u) (hpu : residueAt g u = 0)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w)) :
    GraphEquiv (graphDenote (idFuseResidue g u a w).toZXGraph) (graphDenote g.toZXGraph) := by
  have hph : g.toZXGraph.phase (interiorIndex g.toZXGraph u hu) = 0 := by
    show phaseOfResidue (g.phase (interiorIndex g.toZXGraph u hu)) = 0
    rw [← residueAt_eq_phase g hu, hpu]
    rfl
  rw [graphDenote_idFuseResidue g u a w ha hw]
  exact graphEquiv_idFuse g.toZXGraph u a w ha hw hu hph hau hwu haw hNu

/-! ## The search -/

/-- The neighbours of `v`. -/
def nbrList (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    List (Fin (m + n + g.numInterior)) :=
  (List.finRange (m + n + g.numInterior)).filter (fun w => g.adj v w)

lemma mem_nbrList (g : ResGraph m n) (v z : Fin (m + n + g.numInterior)) :
    z ∈ nbrList g v ↔ g.adj v z = true := by
  rw [nbrList, List.mem_filter]
  exact ⟨fun h => of_decide_eq_true (by simpa using h.2),
    fun h => ⟨List.mem_finRange z, by simpa using h⟩⟩

lemma nodup_nbrList (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    (nbrList g v).Nodup :=
  (List.nodup_finRange _).filter _

/-- The two neighbours of a vertex the rule applies at, when there are exactly
    two, both interior. -/
def idFuseSiteAt (g : ResGraph m n) (u : Fin (m + n + g.numInterior)) :
    Option (Fin (m + n + g.numInterior) × Fin (m + n + g.numInterior)) :=
  if m + n ≤ u.val ∧ residueAt g u = 0 then
    match nbrList g u with
    | [a, w] => if m + n ≤ a.val ∧ m + n ≤ w.val then some (a, w) else none
    | _ => none
  else none

/-- **What the search returns is a site.** -/
theorem idFuseSiteAt_spec (g : ResGraph m n) {u a w : Fin (m + n + g.numInterior)}
    (h : idFuseSiteAt g u = some (a, w)) :
    g.toZXGraph.isInterior u ∧ residueAt g u = 0 ∧
      g.toZXGraph.isInterior a ∧ g.toZXGraph.isInterior w ∧
      a ≠ u ∧ w ≠ u ∧ a ≠ w ∧
      (∀ z, g.adj u z = true ↔ (z = a ∨ z = w)) := by
  rw [idFuseSiteAt] at h
  rcases hl : nbrList g u with _ | ⟨x, tl⟩
  · rw [hl] at h; simp only at h; split_ifs at h
  · rcases tl with _ | ⟨y, tl2⟩
    · rw [hl] at h; simp only at h; split_ifs at h
    · rcases tl2 with _ | ⟨z, tl3⟩
      · rw [hl] at h
        simp only at h
        split_ifs at h with hcond hchk
        rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hxa, hyw⟩ := h
        have hmem : ∀ t, g.adj u t = true ↔ (t = x ∨ t = y) := by
          intro t
          rw [← mem_nbrList g u t, hl]
          simp
        have hnd : ([x, y] : List (Fin (m + n + g.numInterior))).Nodup := by
          rw [← hl]; exact nodup_nbrList g u
        have hxy : x ≠ y := by
          intro hh; rw [hh] at hnd; simp at hnd
        have hxu : x ≠ u := by
          intro hh
          have hadj := (hmem x).mpr (Or.inl rfl)
          rw [hh, g.adj_irrefl] at hadj
          exact Bool.noConfusion hadj
        have hyu : y ≠ u := by
          intro hh
          have hadj := (hmem y).mpr (Or.inr rfl)
          rw [hh, g.adj_irrefl] at hadj
          exact Bool.noConfusion hadj
        rw [← hxa, ← hyw]
        exact ⟨hcond.1, hcond.2, hchk.1, hchk.2, hxu, hyu, hxy, hmem⟩
      · rw [hl] at h; simp only at h; split_ifs at h

/-- Search the vertices for one the rule applies at. -/
def findFuseSite (g : ResGraph m n) :
    Option (Fin (m + n + g.numInterior) ×
      Fin (m + n + g.numInterior) × Fin (m + n + g.numInterior)) :=
  (List.finRange (m + n + g.numInterior)).findSome?
    (fun u => (idFuseSiteAt g u).map (fun p => (u, p.1, p.2)))

theorem idFuseSiteAt_of_findFuseSite (g : ResGraph m n)
    {u a w : Fin (m + n + g.numInterior)} (h : findFuseSite g = some (u, a, w)) :
    idFuseSiteAt g u = some (a, w) := by
  rw [findFuseSite] at h
  obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some h
  cases hs : idFuseSiteAt g x with
  | none => rw [hs] at hx; exact absurd hx (by simp)
  | some p =>
    rw [hs] at hx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨hxu, hp1, hp2⟩ := hx
    subst hxu
    rw [hs, ← hp1, ← hp2]

/-! ## The loop -/

/-- **Fire the identity rule until no site is left**, or the fuel runs out. -/
def reduceFuse : ℕ → ResGraph m n → ResGraph m n
  | 0, g => g
  | k + 1, g =>
    match findFuseSite g with
    | none => g
    | some p => reduceFuse k (tabulate (idFuseResidue g p.1 p.2.1 p.2.2))

/-- **The loop preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reduceFuse (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceFuse k g).toZXGraph) (graphDenote g.toZXGraph) := by
  induction k generalizing g with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    rw [reduceFuse]
    cases hf : findFuseSite g with
    | none => exact GraphEquiv.refl _
    | some p =>
      obtain ⟨u, a, w⟩ := p
      show GraphEquiv (graphDenote (reduceFuse k (tabulate (idFuseResidue g u a w))).toZXGraph) _
      rw [tabulate_eq]
      obtain ⟨hu, hpu, ha, hw, hau, hwu, haw, hNu⟩ :=
        idFuseSiteAt_spec g (idFuseSiteAt_of_findFuseSite g hf)
      exact GraphEquiv.trans (ih (idFuseResidue g u a w))
        (graphEquiv_idFuseResidue g u a w ha hw hu hpu hau hwu haw hNu)

/-! ## The batched loop

`reduceFuse` tabulates after every single fusion, because `idFuseResidue`'s
adjacency is a closure that reads the graph underneath it two or three times
per query, so an untabulated stack of `k` fusions costs `3 ^ k` per query.
Sites that share no vertex bound the branching instead: descending such a stack,
a query splits at most once, so a whole pass can run untabulated and be
tabulated once at the end.

Each step of a pass re-runs `idFuseSiteAt` against the graph in front of it and
fires only where that search returns a site, so every fusion a pass performs is
a fusion at a site of the graph it is applied to.
-/

/-- Fire the rule at vertex `u` when the search finds a site there, and leave
    the graph alone otherwise. The vertex is a natural number, so that the
    argument type does not mention the graph. -/
def idFuseStep (g : ResGraph m n) (u : ℕ) : ResGraph m n :=
  if h : u < m + n + g.numInterior then
    match idFuseSiteAt g ⟨u, h⟩ with
    | none => g
    | some (a, w) => idFuseResidue g ⟨u, h⟩ a w
  else g

/-- **A step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_idFuseStep (g : ResGraph m n) (u : ℕ) :
    GraphEquiv (graphDenote (idFuseStep g u).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [idFuseStep]
  by_cases h : u < m + n + g.numInterior
  · rw [dite_eq_left h]
    cases hs : idFuseSiteAt g ⟨u, h⟩ with
    | none => exact GraphEquiv.refl _
    | some p =>
      obtain ⟨a, w⟩ := p
      obtain ⟨hu, hpu, ha, hw, hau, hwu, haw, hNu⟩ := idFuseSiteAt_spec g hs
      exact graphEquiv_idFuseResidue g ⟨u, h⟩ a w ha hw hu hpu hau hwu haw hNu
  · rw [dite_eq_right h]

/-- Fire the rule at each vertex of a list, in order, without tabulating. -/
def idFuseBatch (g : ResGraph m n) (us : List ℕ) : ResGraph m n :=
  us.foldl idFuseStep g

/-- **A pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_idFuseBatch (g : ResGraph m n) (us : List ℕ) :
    GraphEquiv (graphDenote (idFuseBatch g us).toZXGraph) (graphDenote g.toZXGraph) := by
  induction us generalizing g with
  | nil => exact GraphEquiv.refl _
  | cons u rest ih =>
    show GraphEquiv (graphDenote (idFuseBatch (idFuseStep g u) rest).toZXGraph) _
    exact GraphEquiv.trans (ih (idFuseStep g u)) (graphEquiv_idFuseStep g u)

/-- Scan the candidate vertices, keeping a site when none of its three vertices
    is already claimed by a kept site and claiming all three when it is kept. -/
def findFuseSitesFrom (g : ResGraph m n) :
    List (Fin (m + n + g.numInterior)) → List (Fin (m + n + g.numInterior)) → List ℕ
  | [], _ => []
  | u :: rest, claimed =>
    match idFuseSiteAt g u with
    | none => findFuseSitesFrom g rest claimed
    | some (a, w) =>
      if claimed.contains u || claimed.contains a || claimed.contains w then
        findFuseSitesFrom g rest claimed
      else
        u.val :: findFuseSitesFrom g rest (u :: a :: w :: claimed)

/-- The vertices of a set of sites no two of which share a vertex, taken
    greedily in vertex order. -/
def findFuseSites (g : ResGraph m n) : List ℕ :=
  findFuseSitesFrom g (List.finRange (m + n + g.numInterior)) []

/-- **Fire the identity rule a pass at a time until no site is left**, or the
    fuel runs out. The fuel counts passes, not fusions. -/
def reduceFuseBatch : ℕ → ResGraph m n → ResGraph m n
  | 0, g => g
  | k + 1, g =>
    match findFuseSites g with
    | [] => g
    | us => reduceFuseBatch k (tabulate (idFuseBatch g us))

/-- **The batched loop preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reduceFuseBatch (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceFuseBatch k g).toZXGraph) (graphDenote g.toZXGraph) := by
  induction k generalizing g with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    rw [reduceFuseBatch]
    cases hf : findFuseSites g with
    | nil => exact GraphEquiv.refl _
    | cons u us =>
      show GraphEquiv
        (graphDenote (reduceFuseBatch k (tabulate (idFuseBatch g (u :: us)))).toZXGraph) _
      rw [tabulate_eq]
      exact GraphEquiv.trans (ih (idFuseBatch g (u :: us))) (graphEquiv_idFuseBatch g (u :: us))

/-- **Both rule sets, then the identity rule on what they leave.** -/
def reduceFused (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  reduceFuse k (tabulate (reduceFull k g))

theorem graphEquiv_reduceFused (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceFused k g).toZXGraph) (graphDenote g.toZXGraph) := by
  show GraphEquiv (graphDenote (reduceFuse k (tabulate (reduceFull k g))).toZXGraph) _
  rw [tabulate_eq]
  exact GraphEquiv.trans (graphEquiv_reduceFuse k _) (graphEquiv_reduceFull k g)

/-- **Both rule sets, then the identity rule a pass at a time.** -/
def reduceFusedBatch (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  reduceFuseBatch k (tabulate (reduceFull k g))

theorem graphEquiv_reduceFusedBatch (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceFusedBatch k g).toZXGraph) (graphDenote g.toZXGraph) := by
  show GraphEquiv (graphDenote (reduceFuseBatch k (tabulate (reduceFull k g))).toZXGraph) _
  rw [tabulate_eq]
  exact GraphEquiv.trans (graphEquiv_reduceFuseBatch k _) (graphEquiv_reduceFull k g)

/-! ## The T-count

Fusing adds the two residues, and parity is additive, so the survivor carries a
`T` exactly when one of the two did. Two `T`s become none, one becomes one, and
none stays none: the count never rises. -/

/-- `tCount` as a sum over the interior range. -/
lemma tCount_eq_sum (g : ResGraph m n) :
    tCount g = ∑ i ∈ Finset.range g.numInterior, (if tAt g i then 1 else 0) := by
  rw [tCount]
  induction g.numInterior with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    simp [List.countP_cons]

/-- The interior index of an interior vertex. -/
lemma interiorIdx_lt (g : ResGraph m n) {v : Fin (m + n + g.numInterior)}
    (hv : m + n ≤ v.val) : v.val - (m + n) < g.numInterior := by
  have := v.isLt; omega

lemma tAt_of_interior (g : ResGraph m n) {v : Fin (m + n + g.numInterior)}
    (hv : m + n ≤ v.val) :
    tAt g (v.val - (m + n)) = !decide (IsCliffordResidue (residueAt g v)) := by
  rw [tAt, dite_eq_left (interiorIdx_lt g hv), residueAt, dite_eq_left hv]

/-- Adding residues adds their parities, so a sum is odd exactly when one
    summand is. -/
lemma isCliffordResidue_add_xor (k l : Fin 8) :
    (!decide (IsCliffordResidue (k + l)))
      = xor (!decide (IsCliffordResidue k)) (!decide (IsCliffordResidue l)) := by
  revert k l
  decide

/-- Adding `4`, the residue of `π`, does not change the parity of a residue. -/
lemma isCliffordResidue_add_four (k : Fin 8) :
    IsCliffordResidue (k + 4) ↔ IsCliffordResidue k := by
  revert k
  decide

/-- Adding `4` or `0` according to a Boolean does not change the parity of a
    residue. -/
lemma isCliffordResidue_add_ite_four (k : Fin 8) (b : Bool) :
    (!decide (IsCliffordResidue (k + if b then 4 else 0)))
      = !decide (IsCliffordResidue k) := by
  revert k b
  decide

/-- Away from `a` and `w` the rewrite leaves the T-marker alone. At `u` the
    residue was `0` and stays `0`. -/
lemma tAt_idFuseResidue_of_ne (g : ResGraph m n) (u a w : Fin (m + n + g.numInterior))
    (hu : m + n ≤ u.val) (hpu : residueAt g u = 0) (ha : m + n ≤ a.val)
    (hw : m + n ≤ w.val) {i : ℕ} (hi : i < g.numInterior)
    (hia : i ≠ a.val - (m + n)) (hiw : i ≠ w.val - (m + n)) :
    tAt (idFuseResidue g u a w) i = tAt g i := by
  have hph : (idFuseResidue g u a w).phase ⟨i, hi⟩ = g.phase ⟨i, hi⟩ := by
    show (if m + n + i = a.val then
        residueAt g a + residueAt g w + (if g.adj a w then 4 else 0)
      else if m + n + i = u.val ∨ m + n + i = w.val then 0
      else g.phase ⟨i, hi⟩) = _
    rw [ite_eq_right (show ¬ (m + n + i = a.val) from by omega)]
    by_cases hiu : m + n + i = u.val
    · rw [ite_eq_left (Or.inl hiu)]
      have hidx : (⟨i, hi⟩ : Fin g.numInterior)
          = ⟨u.val - (m + n), interiorIdx_lt g hu⟩ := by
        apply Fin.ext; simp only; omega
      rw [hidx, ← show residueAt g u = g.phase ⟨u.val - (m + n), interiorIdx_lt g hu⟩ from by
        rw [residueAt, dite_eq_left hu], hpu]
    · rw [ite_eq_right (show ¬ (m + n + i = u.val ∨ m + n + i = w.val) from by
        rintro (h | h) <;> omega)]
  rw [tAt, tAt]
  simp only [idFuseResidue_numInterior]
  rw [dite_eq_left hi, dite_eq_left hi]
  exact congrArg (fun r => !decide (IsCliffordResidue r)) hph

/-- **The rewrite does not raise the T-count.** Fusing adds the two residues,
    and parity is additive, so the survivor is non-Clifford exactly when one of
    the two was: two `T`s become none, one becomes one, none stays none. -/
theorem tCount_idFuseResidue_le (g : ResGraph m n) (u a w : Fin (m + n + g.numInterior))
    (hu : m + n ≤ u.val) (hpu : residueAt g u = 0) (ha : m + n ≤ a.val)
    (hw : m + n ≤ w.val) (haw : a ≠ w) :
    tCount (idFuseResidue g u a w) ≤ tCount g := by
  classical
  set ia := a.val - (m + n) with hiadef
  set iw := w.val - (m + n) with hiwdef
  have hialt : ia < g.numInterior := interiorIdx_lt g ha
  have hiwlt : iw < g.numInterior := interiorIdx_lt g hw
  have hne : ia ≠ iw := fun h => haw (Fin.ext (by omega))
  have hiamem : ia ∈ Finset.range g.numInterior := Finset.mem_range.mpr hialt
  have hiwmem : iw ∈ (Finset.range g.numInterior).erase ia :=
    Finset.mem_erase.mpr ⟨fun h => hne h.symm, Finset.mem_range.mpr hiwlt⟩
  have hA : tAt (idFuseResidue g u a w) ia = xor (tAt g ia) (tAt g iw) := by
    have hph : (idFuseResidue g u a w).phase ⟨ia, hialt⟩
        = residueAt g a + residueAt g w + (if g.adj a w then 4 else 0) := by
      show (if m + n + ia = a.val then
          residueAt g a + residueAt g w + (if g.adj a w then 4 else 0) else _) = _
      rw [ite_eq_left (show m + n + ia = a.val from by omega)]
    have hstep : (!decide (IsCliffordResidue ((idFuseResidue g u a w).phase ⟨ia, hialt⟩)))
        = !decide (IsCliffordResidue
            (residueAt g a + residueAt g w + (if g.adj a w then 4 else 0))) :=
      congrArg (fun r => !decide (IsCliffordResidue r)) hph
    rw [tAt]
    simp only [idFuseResidue_numInterior]
    rw [dite_eq_left hialt]
    refine hstep.trans ?_
    rw [isCliffordResidue_add_ite_four, isCliffordResidue_add_xor, tAt_of_interior g ha,
      tAt_of_interior g hw]
  have hW : tAt (idFuseResidue g u a w) iw = false := by
    have hph : (idFuseResidue g u a w).phase ⟨iw, hiwlt⟩ = 0 := by
      show (if m + n + iw = a.val then
          residueAt g a + residueAt g w + (if g.adj a w then 4 else 0)
        else if m + n + iw = u.val ∨ m + n + iw = w.val then 0 else _) = _
      rw [ite_eq_right (show ¬ (m + n + iw = a.val) from by intro h; exact hne (by omega)),
        ite_eq_left (show m + n + iw = u.val ∨ m + n + iw = w.val from Or.inr (by omega))]
    have hstep : (!decide (IsCliffordResidue ((idFuseResidue g u a w).phase ⟨iw, hiwlt⟩)))
        = !decide (IsCliffordResidue (0 : Fin 8)) :=
      congrArg (fun r => !decide (IsCliffordResidue r)) hph
    rw [tAt]
    simp only [idFuseResidue_numInterior]
    rw [dite_eq_left hiwlt]
    refine hstep.trans ?_
    decide
  rw [tCount_eq_sum, tCount_eq_sum]
  simp only [idFuseResidue_numInterior]
  rw [← Finset.add_sum_erase _ _ hiamem, ← Finset.add_sum_erase _ _ hiamem,
    ← Finset.add_sum_erase _ _ hiwmem, ← Finset.add_sum_erase _ _ hiwmem,
    Finset.sum_congr rfl (fun j hj => by
      rw [tAt_idFuseResidue_of_ne g u a w hu hpu ha hw
        (Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)]),
    hA, hW]
  cases tAt g ia <;> cases tAt g iw <;> simp <;> omega


/-- A step does not raise the T-count: it is either the identity or the rewrite
    at a site, whose hypotheses `idFuseSiteAt_spec` supplies. -/
theorem tCount_idFuseStep_le (g : ResGraph m n) (u : ℕ) :
    tCount (idFuseStep g u) ≤ tCount g := by
  rw [idFuseStep]
  split
  · next h =>
    cases hs : idFuseSiteAt g ⟨u, h⟩ with
    | none => simp [hs]
    | some p =>
      obtain ⟨a, w⟩ := p
      obtain ⟨hu, hpu, ha, hw, -, -, haw, -⟩ := idFuseSiteAt_spec g hs
      simp only [hs]
      exact tCount_idFuseResidue_le g ⟨u, h⟩ a w hu hpu ha hw haw
  · exact le_rfl

/-- A pass does not raise the T-count. -/
theorem tCount_idFuseBatch_le (g : ResGraph m n) (us : List ℕ) :
    tCount (idFuseBatch g us) ≤ tCount g := by
  rw [idFuseBatch]
  induction us generalizing g with
  | nil => exact le_rfl
  | cons v vs ih =>
    exact le_trans (ih (idFuseStep g v)) (tCount_idFuseStep_le g v)

/-- **The batched loop does not raise the T-count.** -/
theorem tCount_reduceFuseBatch_le (k : ℕ) (g : ResGraph m n) :
    tCount (reduceFuseBatch k g) ≤ tCount g := by
  induction k generalizing g with
  | zero => exact le_rfl
  | succ k ih =>
    rw [reduceFuseBatch]
    split
    · exact le_rfl
    · exact (ih _).trans ((tCount_tabulate _).le.trans (tCount_idFuseBatch_le g _))


/-- **Both rule sets together do not raise the T-count.** The two Clifford
    rules leave it where it was; the identity rule can only lower it. -/
theorem tCount_reduceFusedBatch_le (k : ℕ) (g : ResGraph m n) :
    tCount (reduceFusedBatch k g) ≤ tCount g := by
  show tCount (reduceFuseBatch k (tabulate (reduceFull k g))) ≤ tCount g
  refine (tCount_reduceFuseBatch_le k _).trans ?_
  rw [tCount_tabulate, tCount_reduceFull]

end CatCrypt.Quantum.ZXGraph
