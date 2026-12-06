/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXSparseFront

/-!
# `reduceFusedBatch` on neighbour lists

`reduceFusedBatch` extends the boundary, runs `reduce` (local complementation at
the first site in vertex order, until none is left), then `reducePivot` (the
pivot at the first site in row-major order), then `reduceFuseBatch` (passes of
identity removal at a greedy set of disjoint sites). Each of its searches tests
vertices against rows of a `V × V` table.

This file runs the same three loops on `SpGraph`, with the same sites in the same
order and the same stopping conditions. Each search is the dense search read
through `SpGraph.toRes`: the first local-complementation site is the first index
passing `lcSiteS`; the first pivot partner of a vertex is the least listed
neighbour passing `pivotSiteS`; the identity site at a vertex is its two distinct
neighbours, ascending. Each step is the dense step through `toRes`
(`toRes_lcStepS`, `toRes_pivotStepS`, `toRes_fuseApplyS`), so the whole
reduction is equal to `reduceFusedBatch` on the graph the lists describe.

## Main definitions

* `SpGraph.reduceLCS`, `SpGraph.reducePivotS`, `SpGraph.reduceFuseBatchS` — the
  three loops on the lists.
* `SpGraph.reduceFusedBatchS` — boundary extension, then the three loops.
* `Builder.reduceFusedBatchSp` — the front on neighbour lists, then
  `reduceFusedBatchS`.

## Main results

* `SpGraph.toRes_reduceFusedBatchS` — the list reduction is `reduceFusedBatch`.
* `Builder.reduceFusedBatchSp_eq` — the circuit entry is `reduceFusedBatch` on
  `circuitToResGraph`.
* `Builder.graphEquiv_reduceFusedBatchSp` — it preserves the circuit's
  denotation up to a nonzero scalar.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-! ## Searches over indices -/

/-- The values of `List.finRange N` are `List.range N`. -/
lemma map_val_finRange (N : ℕ) : (List.finRange N).map Fin.val = List.range N :=
  List.ext_getElem (by simp) (fun i _ _ => by simp)

/-- A search over `Fin N` with a test that reads only the value is the search
    over `List.range N`. -/
lemma map_val_find?_finRange (N : ℕ) (p : ℕ → Bool) :
    ((List.finRange N).find? (fun v => p v.val)).map Fin.val = (List.range N).find? p := by
  rw [← map_val_finRange N, List.find?_map]
  rfl

/-- The first index below `N` passing a test is the least listed index passing
    it, when the list holds every index below `N` passing it and nothing else
    of size `N` or more. -/
lemma find?_range_eq_min? (N : ℕ) (p : ℕ → Bool) (l : List ℕ)
    (hl : ∀ v, p v = true → v < N → v ∈ l) (hN : ∀ v ∈ l, v < N) :
    (List.range N).find? p = (l.filter p).min? := by
  apply Option.ext
  intro v
  rw [List.find?_range_eq_some, List.min?_eq_some_iff]
  simp only [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hv, hlt⟩
    refine ⟨⟨hl v hp hv, hp⟩, fun b ⟨_, hpb⟩ => ?_⟩
    by_contra hc
    have := hlt b (by omega)
    simp [hpb] at this
  · rintro ⟨⟨hv, hp⟩, hmin⟩
    refine ⟨hp, hN v hv, fun j hj => ?_⟩
    by_contra hc
    have hpj : p j = true := by simpa using hc
    have := hmin j ⟨hl j hpj (lt_trans hj (hN v hv)), hpj⟩
    omega

/-- Membership of a value in a list of `Fin N` is membership of the element. -/
lemma contains_map_val {N : ℕ} (l : List (Fin N)) (x : Fin N) :
    (l.map Fin.val).contains x.val = l.contains x := by
  simp [Fin.val_inj]

/-- Two residue graphs that are equal have equal identity removals at the same
    indices. -/
lemma idFuseResidue_congr {g g' : ResGraph m n} (e : g = g') {u a w : ℕ}
    (hu : u < m + n + g.numInterior) (ha : a < m + n + g.numInterior)
    (hw : w < m + n + g.numInterior) (hu' : u < m + n + g'.numInterior)
    (ha' : a < m + n + g'.numInterior) (hw' : w < m + n + g'.numInterior) :
    idFuseResidue g ⟨u, hu⟩ ⟨a, ha⟩ ⟨w, hw⟩ = idFuseResidue g' ⟨u, hu'⟩ ⟨a, ha'⟩ ⟨w, hw'⟩ := by
  subst e
  rfl

namespace SpGraph

/-! ## Local complementation -/

/-- The first local-complementation site, by the list test. -/
def findLCSiteS (t : SpGraph m n) : Option ℕ :=
  (List.range (m + n + t.numInterior)).find? t.lcSiteS

/-- **The list search is `findLCSite`.** -/
theorem map_val_findLCSite (t : SpGraph m n) :
    (findLCSite t.toRes).map Fin.val = t.findLCSiteS := by
  rw [findLCSite, findLCSiteS, ← map_val_find?_finRange]
  congr 2
  funext v
  exact isLCSiteB_toRes t v

/-- **`reduce` on the lists**: local complementation at the first site, until
    none is left or the fuel runs out. -/
def reduceLCS : ℕ → SpGraph m n → SpGraph m n
  | 0, t => t
  | k + 1, t =>
    match t.findLCSiteS with
    | none => t
    | some u => reduceLCS k (t.lcStepS u)

/-- **The list loop is `reduce`.** -/
theorem toRes_reduceLCS (k : ℕ) (t : SpGraph m n) :
    (reduceLCS k t).toRes = reduce k t.toRes := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [reduceLCS, reduce]
    have h := t.map_val_findLCSite
    cases hf : findLCSite t.toRes with
    | none =>
      rw [hf, Option.map_none] at h
      rw [← h]
    | some v =>
      rw [hf, Option.map_some] at h
      rw [← h]
      show (reduceLCS k (t.lcStepS v.val)).toRes = reduce k (tabulate (stepAt t.toRes v))
      have hsite : isLCSiteB t.toRes v = true := by
        rw [findLCSite] at hf
        exact List.find?_some hf
      rw [ih, toRes_lcStepS, tabulate_eq, lcStep, dite_eq_left v.isLt]
      simp only [Fin.eta, hsite, ite_true]

/-! ## The pivot -/

/-- The least neighbour `v` of `a` with `a, v` a pivot site. -/
def rowSiteS (t : SpGraph m n) (a : ℕ) : Option ℕ :=
  ((t.nbrs a).filter (fun v => t.pivotSiteS a v)).min?

/-- **The list row search is `rowSite`.** -/
theorem map_val_rowSite (t : SpGraph m n) (a : Fin (m + n + t.numInterior)) :
    (rowSite t.toRes a).map Fin.val = t.rowSiteS a.val := by
  have hmin : (List.range (m + n + t.numInterior)).find? (t.pivotSiteS a.val) =
      t.rowSiteS a.val := by
    apply find?_range_eq_min?
    · intro v hv _
      simp only [pivotSiteS, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1.1.1.2
    · intro v hv
      exact t.lt_of_mem hv
  rw [← hmin, ← map_val_find?_finRange]
  unfold rowSite
  congr 2
  funext b
  exact isPivotSiteB_toRes t a b

/-- The first pivot site in row-major order, by the list tests. -/
def findPivotSiteS (t : SpGraph m n) : Option (ℕ × ℕ) :=
  ((List.range (m + n + t.numInterior)).find? (fun a => (t.rowSiteS a).isSome)).bind
    (fun a => (t.rowSiteS a).map (fun b => (a, b)))

/-- **The list search is `findPivotSite`.** -/
theorem map_val_findPivotSite (t : SpGraph m n) :
    (findPivotSite t.toRes).map (fun p => (p.1.val, p.2.val)) = t.findPivotSiteS := by
  rw [findPivotSite_eq_rows, findPivotSiteS]
  have hf : ((List.finRange (m + n + t.toRes.numInterior)).find?
      (fun a => (rowSite t.toRes a).isSome)).map Fin.val =
      (List.range (m + n + t.numInterior)).find? (fun a => (t.rowSiteS a).isSome) := by
    rw [← map_val_find?_finRange]
    congr 2
    funext a
    exact (Option.isSome_map).symm.trans (congrArg Option.isSome (map_val_rowSite t a))
  cases hd : (List.finRange (m + n + t.toRes.numInterior)).find?
      (fun a => (rowSite t.toRes a).isSome) with
  | none =>
    rw [hd, Option.map_none] at hf
    rw [← hf]
    rfl
  | some a =>
    rw [hd, Option.map_some] at hf
    rw [← hf]
    simp only [Option.bind_some]
    have hrow := map_val_rowSite t a
    rw [← hrow, Option.map_map, Option.map_map]
    rfl

/-- **`reducePivot` on the lists**: the pivot at the first site, until none is
    left or the fuel runs out. -/
def reducePivotS : ℕ → SpGraph m n → SpGraph m n
  | 0, t => t
  | k + 1, t =>
    match t.findPivotSiteS with
    | none => t
    | some p => reducePivotS k (t.pivotStepS p)

/-- **The list loop is `reducePivot`.** -/
theorem toRes_reducePivotS (k : ℕ) (t : SpGraph m n) :
    (reducePivotS k t).toRes = reducePivot k t.toRes := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [reducePivotS, reducePivot]
    have h := t.map_val_findPivotSite
    cases hf : findPivotSite t.toRes with
    | none =>
      rw [hf, Option.map_none] at h
      rw [← h]
    | some p =>
      rw [hf, Option.map_some] at h
      rw [← h]
      show (reducePivotS k (t.pivotStepS (p.1.val, p.2.val))).toRes =
        reducePivot k (tabulate (pivotResidue t.toRes p.1 p.2))
      have hsite : isPivotSiteB t.toRes p.1 p.2 = true := by
        rw [findPivotSite] at hf
        have := List.find?_some hf
        exact this
      rw [ih, toRes_pivotStepS, tabulate_eq, pivotStep, dite_eq_left ⟨p.1.isLt, p.2.isLt⟩]
      simp only [Fin.eta, hsite, ite_true]

/-! ## Identity removal -/

lemma mem_getD_setIfInBounds (t : SpGraph m n) {u : ℕ} {l : List ℕ}
    (hl : ∀ j, j ∈ l ↔ j ∈ t.nbrs u) (i j : ℕ) :
    j ∈ (t.rows.setIfInBounds u l).getD i [] ↔ j ∈ t.rows.getD i [] := by
  rw [getD_setIfInBounds]
  split_ifs with h
  · rw [h.1]
    exact hl j
  · exact Iff.rfl

/-- The lists with the list of `u` replaced by one with the same members. -/
def withRow (t : SpGraph m n) (u : ℕ) (l : List ℕ) (hl : ∀ j, j ∈ l ↔ j ∈ t.nbrs u) :
    SpGraph m n where
  numInterior := t.numInterior
  phases := t.phases
  rows := t.rows.setIfInBounds u l
  phases_size := t.phases_size
  rows_size := by rw [Array.size_setIfInBounds, t.rows_size]
  symm := fun i j => by
    rw [t.mem_getD_setIfInBounds hl, t.mem_getD_setIfInBounds hl]
    exact t.symm i j
  irrefl := fun i => by
    rw [t.mem_getD_setIfInBounds hl]
    exact t.irrefl i

/-- **Reordering a list changes nothing.** -/
theorem toRes_withRow (t : SpGraph m n) (u : ℕ) (l : List ℕ)
    (hl : ∀ j, j ∈ l ↔ j ∈ t.nbrs u) : (t.withRow u l hl).toRes = t.toRes := by
  refine ResGraph.mk_eq_mk (N := t.numInterior) rfl ?_
  funext i j
  exact decide_eq_decide.2 (t.mem_getD_setIfInBounds hl i.val j.val)

/-- The identity site at `u`, its two neighbours in ascending order: `u`
    interior with residue `0` and exactly two distinct neighbours, both
    interior. -/
def fuseSiteD (t : SpGraph m n) (u : ℕ) : Option (ℕ × ℕ) :=
  if m + n ≤ u ∧ t.resAt u = 0 then
    match (t.nbrs u).dedup with
    | [x, y] => if m + n ≤ x ∧ m + n ≤ y then some (min x y, max x y) else none
    | _ => none
  else none

/-- What the ascending identity site test returns is a site. -/
theorem fuseSiteD_spec (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteD u = some (a, w)) :
    m + n ≤ u ∧ t.resAt u = 0 ∧ m + n ≤ a ∧ m + n ≤ w ∧ a < w ∧
      (∀ j, j ∈ [a, w] ↔ j ∈ t.nbrs u) := by
  unfold fuseSiteD at h
  split_ifs at h with hc
  split at h
  · next x y hd =>
    split_ifs at h with hxy
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hnd : x ≠ y := by
      have := List.nodup_dedup (t.nbrs u)
      rw [hd] at this
      simpa using this
    have hmem : ∀ j, j ∈ t.nbrs u ↔ j = x ∨ j = y := fun j => by
      rw [← List.mem_dedup, hd]
      simp
    refine ⟨hc.1, hc.2, by omega, by omega, by omega, fun j => ?_⟩
    rw [hmem]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · cases h

/-- The neighbours `nbrList` reads off the graph the lists describe are the
    distinct listed neighbours, in some order. -/
lemma perm_nbrList_toRes (t : SpGraph m n) (u : Fin (m + n + t.toRes.numInterior)) :
    ((nbrList t.toRes u).map Fin.val).Perm (t.nbrs u.val).dedup := by
  refine (List.perm_ext_iff_of_nodup ((nodup_nbrList t.toRes u).map Fin.val_injective)
    (List.nodup_dedup _)).2 fun x => ?_
  rw [List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact of_decide_eq_true ((mem_nbrList t.toRes u z).1 hz)
  · intro hx
    exact ⟨⟨x, t.lt_of_mem hx⟩, (mem_nbrList t.toRes u ⟨x, t.lt_of_mem hx⟩).2 (decide_eq_true hx),
      rfl⟩

/-- **The ascending list test is `idFuseSiteAt`.** -/
theorem map_idFuseSiteAt (t : SpGraph m n) (u : Fin (m + n + t.toRes.numInterior)) :
    (idFuseSiteAt t.toRes u).map (fun p => (p.1.val, p.2.val)) = t.fuseSiteD u.val := by
  unfold idFuseSiteAt fuseSiteD
  by_cases hm : m + n ≤ u.val
  · rw [residueAt_toRes t u hm]
    by_cases hr : t.resAt u.val = 0
    · rw [ite_eq_left ⟨hm, hr⟩, ite_eq_left ⟨hm, hr⟩]
      have hperm := t.perm_nbrList_toRes u
      have hsort : (nbrList t.toRes u).Pairwise (· < ·) :=
        List.Pairwise.filter _ (List.pairwise_lt_finRange _)
      have hnd := List.nodup_dedup (t.nbrs u.val)
      have hlen := hperm.length_eq
      rcases hl : nbrList t.toRes u with _ | ⟨a, _ | ⟨w, _ | ⟨z, tl⟩⟩⟩ <;>
        rcases hd : (t.nbrs u.val).dedup with _ | ⟨x, _ | ⟨y, _ | ⟨z', tl'⟩⟩⟩ <;>
        simp only [hl, hd, List.length_cons, List.length_nil, List.map_cons, List.map_nil]
          at hlen hperm hsort hnd ⊢ <;>
        try omega
      all_goals first | rfl | skip
      have hx := hperm.symm.subset (by simp : x ∈ [x, y])
      have hy := hperm.symm.subset (by simp : y ∈ [x, y])
      have hxy : x ≠ y := by simpa using hnd
      have haw : a.val < w.val := List.rel_of_pairwise_cons hsort (List.mem_singleton_self w)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      split_ifs with h1 h2 h2 <;> simp <;> omega
    · rw [ite_eq_right (fun h => hr h.2), ite_eq_right (fun h => hr h.2)]
      rfl
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right (fun h => hm h.1)]
    rfl

/-- The ascending identity site test finds nothing outside the vertex range. -/
lemma fuseSiteD_lt (t : SpGraph m n) {u a w : ℕ} (h : t.fuseSiteD u = some (a, w)) :
    u < m + n + t.numInterior ∧ a < m + n + t.numInterior ∧ w < m + n + t.numInterior := by
  obtain ⟨-, -, -, -, -, hmem⟩ := t.fuseSiteD_spec h
  have ha := (hmem a).1 (by simp)
  have hw := (hmem w).1 (by simp)
  exact ⟨t.lt_of_mem ((t.mem_nbrs_comm u a).1 ha), t.lt_of_mem ha, t.lt_of_mem hw⟩

/-- Identity removal at `u` with the two neighbours in ascending order: the list
    of `u` is written as `[a, w]`, ascending, and the list rule fires. -/
def fuseStepD (t : SpGraph m n) (u : ℕ) : SpGraph m n :=
  match h : t.fuseSiteD u with
  | some (a, w) => (t.withRow u [a, w] (t.fuseSiteD_spec h).2.2.2.2.2).fuseStepS u
  | none => t

/-- **The ascending list step is `idFuseStep`.** -/
theorem toRes_fuseStepD (t : SpGraph m n) (u : ℕ) :
    (t.fuseStepD u).toRes = idFuseStep t.toRes u := by
  unfold fuseStepD
  split
  · next a w h =>
    obtain ⟨hmu, hru, hma, hmw, haw, hmem⟩ := t.fuseSiteD_spec h
    obtain ⟨hu, ha, hw⟩ := t.fuseSiteD_lt h
    have hs : (t.withRow u [a, w] hmem).fuseSiteS u = some (a, w) := by
      have hn : (t.withRow u [a, w] hmem).nbrs u = [a, w] := by
        unfold nbrs withRow
        dsimp only
        rw [getD_setIfInBounds, ite_eq_left ⟨rfl, by rw [t.rows_size]; exact hu⟩]
      unfold fuseSiteS
      rw [ite_eq_left ⟨hmu, hru⟩, hn]
      simp only
      rw [ite_eq_left ⟨hma, hmw, Nat.ne_of_lt haw⟩]
    have hu' : u < m + n + t.toRes.numInterior := hu
    have hd := t.map_idFuseSiteAt ⟨u, hu'⟩
    rw [h, Option.map_eq_some_iff] at hd
    obtain ⟨⟨A, W⟩, hAW, hval⟩ := hd
    simp only [Prod.mk.injEq] at hval
    obtain ⟨hA, hW⟩ := hval
    rw [idFuseStep, dite_eq_left hu', hAW]
    unfold fuseStepS
    split
    · next a' w' h' =>
      rw [hs] at h'
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [toRes_fuseApplyS]
      have eA : A = ⟨a, ha⟩ := Fin.ext hA
      have eW : W = ⟨w, hw⟩ := Fin.ext hW
      subst eA eW
      exact idFuseResidue_congr (toRes_withRow t u _ hmem) _ _ _ _ _ _
    · next h' =>
      rw [hs] at h'
      cases h'
  · next h =>
    rw [idFuseStep]
    split_ifs with hu
    · have hd := t.map_idFuseSiteAt ⟨u, hu⟩
      rw [h, Option.map_eq_none_iff] at hd
      rw [hd]
    · rfl

/-- Identity removal at each vertex of a list, in order. -/
def idFuseBatchS (t : SpGraph m n) (us : List ℕ) : SpGraph m n :=
  us.foldl fuseStepD t

/-- **The list pass is `idFuseBatch`.** -/
theorem toRes_idFuseBatchS (t : SpGraph m n) (us : List ℕ) :
    (t.idFuseBatchS us).toRes = idFuseBatch t.toRes us := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih =>
    show ((t.fuseStepD u).idFuseBatchS rest).toRes = idFuseBatch (idFuseStep t.toRes u) rest
    rw [ih, toRes_fuseStepD]

/-- `findFuseSitesFrom` on the lists: scan the candidates, keeping a site when
    none of its three vertices is claimed and claiming all three. -/
def findFuseSitesFromS (t : SpGraph m n) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | u :: rest, claimed =>
    match t.fuseSiteD u with
    | none => findFuseSitesFromS t rest claimed
    | some (a, w) =>
      if claimed.contains u || claimed.contains a || claimed.contains w then
        findFuseSitesFromS t rest claimed
      else
        u :: findFuseSitesFromS t rest (u :: a :: w :: claimed)

/-- **The list scan is `findFuseSitesFrom`.** -/
theorem findFuseSitesFrom_toRes (t : SpGraph m n)
    (us : List (Fin (m + n + t.toRes.numInterior)))
    (claimed : List (Fin (m + n + t.toRes.numInterior))) :
    findFuseSitesFrom t.toRes us claimed =
      t.findFuseSitesFromS (us.map Fin.val) (claimed.map Fin.val) := by
  induction us generalizing claimed with
  | nil => rfl
  | cons u rest ih =>
    rw [findFuseSitesFrom, List.map_cons, findFuseSitesFromS]
    have h := t.map_idFuseSiteAt u
    cases hs : idFuseSiteAt t.toRes u with
    | none =>
      rw [hs, Option.map_none] at h
      rw [← h]
      exact ih claimed
    | some p =>
      obtain ⟨a, w⟩ := p
      rw [hs, Option.map_some] at h
      rw [← h]
      simp only
      rw [contains_map_val, contains_map_val claimed a, contains_map_val claimed w]
      split_ifs
      · exact ih claimed
      · rw [ih]
        rfl

/-- `findFuseSites` on the lists. -/
def findFuseSitesS (t : SpGraph m n) : List ℕ :=
  t.findFuseSitesFromS (List.range (m + n + t.numInterior)) []

/-- **The list search is `findFuseSites`.** -/
theorem findFuseSites_toRes (t : SpGraph m n) : findFuseSites t.toRes = t.findFuseSitesS := by
  rw [findFuseSites, findFuseSitesS, ← map_val_finRange]
  exact t.findFuseSitesFrom_toRes _ []

/-- **`reduceFuseBatch` on the lists**: passes of identity removal until a
    search finds no site or the fuel runs out. -/
def reduceFuseBatchS : ℕ → SpGraph m n → SpGraph m n
  | 0, t => t
  | k + 1, t =>
    match t.findFuseSitesS with
    | [] => t
    | us => reduceFuseBatchS k (t.idFuseBatchS us)

/-- **The list loop is `reduceFuseBatch`.** -/
theorem toRes_reduceFuseBatchS (k : ℕ) (t : SpGraph m n) :
    (reduceFuseBatchS k t).toRes = reduceFuseBatch k t.toRes := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [reduceFuseBatchS, reduceFuseBatch, findFuseSites_toRes]
    cases t.findFuseSitesS with
    | nil => rfl
    | cons u us =>
      show (reduceFuseBatchS k (t.idFuseBatchS (u :: us))).toRes =
        reduceFuseBatch k (tabulate (idFuseBatch t.toRes (u :: us)))
      rw [ih, toRes_idFuseBatchS, tabulate_eq]

/-! ## The reduction -/

/-- **`reduceFusedBatch` on the lists**: extend the boundary, run local
    complementation and the pivot at the first site until none is left, then
    passes of identity removal. The fuel bounds each loop as in
    `reduceFusedBatch`. -/
def reduceFusedBatchS (k : ℕ) (t : SpGraph m n) : SpGraph m n :=
  reduceFuseBatchS k (reducePivotS k (reduceLCS k (t.insulateS (boundaryEdges t.toRes))))

/-- **The list reduction is `reduceFusedBatch`.** -/
theorem toRes_reduceFusedBatchS (k : ℕ) (t : SpGraph m n) :
    (reduceFusedBatchS k t).toRes = reduceFusedBatch k t.toRes := by
  rw [reduceFusedBatchS, reduceFusedBatch, reduceFull_eq, tabulate_eq, tabulate_eq, tabulate_eq,
    toRes_reduceFuseBatchS, toRes_reducePivotS, toRes_reduceLCS, toRes_insulateS]

end SpGraph

namespace Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit

variable {n : ℕ}

/-- **The front on neighbour lists, then `reduceFusedBatch` on the lists.** -/
def reduceFusedBatchSp (k : ℕ) (c : Circuit n) : Option (ResGraph n n) :=
  (circuitToSpGraph c).map (fun t => (SpGraph.reduceFusedBatchS k t).toRes)

/-- **The circuit entry on lists is `reduceFusedBatch` on `circuitToResGraph`.** -/
theorem reduceFusedBatchSp_eq (k : ℕ) (c : Circuit n) :
    reduceFusedBatchSp k c = (circuitToResGraph c).map (reduceFusedBatch k) := by
  rw [reduceFusedBatchSp, ← map_toRes_circuitToSpGraph, Option.map_map]
  congr 1
  funext t
  exact SpGraph.toRes_reduceFusedBatchS k t

/-- **The circuit entry preserves the circuit's denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reduceFusedBatchSp {k : ℕ} {c : Circuit n} {r : ResGraph n n}
    (h : reduceFusedBatchSp k c = some r) :
    GraphEquiv (graphDenote r.toZXGraph) (graphDenote (circuitToGraph c)) := by
  rw [reduceFusedBatchSp_eq, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  rw [← graphDenote_circuitToResGraph c s hs]
  exact graphEquiv_reduceFusedBatch k s

/-- **The circuit entry does not raise the T-count of `circuitToResGraph`.** -/
theorem tCount_reduceFusedBatchSp_le {k : ℕ} {c : Circuit n} {r : ResGraph n n}
    (h : reduceFusedBatchSp k c = some r) :
    ∃ s, circuitToResGraph c = some s ∧ tCount r ≤ tCount s := by
  rw [reduceFusedBatchSp_eq, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, tCount_reduceFusedBatch_le k s⟩

end Builder

end CatCrypt.Quantum.ZXGraph
