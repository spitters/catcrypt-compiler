/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXSparseFront
public import CatCrypt.Quantum.ZXGadgetRes

/-!
# Phase gadgets on neighbour lists

`ZXGadgetRes` runs the phase-gadget rules on residue graphs whose adjacency is a
function, rebuilding a `V × V` table after every rewrite and testing sites
against whole rows. This file runs the same rewrites on `SpGraph`: a rewrite
changes the lists of the vertices it touches, and a site test reads the lists
of the vertices it names. Each rewrite on the lists is the residue rewrite on
the graph the lists describe (`toRes_gadgetizeApplyS`,
`toRes_gadgetFuseApplyS`), and each guarded step is the residue step
(`toRes_gadgetFuseStepS`, `toRes_pivotGadgetStepS`, `toRes_pivotBoundaryStepS`),
so soundness and the T-count bound are those of `ZXGadgetRes`.

The site searches read the neighbour lists in ascending vertex order, the order
in which `ZXGadgetRes` reads its rows.

## Main definitions

* `SpGraph.gadgetizeApplyS`, `SpGraph.gadgetFuseApplyS` — gadgetizing a vertex
  and fusing two gadgets, on the lists.
* `SpGraph.gadgetFuseStepS`, `SpGraph.pivotGadgetStepS`,
  `SpGraph.pivotBoundaryStepS` — the guarded steps.
* `SpGraph.gadgetPassS` — fusion sites, pivot-gadget sites, then rounds of the
  Clifford worklist loops.
* `SpGraph.gadgetLoopS` — passes until neither search finds a site.
* `gadgetPassSparse` — one pass, from and to a residue graph.
* `reduceGadgetsFromSp`, `reduceGadgetsCircuit` — the whole gadget reduction on
  the lists, from lists and from a circuit.

## Main results

* `toRes_gadgetFuseStepS`, `toRes_pivotGadgetStepS`, `toRes_pivotBoundaryStepS`
  — each list step is the residue step.
* `graphEquiv_gadgetPassS`, `tCount_gadgetPassS_le` — a pass preserves the
  denotation up to a nonzero scalar and does not raise the T-count.
* `graphEquiv_gadgetPassSparse`, `tCount_gadgetPassSparse_le` — the same for the
  residue-graph entry.
* `graphEquiv_reduceGadgetsCircuit`, `tCount_reduceGadgetsCircuit_le` — the same
  for the circuit entry, against the circuit's graph and `circuitToResGraph`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-- Two equal residue graphs have the same pivot test and the same pivot at
    the same vertex indices. -/
lemma pivot_congr_of_eq {G G' : ResGraph m n} (h : G = G') {a b : ℕ}
    (ha : a < m + n + G.numInterior) (hb : b < m + n + G.numInterior)
    (ha' : a < m + n + G'.numInterior) (hb' : b < m + n + G'.numInterior) :
    isPivotSiteB G ⟨a, ha⟩ ⟨b, hb⟩ = isPivotSiteB G' ⟨a, ha'⟩ ⟨b, hb'⟩ ∧
      pivotResidue G ⟨a, ha⟩ ⟨b, hb⟩ = pivotResidue G' ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  subst h
  exact ⟨rfl, rfl⟩

namespace SpGraph

/-! ## Gadgetizing on the lists -/

/-- The lists after gadgetizing `v`, where `V` is the vertex count: `v` lists the
    hub `V` after its old neighbours, the hub lists `v` and the leg `V + 1`, and
    the leg lists the hub. The new entries are the largest indices, so an
    ascending list stays ascending. -/
def gadgetRows (t : SpGraph m n) (v : ℕ) : Array (List ℕ) :=
  ((t.rows.setIfInBounds v (t.nbrs v ++ [m + n + t.numInterior])).push
    [v, m + n + t.numInterior + 1]).push [m + n + t.numInterior]

lemma getD_gadgetRows (t : SpGraph m n) {v : ℕ} (hv : v < m + n + t.numInterior) (i : ℕ) :
    (t.gadgetRows v).getD i [] =
      if i = v then t.nbrs v ++ [m + n + t.numInterior]
      else if i = m + n + t.numInterior then [v, m + n + t.numInterior + 1]
      else if i = m + n + t.numInterior + 1 then [m + n + t.numInterior]
      else t.nbrs i := by
  simp only [gadgetRows, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push,
    Array.size_setIfInBounds, Array.getElem?_setIfInBounds, t.rows_size, nbrs]
  split_ifs <;> first | rfl | omega

/-- Membership in the gadgetized lists is the gadgetized adjacency. -/
lemma adj_gadgetRows (t : SpGraph m n) {v : ℕ} (hv : v < m + n + t.numInterior) (i j : ℕ) :
    decide (j ∈ (t.gadgetRows v).getD i []) = gadgetAdjNatR t.toRes ⟨v, hv⟩ i j := by
  have hV := t.nbrs_eq_nil_of_le (le_refl (m + n + t.numInterior))
  have hV1 := t.nbrs_eq_nil_of_le (Nat.le_succ (m + n + t.numInterior))
  have hlt : ∀ a b, b ∈ t.nbrs a → b < m + n + t.numInterior := fun a b h => t.lt_of_mem h
  have hirr := t.not_mem_nbrs_self v
  rw [t.getD_gadgetRows hv, gadgetAdjNatR, sAdjNat_toRes]
  split_ifs <;> simp_all <;> omega

/-- The residues after gadgetizing `v`: `v` at `0`, the hub at `0`, the leg at
    `v`'s residue. -/
def gadgetPhases (t : SpGraph m n) (v : ℕ) : Array (Fin 8) :=
  ((t.phases.setIfInBounds (v - (m + n)) 0).push 0).push (t.resAt v)

/-- **Gadgetize `v` on the lists.** -/
def gadgetizeApplyS (t : SpGraph m n) (v : ℕ) (hv : v < m + n + t.numInterior) :
    SpGraph m n where
  numInterior := t.numInterior + 2
  phases := t.gadgetPhases v
  rows := t.gadgetRows v
  phases_size := by simp [gadgetPhases, t.phases_size]
  rows_size := by simp [gadgetRows, t.rows_size]; omega
  symm := fun i j => by
    have h1 := t.adj_gadgetRows hv i j
    rw [show gadgetAdjNatR t.toRes ⟨v, hv⟩ i j = gadgetAdjNatR t.toRes ⟨v, hv⟩ j i from
      gadgetAdjNat_symm t.toRes.toZXGraph ⟨v, hv⟩ i j, ← t.adj_gadgetRows hv j i] at h1
    exact decide_eq_decide.1 h1
  irrefl := fun i hm => by
    have h1 := t.adj_gadgetRows hv i i
    rw [show gadgetAdjNatR t.toRes ⟨v, hv⟩ i i = false from
      gadgetAdjNat_irrefl t.toRes.toZXGraph ⟨v, hv⟩ i, decide_eq_false_iff_not] at h1
    exact h1 hm

/-- **The list gadgetization is the residue gadgetization.** -/
theorem toRes_gadgetizeApplyS (t : SpGraph m n) {v : ℕ} (hv : v < m + n + t.numInterior)
    (hm : m + n ≤ v) : (t.gadgetizeApplyS v hv).toRes = gadgetizeR t.toRes ⟨v, hv⟩ := by
  refine ResGraph.mk_eq_mk (N := t.numInterior + 2) ?_ ?_
  · funext i
    have hr : residueAt t.toRes (⟨v, hv⟩ : Fin (m + n + t.toRes.numInterior)) = t.resAt v :=
      residueAt_toRes t ⟨v, hv⟩ hm
    show (t.gadgetPhases v).getD i.val 0 =
      if h : i.val < t.numInterior then
        (if m + n + i.val = v then 0 else t.phases.getD i.val 0)
      else if i.val = t.numInterior then 0
      else residueAt t.toRes (⟨v, hv⟩ : Fin (m + n + t.toRes.numInterior))
    rw [hr]
    have hi : i.val < t.numInterior + 2 := i.isLt
    simp only [gadgetPhases, Array.getD_eq_getD_getElem?, Array.getElem?_push, Array.size_push,
      Array.size_setIfInBounds, Array.getElem?_setIfInBounds, t.phases_size]
    split_ifs <;> first | rfl | omega
  · funext i j
    exact t.adj_gadgetRows hv i j

/-! ## Fusing two gadgets on the lists -/

/-- The list of `x` without `w₂` and `ℓ₂`. -/
def dropRow (t : SpGraph m n) (w₂ ℓ₂ x : ℕ) : List ℕ :=
  (t.nbrs x).filter (fun j => decide (j ≠ w₂ ∧ j ≠ ℓ₂))

/-- The lists after isolating `w₂` and `ℓ₂`: their own lists cleared, and both
    removed from the lists of their neighbours. Filtering keeps the order of a
    list. -/
def gadgetFuseRows (t : SpGraph m n) (w₂ ℓ₂ : ℕ) : Array (List ℕ) :=
  ((((t.nbrs w₂ ++ t.nbrs ℓ₂).map fun x => (x, t.dropRow w₂ ℓ₂ x)).foldl
    (fun r p => r.setIfInBounds p.1 p.2) t.rows).setIfInBounds w₂ []).setIfInBounds ℓ₂ []

lemma mem_gadgetFuseRows (t : SpGraph m n) (w₂ ℓ₂ i j : ℕ) :
    j ∈ (t.gadgetFuseRows w₂ ℓ₂).getD i [] ↔
      i ≠ w₂ ∧ i ≠ ℓ₂ ∧ j ≠ w₂ ∧ j ≠ ℓ₂ ∧ j ∈ t.nbrs i := by
  have hnil : ∀ k, ¬ k < t.rows.size → t.rows.getD k [] = [] := fun k hk =>
    t.nbrs_eq_nil_of_le (t.rows_size ▸ Nat.le_of_not_lt hk)
  rw [gadgetFuseRows, getD_setIfInBounds, Array.size_setIfInBounds, getD_setIfInBounds,
    size_foldl_setIfInBounds,
    getD_foldl_setIfInBounds (fun x => t.dropRow w₂ ℓ₂ x) _ (by
      intro p hp
      simp only [List.mem_map] at hp
      obtain ⟨x, -, rfl⟩ := hp
      rfl)]
  have hmem : (∃ p ∈ (t.nbrs w₂ ++ t.nbrs ℓ₂).map (fun x => (x, t.dropRow w₂ ℓ₂ x)),
      p.1 = i) ↔ (i ∈ t.nbrs w₂ ∨ i ∈ t.nbrs ℓ₂) := by
    simp only [List.mem_map, List.mem_append]
    constructor
    · rintro ⟨p, ⟨x, hx, rfl⟩, rfl⟩; exact hx
    · intro h; exact ⟨_, ⟨i, h, rfl⟩, rfl⟩
  simp only [hmem]
  by_cases hiℓ : i = ℓ₂
  · subst hiℓ
    by_cases hs : i < t.rows.size
    · simp [hs]
    · rw [hnil i hs]; split_ifs <;> simp_all
  · rw [ite_eq_right (fun h => hiℓ h.1)]
    by_cases hiw : i = w₂
    · subst hiw
      by_cases hs : i < t.rows.size
      · simp [hs]
      · rw [hnil i hs]; split_ifs <;> simp_all
    · rw [ite_eq_right (fun h => hiw h.1)]
      by_cases hi : i ∈ t.nbrs w₂ ∨ i ∈ t.nbrs ℓ₂
      · have hlt : i < t.rows.size := t.rows_size ▸ (hi.elim t.lt_of_mem t.lt_of_mem)
        rw [ite_eq_left ⟨hlt, hi⟩]
        simp only [dropRow, List.mem_filter, decide_eq_true_eq, ne_eq, hiℓ, hiw,
          not_false_eq_true, true_and]
        tauto
      · rw [ite_eq_right (fun h => hi h.2)]
        have hn := not_or.1 hi
        simp only [ne_eq, hiw, hiℓ, not_false_eq_true, true_and]
        constructor
        · intro hj
          refine ⟨fun h => hn.1 ?_, fun h => hn.2 ?_, hj⟩
          · exact (t.mem_nbrs_comm i w₂).1 (h ▸ hj)
          · exact (t.mem_nbrs_comm i ℓ₂).1 (h ▸ hj)
        · exact fun h => h.2.2

/-- The residues after the fusion: the leg `ℓ₁` carries the sum of the two leg
    residues, `w₂` and `ℓ₂` carry `0`. -/
def gadgetFusePhases (t : SpGraph m n) (ℓ₁ w₂ ℓ₂ : ℕ) : Array (Fin 8) :=
  ((t.phases.setIfInBounds (w₂ - (m + n)) 0).setIfInBounds (ℓ₂ - (m + n)) 0).setIfInBounds
    (ℓ₁ - (m + n)) (t.resAt ℓ₁ + t.resAt ℓ₂)

/-- **Fuse two gadgets on the lists**: `ℓ₁` takes the sum of the two leg
    residues, and the hub `w₂` and the leg `ℓ₂` are isolated at residue `0`. -/
def gadgetFuseApplyS (t : SpGraph m n) (ℓ₁ w₂ ℓ₂ : ℕ) : SpGraph m n where
  numInterior := t.numInterior
  phases := t.gadgetFusePhases ℓ₁ w₂ ℓ₂
  rows := t.gadgetFuseRows w₂ ℓ₂
  phases_size := by simp [gadgetFusePhases, t.phases_size]
  rows_size := by
    rw [gadgetFuseRows, Array.size_setIfInBounds, Array.size_setIfInBounds,
      size_foldl_setIfInBounds, t.rows_size]
  symm := fun i j => by
    rw [mem_gadgetFuseRows, mem_gadgetFuseRows, t.mem_nbrs_comm i j]
    tauto
  irrefl := fun i h => t.not_mem_nbrs_self i ((t.mem_gadgetFuseRows w₂ ℓ₂ i i).1 h).2.2.2.2

lemma nbrs_gadgetFuseApplyS (t : SpGraph m n) (ℓ₁ w₂ ℓ₂ i : ℕ) :
    (t.gadgetFuseApplyS ℓ₁ w₂ ℓ₂).nbrs i = (t.gadgetFuseRows w₂ ℓ₂).getD i [] := by
  unfold SpGraph.nbrs gadgetFuseApplyS
  dsimp only

/-- **The list fusion is the residue fusion.** -/
theorem toRes_gadgetFuseApplyS (t : SpGraph m n) {ℓ₁ w₂ ℓ₂ : ℕ}
    (hℓ₁ : ℓ₁ < m + n + t.numInterior) (hw₂ : w₂ < m + n + t.numInterior)
    (hℓ₂ : ℓ₂ < m + n + t.numInterior) (hm₁ : m + n ≤ ℓ₁) (hm₂ : m + n ≤ w₂)
    (hm₃ : m + n ≤ ℓ₂) :
    (t.gadgetFuseApplyS ℓ₁ w₂ ℓ₂).toRes = gadgetFuseR t.toRes ⟨ℓ₁, hℓ₁⟩ ⟨w₂, hw₂⟩ ⟨ℓ₂, hℓ₂⟩ := by
  refine ResGraph.mk_eq_mk (N := t.numInterior) ?_ ?_
  · funext i
    have hr₁ : residueAt t.toRes (⟨ℓ₁, hℓ₁⟩ : Fin (m + n + t.toRes.numInterior)) = t.resAt ℓ₁ :=
      residueAt_toRes t _ hm₁
    have hr₂ : residueAt t.toRes (⟨ℓ₂, hℓ₂⟩ : Fin (m + n + t.toRes.numInterior)) = t.resAt ℓ₂ :=
      residueAt_toRes t _ hm₃
    show (t.gadgetFusePhases ℓ₁ w₂ ℓ₂).getD i.val 0 =
      if m + n + i.val = ℓ₁ then
        residueAt t.toRes (⟨ℓ₁, hℓ₁⟩ : Fin (m + n + t.toRes.numInterior)) +
          residueAt t.toRes (⟨ℓ₂, hℓ₂⟩ : Fin (m + n + t.toRes.numInterior))
      else if m + n + i.val = w₂ ∨ m + n + i.val = ℓ₂ then 0 else t.phases.getD i.val 0
    rw [hr₁, hr₂]
    have hi : i.val < t.numInterior := i.isLt
    simp only [gadgetFusePhases, Array.getD_eq_getD_getElem?, Array.size_setIfInBounds,
      Array.getElem?_setIfInBounds, t.phases_size]
    split_ifs <;> first | rfl | omega
  · funext i j
    have key : ∀ a b : ℕ, decide (b ∈ (t.gadgetFuseRows w₂ ℓ₂).getD a []) =
        if a = w₂ ∨ b = w₂ ∨ a = ℓ₂ ∨ b = ℓ₂ then false else decide (b ∈ t.nbrs a) := by
      intro a b
      rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_gadgetFuseRows]
      split_ifs with h <;> simp <;> tauto
    simp only [nbrs_gadgetFuseApplyS]
    refine (key i.val j.val).trans ?_
    unfold gadgetFuseAdjR
    by_cases h : i.val = w₂ ∨ j.val = w₂ ∨ i.val = ℓ₂ ∨ j.val = ℓ₂
    · rw [ite_eq_left h, ite_eq_left]
      rcases h with h | h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
    · rw [ite_eq_right h, ite_eq_right]
      · rfl
      · rintro (h' | h' | h' | h')
        · exact h (Or.inl (congrArg Fin.val h'))
        · exact h (Or.inr (Or.inl (congrArg Fin.val h')))
        · exact h (Or.inr (Or.inr (Or.inl (congrArg Fin.val h'))))
        · exact h (Or.inr (Or.inr (Or.inr (congrArg Fin.val h'))))

/-! ### The fusion test on the lists -/

/-- Whether a list names `w` and nothing else. -/
def onlyB (l : List ℕ) (w : ℕ) : Bool := !l.isEmpty && l.all (fun z => decide (z = w))

lemma onlyB_iff (l : List ℕ) (w : ℕ) : onlyB l w = true ↔ ∀ z, z ∈ l ↔ z = w := by
  simp only [onlyB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩ z
    exact ⟨h z, fun hz => hz ▸ (h a ha) ▸ ha⟩
  · intro h
    exact ⟨⟨w, (h w).2 rfl⟩, fun z hz => (h z).1 hz⟩

/-- `x`'s neighbours are `w` alone exactly when its list names `w` alone. -/
lemma nbrList_toRes_eq_singleton (t : SpGraph m n) (ℓ w : Fin (m + n + t.toRes.numInterior)) :
    nbrList t.toRes ℓ = [w] ↔ ∀ z, z ∈ t.nbrs ℓ.val ↔ z = w.val := by
  have hmem : ∀ z : Fin (m + n + t.toRes.numInterior),
      z ∈ nbrList t.toRes ℓ ↔ z.val ∈ t.nbrs ℓ.val :=
    fun z => (mem_nbrList t.toRes ℓ z).trans
      (show decide (z.val ∈ t.nbrs ℓ.val) = true ↔ _ from decide_eq_true_iff)
  constructor
  · intro h z
    constructor
    · intro hz
      have := (hmem (⟨z, t.lt_of_mem hz⟩ : Fin (m + n + t.toRes.numInterior))).2 hz
      rw [h, List.mem_singleton] at this
      exact congrArg Fin.val this
    · rintro rfl
      exact (hmem w).1 (by rw [h]; exact List.mem_singleton_self w)
  · intro h
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (nodup_nbrList t.toRes ℓ)
      (List.nodup_singleton w)).2 fun z => ?_)
    rw [hmem, h, List.mem_singleton, Fin.ext_iff]

/-- The fusion test, reading only the lists of the four vertices: interior
    hubs at residue `0`, each leg listing its hub alone, the four distinct where
    the rule requires it, and the two hubs listing the same vertices apart from
    the legs. -/
def gadgetFuseSiteS (t : SpGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : ℕ) : Bool :=
  decide (m + n ≤ w₁) && decide (m + n ≤ w₂) &&
    decide (m + n ≤ ℓ₁) && decide (m + n ≤ ℓ₂) &&
    decide (t.resAt w₁ = 0) && decide (t.resAt w₂ = 0) &&
    onlyB (t.nbrs ℓ₁) w₁ && onlyB (t.nbrs ℓ₂) w₂ &&
    decide (w₁ ≠ w₂) && decide (ℓ₁ ≠ ℓ₂) && decide (w₁ ≠ ℓ₂) && decide (w₂ ≠ ℓ₁) &&
    ((t.nbrs w₁).all (fun z => decide (z = ℓ₁) || decide (z = ℓ₂) || decide (z ∈ t.nbrs w₂)) &&
      (t.nbrs w₂).all (fun z => decide (z = ℓ₁) || decide (z = ℓ₂) || decide (z ∈ t.nbrs w₁)))

/-- The hub comparison over all vertices is the comparison over the two hub
    lists. -/
lemma all_finRange_hubs (t : SpGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : Fin (m + n + t.toRes.numInterior)) :
    (List.finRange (m + n + t.toRes.numInterior)).all
        (fun z => decide (z = ℓ₁) || decide (z = ℓ₂) || decide (t.toRes.adj w₁ z = t.toRes.adj w₂ z)) =
      ((t.nbrs w₁.val).all
          (fun z => decide (z = ℓ₁.val) || decide (z = ℓ₂.val) || decide (z ∈ t.nbrs w₂.val)) &&
        (t.nbrs w₂.val).all
          (fun z => decide (z = ℓ₁.val) || decide (z = ℓ₂.val) || decide (z ∈ t.nbrs w₁.val))) := by
  have hadj : ∀ a b : Fin (m + n + t.toRes.numInterior),
      t.toRes.adj a b = decide (b.val ∈ t.nbrs a.val) := fun _ _ => rfl
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.mem_finRange, true_implies, hadj, decide_eq_decide, Fin.ext_iff]
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases h ⟨z, t.lt_of_mem hz⟩ with (h1 | h1) | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (h1.1 hz)
    · rcases h ⟨z, t.lt_of_mem hz⟩ with (h1 | h1) | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (h1.2 hz)
  · rintro ⟨h1, h2⟩ z
    by_cases hz : z.val = ℓ₁.val ∨ z.val = ℓ₂.val
    · exact Or.inl hz
    · refine Or.inr ⟨fun hz1 => ?_, fun hz2 => ?_⟩
      · rcases h1 _ hz1 with h | h
        · exact absurd h hz
        · exact h
      · rcases h2 _ hz2 with h | h
        · exact absurd h hz
        · exact h

/-- **The list test is the fusion test.** -/
theorem gadgetFuseSiteB_toRes (t : SpGraph m n)
    (w₁ ℓ₁ w₂ ℓ₂ : Fin (m + n + t.toRes.numInterior)) :
    gadgetFuseSiteB t.toRes w₁ ℓ₁ w₂ ℓ₂ = t.gadgetFuseSiteS w₁.val ℓ₁.val w₂.val ℓ₂.val := by
  have e₁ : decide (nbrList t.toRes ℓ₁ = [w₁]) = onlyB (t.nbrs ℓ₁.val) w₁.val := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, onlyB_iff, nbrList_toRes_eq_singleton]
  have e₂ : decide (nbrList t.toRes ℓ₂ = [w₂]) = onlyB (t.nbrs ℓ₂.val) w₂.val := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, onlyB_iff, nbrList_toRes_eq_singleton]
  rw [gadgetFuseSiteB, gadgetFuseSiteS, all_finRange_hubs, e₁, e₂]
  by_cases h₁ : m + n ≤ w₁.val
  · by_cases h₂ : m + n ≤ w₂.val
    · rw [residueAt_toRes t w₁ h₁, residueAt_toRes t w₂ h₂]
      simp only [ne_eq, Fin.ext_iff]
    · simp [h₂]
  · simp [h₁]

lemma gadgetFuseSiteS_spec (t : SpGraph m n) {w₁ ℓ₁ w₂ ℓ₂ : ℕ}
    (h : t.gadgetFuseSiteS w₁ ℓ₁ w₂ ℓ₂ = true) :
    w₁ < m + n + t.numInterior ∧ ℓ₁ < m + n + t.numInterior ∧
      w₂ < m + n + t.numInterior ∧ ℓ₂ < m + n + t.numInterior ∧
      m + n ≤ ℓ₁ ∧ m + n ≤ w₂ ∧ m + n ≤ ℓ₂ := by
  simp only [gadgetFuseSiteS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hm₂⟩, hm₁⟩, hm₃⟩, -⟩, -⟩, o₁⟩, o₂⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  have a₁ : w₁ ∈ t.nbrs ℓ₁ := ((onlyB_iff _ _).1 o₁ w₁).2 rfl
  have a₂ : w₂ ∈ t.nbrs ℓ₂ := ((onlyB_iff _ _).1 o₂ w₂).2 rfl
  exact ⟨t.lt_of_mem a₁, t.lt_of_mem ((t.mem_nbrs_comm _ _).1 a₁), t.lt_of_mem a₂,
    t.lt_of_mem ((t.mem_nbrs_comm _ _).1 a₂), hm₁, hm₂, hm₃⟩

/-- Fuse the gadgets `(w₁, ℓ₁)` and `(w₂, ℓ₂)` when the list test passes. -/
def gadgetFuseStepS (t : SpGraph m n) (q : (ℕ × ℕ) × (ℕ × ℕ)) : SpGraph m n :=
  if t.gadgetFuseSiteS q.1.1 q.1.2 q.2.1 q.2.2 then t.gadgetFuseApplyS q.1.2 q.2.1 q.2.2 else t

/-- **The list step is `gadgetFuseStep`.** -/
theorem toRes_gadgetFuseStepS (t : SpGraph m n) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    (t.gadgetFuseStepS q).toRes = gadgetFuseStep t.toRes q := by
  rw [gadgetFuseStepS, gadgetFuseStep]
  by_cases hs : t.gadgetFuseSiteS q.1.1 q.1.2 q.2.1 q.2.2 = true
  · obtain ⟨h1, h2, h3, h4, m2, m3, m4⟩ := t.gadgetFuseSiteS_spec hs
    rw [ite_eq_left hs, dite_eq_left (show q.1.1 < m + n + t.toRes.numInterior ∧
      q.1.2 < m + n + t.toRes.numInterior ∧ q.2.1 < m + n + t.toRes.numInterior ∧
      q.2.2 < m + n + t.toRes.numInterior from ⟨h1, h2, h3, h4⟩),
      ite_eq_left ((gadgetFuseSiteB_toRes t ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ ⟨_, h4⟩).trans hs)]
    exact t.toRes_gadgetFuseApplyS h2 h3 h4 m2 m3 m4
  · rw [ite_eq_right hs]
    split_ifs with h hb
    · exact absurd ((gadgetFuseSiteB_toRes t _ _ _ _).symm.trans hb) hs
    · rfl
    · rfl

/-! ## Pivoting behind a gadget and behind the boundary -/

/-- Gadgetize `p.2` and pivot on the edge from `p.1` to it, when the pivot's
    list test passes on the gadgetized lists. -/
def pivotGadgetStepS (t : SpGraph m n) (p : ℕ × ℕ) : SpGraph m n :=
  if h : p.1 < m + n + t.numInterior ∧ p.2 < m + n + t.numInterior ∧ m + n ≤ p.2 then
    if (t.gadgetizeApplyS p.2 h.2.1).pivotSiteS p.1 p.2 then
      (t.gadgetizeApplyS p.2 h.2.1).pivotApplyS p.1 p.2
    else t
  else t

/-- **The list step is `pivotGadgetStep`.** -/
theorem toRes_pivotGadgetStepS (t : SpGraph m n) (p : ℕ × ℕ) :
    (t.pivotGadgetStepS p).toRes = pivotGadgetStep t.toRes p := by
  rw [pivotGadgetStepS, pivotGadgetStep]
  by_cases h : p.1 < m + n + t.numInterior ∧ p.2 < m + n + t.numInterior ∧ m + n ≤ p.2
  · rw [dite_eq_left h, dite_eq_left (show p.1 < m + n + t.toRes.numInterior ∧
      p.2 < m + n + t.toRes.numInterior ∧ m + n ≤ p.2 from h)]
    have hs := t.toRes_gadgetizeApplyS h.2.1 h.2.2
    generalize t.gadgetizeApplyS p.2 h.2.1 = s at hs ⊢
    have hn : s.numInterior = t.numInterior + 2 := congrArg ResGraph.numInterior hs
    have h1 : p.1 < m + n + s.toRes.numInterior := by rw [toRes_numInterior]; omega
    have h2 : p.2 < m + n + s.toRes.numInterior := by rw [toRes_numInterior]; omega
    obtain ⟨hB, hP⟩ := pivot_congr_of_eq hs h1 h2
      (gadgetCastR t.toRes ⟨p.2, h.2.1⟩ ⟨p.1, h.1⟩).isLt
      (gadgetCastR t.toRes ⟨p.2, h.2.1⟩ ⟨p.2, h.2.1⟩).isLt
    have hT : s.pivotSiteS p.1 p.2 = isPivotSiteB (gadgetizeR t.toRes ⟨p.2, h.2.1⟩)
        (gadgetCastR t.toRes ⟨p.2, h.2.1⟩ ⟨p.1, h.1⟩)
        (gadgetCastR t.toRes ⟨p.2, h.2.1⟩ ⟨p.2, h.2.1⟩) :=
      (isPivotSiteB_toRes s ⟨p.1, h1⟩ ⟨p.2, h2⟩).symm.trans hB
    rw [hT]
    split_ifs
    · rw [toRes_pivotApplyS s p.1 p.2 h1 h2]
      exact hP
    · rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ (p.1 < m + n + t.toRes.numInterior ∧
      p.2 < m + n + t.toRes.numInterior ∧ m + n ≤ p.2) from h)]

/-- The list subdivision of an edge is `boundarySplitR`. -/
lemma toRes_extendApplyS (t : SpGraph m n) {x y : ℕ} (h : y ∈ t.nbrs x) :
    (t.extendApplyS x y h).toRes = boundarySplitR t.toRes
      ⟨x, t.lt_of_mem ((t.mem_nbrs_comm x y).1 h)⟩ ⟨y, t.lt_of_mem h⟩ := by
  have e := t.toRes_extendS x y
  rw [extendS, dite_eq_left h, extendResidueNat,
    dite_eq_left (show x < m + n + t.toRes.numInterior ∧ y < m + n + t.toRes.numInterior from
      ⟨t.lt_of_mem ((t.mem_nbrs_comm x y).1 h), t.lt_of_mem h⟩),
    ite_eq_left (show t.toRes.adj ⟨x, _⟩ ⟨y, _⟩ = true from decide_eq_true h)] at e
  exact e

/-- Subdivide the edge `p` and pivot on the edge from the second fresh vertex to
    `p.2`, when the pivot's list test passes on the subdivided lists. -/
def pivotBoundaryStepS (t : SpGraph m n) (p : ℕ × ℕ) : SpGraph m n :=
  if h : p.2 ∈ t.nbrs p.1 then
    if (t.extendApplyS p.1 p.2 h).pivotSiteS (m + n + t.numInterior + 1) p.2 then
      (t.extendApplyS p.1 p.2 h).pivotApplyS (m + n + t.numInterior + 1) p.2
    else t
  else t

/-- **The list step is `pivotBoundaryStep`.** -/
theorem toRes_pivotBoundaryStepS (t : SpGraph m n) (p : ℕ × ℕ) :
    (t.pivotBoundaryStepS p).toRes = pivotBoundaryStep t.toRes p := by
  rw [pivotBoundaryStepS, pivotBoundaryStep]
  by_cases h : p.2 ∈ t.nbrs p.1
  · have hx : p.1 < m + n + t.numInterior := t.lt_of_mem ((t.mem_nbrs_comm _ _).1 h)
    have hy : p.2 < m + n + t.numInterior := t.lt_of_mem h
    rw [dite_eq_left h, dite_eq_left (show p.1 < m + n + t.toRes.numInterior ∧
      p.2 < m + n + t.toRes.numInterior from ⟨hx, hy⟩),
      dite_eq_left (show t.toRes.adj ⟨p.1, hx⟩ ⟨p.2, hy⟩ = true from decide_eq_true h)]
    have hs := t.toRes_extendApplyS h
    generalize t.extendApplyS p.1 p.2 h = s at hs ⊢
    have hn : s.numInterior = t.numInterior + 2 := congrArg ResGraph.numInterior hs
    have h1 : m + n + t.numInterior + 1 < m + n + s.toRes.numInterior := by
      rw [toRes_numInterior]; omega
    have h2 : p.2 < m + n + s.toRes.numInterior := by rw [toRes_numInterior]; omega
    obtain ⟨hB, hP⟩ := pivot_congr_of_eq hs h1 h2
      (splitSnd t.toRes ⟨p.1, hx⟩ ⟨p.2, hy⟩).isLt
      (splitCast t.toRes ⟨p.1, hx⟩ ⟨p.2, hy⟩ ⟨p.2, hy⟩).isLt
    have hT : s.pivotSiteS (m + n + t.numInterior + 1) p.2 =
        isPivotSiteB (boundarySplitR t.toRes ⟨p.1, hx⟩ ⟨p.2, hy⟩)
          (splitSnd t.toRes ⟨p.1, hx⟩ ⟨p.2, hy⟩)
          (splitCast t.toRes ⟨p.1, hx⟩ ⟨p.2, hy⟩ ⟨p.2, hy⟩) :=
      (isPivotSiteB_toRes s ⟨_, h1⟩ ⟨p.2, h2⟩).symm.trans hB
    rw [hT]
    split_ifs
    · rw [toRes_pivotApplyS s _ p.2 h1 h2]
      exact hP
    · rfl
  · rw [dite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (of_decide_eq_true h2) h

/-! ## Batches -/

/-- Fuse at each entry of a list, in order. -/
def gadgetFuseBatchS (t : SpGraph m n) (qs : List ((ℕ × ℕ) × (ℕ × ℕ))) : SpGraph m n :=
  qs.foldl gadgetFuseStepS t

theorem toRes_gadgetFuseBatchS (t : SpGraph m n) (qs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    (t.gadgetFuseBatchS qs).toRes = gadgetFuseBatch t.toRes qs := by
  induction qs generalizing t with
  | nil => rfl
  | cons q rest ih =>
    show ((t.gadgetFuseStepS q).gadgetFuseBatchS rest).toRes =
      gadgetFuseBatch (flattenR (gadgetFuseStep t.toRes q)) rest
    rw [flattenR_eq, ih, toRes_gadgetFuseStepS]

/-- Pivot behind a gadget at each pair of a list, in order. -/
def pivotGadgetBatchS (t : SpGraph m n) (ps : List (ℕ × ℕ)) : SpGraph m n :=
  ps.foldl pivotGadgetStepS t

theorem toRes_pivotGadgetBatchS (t : SpGraph m n) (ps : List (ℕ × ℕ)) :
    (t.pivotGadgetBatchS ps).toRes = pivotGadgetBatch t.toRes ps := by
  induction ps generalizing t with
  | nil => rfl
  | cons p rest ih =>
    show ((t.pivotGadgetStepS p).pivotGadgetBatchS rest).toRes =
      pivotGadgetBatch (flattenR (pivotGadgetStep t.toRes p)) rest
    rw [flattenR_eq, ih, toRes_pivotGadgetStepS]

/-- Pivot behind each edge of a list, in order. -/
def pivotBoundaryBatchS (t : SpGraph m n) (ps : List (ℕ × ℕ)) : SpGraph m n :=
  ps.foldl pivotBoundaryStepS t

theorem toRes_pivotBoundaryBatchS (t : SpGraph m n) (ps : List (ℕ × ℕ)) :
    (t.pivotBoundaryBatchS ps).toRes = pivotBoundaryBatch t.toRes ps := by
  induction ps generalizing t with
  | nil => rfl
  | cons p rest ih =>
    show ((t.pivotBoundaryStepS p).pivotBoundaryBatchS rest).toRes =
      pivotBoundaryBatch (flattenR (pivotBoundaryStep t.toRes p)) rest
    rw [flattenR_eq, ih, toRes_pivotBoundaryStepS]

/-! ## Finding the sites

The searches read each list in ascending order, so they visit candidates in the
order in which `ZXGadgetRes` reads its rows. -/

/-- The neighbours of `a` in ascending order. -/
def sortedNbrs (t : SpGraph m n) (a : ℕ) : List ℕ :=
  (t.nbrs a).mergeSort (fun x y => decide (x ≤ y))

/-- Each interior leg listing a single interior residue-`0` hub, paired with the
    hub's other neighbours in ascending order. -/
def gadgetKeysS (t : SpGraph m n) : List ((ℕ × ℕ) × List ℕ) :=
  (List.range' (m + n) t.numInterior).filterMap fun ℓ =>
    match t.nbrs ℓ with
    | [w] =>
      if m + n ≤ w ∧ t.resAt w = 0 then
        some ((w, ℓ), (t.sortedNbrs w).filter (fun z => z != ℓ))
      else none
    | _ => none

/-- The pairs of gadgets to fuse in one pass, no two sharing a vertex. -/
def gadgetFuseSitesS (t : SpGraph m n) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  findGadgetFuseSitesFrom t.gadgetKeysS []

/-- The edges from an interior residue-`0` vertex, all of whose neighbours are
    interior with at least two neighbours, to an interior non-Clifford
    neighbour with at least two neighbours. -/
def pivotGadgetCandidatesS (t : SpGraph m n) : List (ℕ × ℕ) :=
  (List.range' (m + n) t.numInterior).flatMap fun u =>
    if t.resAt u = 0 ∧
        (t.nbrs u).all (fun z => decide (m + n ≤ z) && decide (2 ≤ (t.nbrs z).length)) then
      ((t.sortedNbrs u).filter (fun v => decide (m + n ≤ v) &&
        !decide (IsCliffordResidue (t.resAt v)) && decide (2 ≤ (t.nbrs v).length))).map
          (fun v => (u, v))
    else []

/-- Mark every vertex of a list. -/
def markListed (claimed : Array Bool) (vs : List ℕ) : Array Bool :=
  vs.foldl (fun c w => c.setIfInBounds w true) claimed

/-- Scan the candidate edges, keeping one whose endpoints and their neighbours
    are unmarked and marking all of them. -/
def pivotGadgetSitesFromS (t : SpGraph m n) : List (ℕ × ℕ) → Array Bool → List (ℕ × ℕ)
  | [], _ => []
  | p :: rest, claimed =>
    if claimed.getD p.1 false || claimed.getD p.2 false ||
        (t.nbrs p.1 ++ t.nbrs p.2).any (fun z => claimed.getD z false) then
      t.pivotGadgetSitesFromS rest claimed
    else
      p :: t.pivotGadgetSitesFromS rest
        (markListed claimed (p.1 :: p.2 :: (t.nbrs p.1 ++ t.nbrs p.2)))

/-- The pivot-gadget edges to fire in one pass, with pairwise disjoint touched
    vertex sets. -/
def pivotGadgetSitesS (t : SpGraph m n) : List (ℕ × ℕ) :=
  t.pivotGadgetSitesFromS t.pivotGadgetCandidatesS
    (Array.replicate (m + n + t.numInterior) false)

/-- Every edge with a boundary endpoint, the interior end ascending. -/
def boundarySitesS (t : SpGraph m n) : List (ℕ × ℕ) :=
  (List.range (m + n)).flatMap fun a => (t.sortedNbrs a).map fun b => (a, b)

/-! ## The pass and the loop -/

/-- **One gadget pass on the lists**: the fusion sites, then the pivot-gadget
    sites, then rounds of the Clifford worklist loops, at most the vertex count
    plus one of them. -/
def gadgetPassS (k : ℕ) (t : SpGraph m n) : SpGraph m n :=
  let t₁ := t.gadgetFuseBatchS t.gadgetFuseSitesS
  let t₂ := t₁.pivotGadgetBatchS t₁.pivotGadgetSitesS
  roundsS k (m + n + t₂.numInterior + 1) t₂

/-- **A pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetPassS (k : ℕ) (t : SpGraph m n) :
    GraphEquiv (graphDenote (t.gadgetPassS k).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  refine GraphEquiv.trans (graphEquiv_roundsS _ _ _) ?_
  rw [toRes_pivotGadgetBatchS, toRes_gadgetFuseBatchS]
  exact GraphEquiv.trans (graphEquiv_pivotGadgetBatch _ _) (graphEquiv_gadgetFuseBatch _ _)

/-- **A pass does not raise the T-count.** -/
theorem tCount_gadgetPassS_le (k : ℕ) (t : SpGraph m n) :
    tCount (t.gadgetPassS k).toRes ≤ tCount t.toRes := by
  refine (tCount_roundsS_le _ _ _).trans ?_
  rw [toRes_pivotGadgetBatchS, toRes_gadgetFuseBatchS]
  exact (tCount_pivotGadgetBatch_le _ _).trans (tCount_gadgetFuseBatch_le _ _)

/-- **Gadget passes until neither search finds a site**, or the pass budget
    runs out. `c` is the fuel each pass gives the Clifford loops; `k` counts
    passes. -/
def gadgetLoopS (c : ℕ) : ℕ → SpGraph m n → SpGraph m n
  | 0, t => t
  | k + 1, t =>
    match t.gadgetFuseSitesS, t.pivotGadgetSitesS with
    | [], [] => t
    | _, _ => gadgetLoopS c k (t.gadgetPassS c)

/-- **The loop preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetLoopS (c k : ℕ) (t : SpGraph m n) :
    GraphEquiv (graphDenote (gadgetLoopS c k t).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction k generalizing t with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    rw [gadgetLoopS]
    split
    · exact GraphEquiv.refl _
    · exact GraphEquiv.trans (ih _) (graphEquiv_gadgetPassS c t)

/-- **The loop does not raise the T-count.** -/
theorem tCount_gadgetLoopS_le (c k : ℕ) (t : SpGraph m n) :
    tCount (gadgetLoopS c k t).toRes ≤ tCount t.toRes := by
  induction k generalizing t with
  | zero => exact le_rfl
  | succ k ih =>
    rw [gadgetLoopS]
    split
    · exact le_rfl
    · exact (ih _).trans (tCount_gadgetPassS_le c t)

end SpGraph

/-! ## The entries -/

/-- **One gadget pass on the lists, from and to a residue graph.** -/
def gadgetPassSparse (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  tabulate (g.toSp.gadgetPassS k).toRes

/-- **The pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetPassSparse (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (gadgetPassSparse k g).toZXGraph) (graphDenote g.toZXGraph) := by
  have h := SpGraph.graphEquiv_gadgetPassS k g.toSp
  rw [toRes_toSp] at h
  rw [gadgetPassSparse, tabulate_eq]
  exact h

/-- **The pass does not raise the T-count.** -/
theorem tCount_gadgetPassSparse_le (k : ℕ) (g : ResGraph m n) :
    tCount (gadgetPassSparse k g) ≤ tCount g := by
  have h := SpGraph.tCount_gadgetPassS_le k g.toSp
  rw [toRes_toSp] at h
  rw [gadgetPassSparse, tCount_tabulate]
  exact h

/-- **The gadget reduction on the lists**, in the order of `reduceGadgets`:
    boundary extension and rounds of the Clifford loops, a pivot behind each
    boundary edge, gadget passes, then identity removal over a worklist of all
    vertices. `c` is the Clifford fuel and `k` the pass budget. -/
def reduceGadgetsFromSp (c k : ℕ) (t₀ : SpGraph m n) : ResGraph m n :=
  let t₁ := t₀.insulateS (boundaryEdges t₀.toRes)
  let t₂ := SpGraph.roundsS c (m + n + t₁.numInterior + 1) t₁
  let t₃ := t₂.pivotBoundaryBatchS t₂.boundarySitesS
  let t₄ := SpGraph.gadgetLoopS c k t₃
  tabulate (SpGraph.fuseLoopS (c * (m + n + t₄.numInterior + 1)) t₄
    (List.range (m + n + t₄.numInterior))).toRes

/-- **The reduction preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reduceGadgetsFromSp (c k : ℕ) (t : SpGraph m n) :
    GraphEquiv (graphDenote (reduceGadgetsFromSp c k t).toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  rw [reduceGadgetsFromSp, tabulate_eq]
  refine GraphEquiv.trans (SpGraph.graphEquiv_fuseLoopS _ _ _) ?_
  refine GraphEquiv.trans (SpGraph.graphEquiv_gadgetLoopS _ _ _) ?_
  rw [SpGraph.toRes_pivotBoundaryBatchS]
  refine GraphEquiv.trans (graphEquiv_pivotBoundaryBatch _ _) ?_
  refine GraphEquiv.trans (SpGraph.graphEquiv_roundsS _ _ _) ?_
  rw [SpGraph.toRes_insulateS, graphDenote_insulateResidue]

/-- **The reduction does not raise the T-count.** -/
theorem tCount_reduceGadgetsFromSp_le (c k : ℕ) (t : SpGraph m n) :
    tCount (reduceGadgetsFromSp c k t) ≤ tCount t.toRes := by
  rw [reduceGadgetsFromSp, tCount_tabulate]
  refine (SpGraph.tCount_fuseLoopS_le _ _ _).trans ?_
  refine (SpGraph.tCount_gadgetLoopS_le _ _ _).trans ?_
  rw [SpGraph.toRes_pivotBoundaryBatchS]
  refine (tCount_pivotBoundaryBatch_le _ _).trans ?_
  refine (SpGraph.tCount_roundsS_le _ _ _).trans (le_of_eq ?_)
  rw [SpGraph.toRes_insulateS, tCount_insulateResidue]

namespace Builder

open CatCrypt.Quantum.QCircuit

/-- **The front on neighbour lists, then the gadget reduction on the lists.** -/
def reduceGadgetsCircuit (c k : ℕ) (circ : Circuit n) : Option (ResGraph n n) :=
  (circuitToSpGraph circ).map (reduceGadgetsFromSp c k)

lemma circuitToResGraph_of_reduceGadgetsCircuit {c k : ℕ} {circ : Circuit n}
    {r : ResGraph n n} (h : reduceGadgetsCircuit c k circ = some r) :
    ∃ t : SpGraph n n, circuitToResGraph circ = some t.toRes ∧ r = reduceGadgetsFromSp c k t := by
  rw [reduceGadgetsCircuit, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, by rw [← map_toRes_circuitToSpGraph, ht]; rfl, rfl⟩

/-- **The circuit entry preserves the circuit's denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reduceGadgetsCircuit {c k : ℕ} {circ : Circuit n} {r : ResGraph n n}
    (h : reduceGadgetsCircuit c k circ = some r) :
    GraphEquiv (graphDenote r.toZXGraph) (graphDenote (circuitToGraph circ)) := by
  obtain ⟨t, hs, rfl⟩ := circuitToResGraph_of_reduceGadgetsCircuit h
  rw [← graphDenote_circuitToResGraph circ _ hs]
  exact graphEquiv_reduceGadgetsFromSp c k t

/-- **The circuit entry does not raise the T-count of `circuitToResGraph`.** -/
theorem tCount_reduceGadgetsCircuit_le {c k : ℕ} {circ : Circuit n} {r : ResGraph n n}
    (h : reduceGadgetsCircuit c k circ = some r) :
    ∃ s, circuitToResGraph circ = some s ∧ tCount r ≤ tCount s := by
  obtain ⟨t, hs, rfl⟩ := circuitToResGraph_of_reduceGadgetsCircuit h
  exact ⟨_, hs, tCount_reduceGadgetsFromSp_le c k t⟩

end Builder

end CatCrypt.Quantum.ZXGraph
