/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXBuilderFlow

/-!
# Generalised flow

A causal flow gives each non-output one successor. Generalised flow gives it a
correction *set*, and reads the set through its odd neighbourhood: the vertices
with an odd number of neighbours in it. The conditions are the same three, with
`Odd(g(v))` in place of the successor's neighbourhood.

The weaker condition is what the graph rewrites preserve. Local complementation
does not in general keep a causal flow — the successor is a single vertex and
complementing changes which one it would have to be — so a development that
stops at `CausalFlow` cannot follow a graph through the reduction.

`CausalFlow.toGflow` is the comparison: a causal flow is the generalised flow
whose correction sets are singletons, and the odd neighbourhood of a singleton
is that vertex's neighbourhood, so the three conditions match one for one.

The flow is stated over a bare adjacency at a fixed vertex count rather than over
a `ZXGraph`, for the same reason `BuilderFlow` is stated at ℕ indices: a rewrite
produces a graph whose index type is only definitionally the original's, and
`totalVertices` is semireducible, so nothing indexed by the graph can be rewritten
across a rewrite. An adjacency at a fixed `Fin N` can.

The flow is also relative to a set of live vertices. `localComplementShift`
isolates the vertex it acts on rather than deleting it, and an isolated
non-output lies in no odd neighbourhood, so a flow on all vertices does not exist
after one step — `not_mem_live_of_neighbours_empty` is that observation.

## Main definitions

* `nbrs`, `oddNbrs` — the neighbourhood, and the vertices with an odd number of
  neighbours in a set, over a bare adjacency.
* `GflowAdj` — a correction set for every live non-output, with its numbering.
* `GflowOn`, `Gflow` — the same over a `ZXGraph`.

## Main results

* `oddNbrs_symmDiff` — the odd neighbourhood is linear over `GF(2)`, which is
  what carries a flow along a rewrite.
* `mem_oddNbrs_singleton` — a singleton's odd neighbourhood is that vertex's
  neighbourhood.
* `CausalFlow.toGflow` — a causal flow is a generalised flow.
* `gflow_circuitToGraph` — every circuit's graph carries one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-! ## Parity of a symmetric difference

The odd neighbourhood is linear over `GF(2)`, which is what makes a gflow
transportable along a rewrite: a rewrite changes the correction sets by a
symmetric difference, and the conditions are read through `Odd`. -/

open scoped symmDiff

lemma card_symmDiff_add {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h : s ∆ t = (s ∪ t) \ (s ∩ t) := by ext x; simp [Finset.mem_symmDiff]; tauto
  have hi : (s ∩ t) ∩ (s ∪ t) = s ∩ t := by ext x; simp
  rw [h, Finset.card_sdiff, hi]
  have := Finset.card_union_add_card_inter s t
  have h2 : (s ∩ t).card ≤ (s ∪ t).card :=
    Finset.card_le_card (fun x hx => Finset.mem_union_left _ (Finset.mem_inter.1 hx).1)
  omega

lemma odd_card_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Odd (s ∆ t).card ↔ (Odd s.card ↔ ¬ Odd t.card) := by
  have := card_symmDiff_add s t
  simp only [Nat.odd_iff] at *
  omega

lemma inter_symmDiff_left {α : Type*} [DecidableEq α] (s t u : Finset α) :
    (s ∆ t) ∩ u = (s ∩ u) ∆ (t ∩ u) := by
  ext x; simp [Finset.mem_symmDiff]; tauto

/-! ## Neighbourhoods of a bare adjacency -/

variable {N : ℕ}

/-- The neighbour set of `v` under `adj`. -/
def nbrs (adj : Fin N → Fin N → Bool) (v : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun w => adj v w)

@[simp] lemma mem_nbrs (adj : Fin N → Fin N → Bool) (v w : Fin N) :
    w ∈ nbrs adj v ↔ adj v w = true := by
  rw [nbrs, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ w)

/-- The vertices with an odd number of neighbours in `S`. -/
def oddNbrs (adj : Fin N → Fin N → Bool) (S : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun w => Odd (S ∩ nbrs adj w).card)

lemma mem_oddNbrs (adj : Fin N → Fin N → Bool) (S : Finset (Fin N)) (w : Fin N) :
    w ∈ oddNbrs adj S ↔ Odd (S ∩ nbrs adj w).card := by
  rw [oddNbrs, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ w)

/-- A singleton's odd neighbourhood is that vertex's neighbourhood. -/
@[simp] lemma mem_oddNbrs_singleton (adj : Fin N → Fin N → Bool) (u w : Fin N) :
    w ∈ oddNbrs adj {u} ↔ adj w u = true := by
  rw [mem_oddNbrs]
  by_cases h : adj w u = true
  · rw [Finset.singleton_inter_of_mem ((mem_nbrs adj w u).2 h), Finset.card_singleton]
    simp [h]
  · rw [Finset.singleton_inter_of_notMem (fun hc => h ((mem_nbrs adj w u).1 hc)),
      Finset.card_empty]
    simp [h]

/-- **The odd neighbourhood is linear over `GF(2)`.** -/
theorem oddNbrs_symmDiff (adj : Fin N → Fin N → Bool) (A B : Finset (Fin N)) :
    oddNbrs adj (A ∆ B) = oddNbrs adj A ∆ oddNbrs adj B := by
  ext w
  rw [mem_oddNbrs, inter_symmDiff_left, odd_card_symmDiff, Finset.mem_symmDiff, mem_oddNbrs,
    mem_oddNbrs]
  tauto

@[simp] lemma oddNbrs_empty (adj : Fin N → Fin N → Bool) : oddNbrs adj ∅ = ∅ := by
  ext w
  rw [mem_oddNbrs, Finset.empty_inter, Finset.card_empty]
  simp

/-! ## The flow -/

/-- A generalised flow over a bare adjacency, on a set of live vertices: a
    correction set for every live non-output, numbered so that a vertex precedes
    everything its correction set and that set's odd neighbourhood contain, and
    lies in its own odd neighbourhood.

    The live set is not decoration. `localComplementShift` isolates the vertex it
    acts on rather than deleting it, and an isolated non-output has an empty
    neighbourhood, so `mem_odd_self` cannot hold at it whatever the correction
    set is. A flow relative to the vertices still in play is what survives such a
    step; a flow on all of them does not exist after one. -/
structure GflowAdj (adj : Fin N → Fin N → Bool) (isOut : Fin N → Prop)
    (live : Finset (Fin N)) where
  /-- The correction set of each vertex; unconstrained off the live non-outputs. -/
  corr : Fin N → Finset (Fin N)
  /-- The order, as a numbering. -/
  ord : Fin N → ℕ
  /-- Corrections stay live. -/
  corr_subset : ∀ v, v ∈ live → ¬ isOut v → corr v ⊆ live
  /-- A live non-output precedes everything in its correction set. With no `w ≠ v`
      side condition, as in Browne–Kashefi–Mhalla–Perdrix, so a vertex is never in
      its own correction set. -/
  ord_lt_corr : ∀ v w, v ∈ live → ¬ isOut v → w ∈ corr v → ord v < ord w
  /-- A live non-output precedes everything else in that set's odd neighbourhood. -/
  ord_lt_odd : ∀ v w, v ∈ live → ¬ isOut v → w ∈ oddNbrs adj (corr v) → w ≠ v → ord v < ord w
  /-- A live non-output lies in its own correction set's odd neighbourhood. -/
  mem_odd_self : ∀ v, v ∈ live → ¬ isOut v → v ∈ oddNbrs adj (corr v)

/-- A vertex is not in its own correction set. -/
theorem not_mem_corr_self {adj : Fin N → Fin N → Bool} {isOut : Fin N → Prop}
    {live : Finset (Fin N)} (G : GflowAdj adj isOut live) (v : Fin N) (hlive : v ∈ live)
    (hv : ¬ isOut v) : v ∉ G.corr v :=
  fun hc => absurd (G.ord_lt_corr v v hlive hv hc) (lt_irrefl _)

/-- **A focused flow**: the odd neighbourhood of a correction set meets the live
    non-outputs only at the vertex it corrects. Every transformation that carries
    a flow across a rewrite needs this — it is what rules out the complemented
    vertex lying in another vertex's odd neighbourhood, and so what makes the
    branch of `oddNbrs_lcAdj` predictable. -/
def GflowAdj.IsFocused {adj : Fin N → Fin N → Bool} {isOut : Fin N → Prop}
    {live : Finset (Fin N)} (G : GflowAdj adj isOut live) : Prop :=
  ∀ v x, v ∈ live → ¬ isOut v → x ∈ live → ¬ isOut x →
    x ∈ oddNbrs adj (G.corr v) → x = v

/-- An isolated non-output blocks a flow: it lies in no odd neighbourhood, so no
    correction set can contain it. This is why `GflowAdj` carries a live set. -/
theorem not_mem_live_of_nbrs_empty {adj : Fin N → Fin N → Bool} {isOut : Fin N → Prop}
    {live : Finset (Fin N)} (G : GflowAdj adj isOut live) (v : Fin N) (hv : ¬ isOut v)
    (hn : nbrs adj v = ∅) : v ∉ live := by
  intro hlive
  have := G.mem_odd_self v hlive hv
  rw [mem_oddNbrs, hn, Finset.inter_empty, Finset.card_empty] at this
  simp at this

/-! ## Over a graph -/

namespace ZXGraph

/-- A graph's adjacency, at the index type its neighbourhoods use. -/
def adjF (g : ZXGraph m n) : Fin g.totalVertices → Fin g.totalVertices → Bool :=
  fun i j => g.adj i j

lemma nbrs_adjF (g : ZXGraph m n) (v : Fin g.totalVertices) :
    nbrs g.adjF v = g.neighbours v := rfl

end ZXGraph

/-- A generalised flow on a graph, on a set of live vertices. -/
abbrev GflowOn (g : ZXGraph m n) (live : Finset (Fin g.totalVertices)) :=
  GflowAdj g.adjF (isOutputVertex g) live

/-- A generalised flow on the whole graph. -/
abbrev Gflow (g : ZXGraph m n) := GflowOn g Finset.univ

/-- **A causal flow is a generalised flow**, with singleton correction sets. -/
def CausalFlow.toGflow {g : ZXGraph m n} (F : CausalFlow g) : Gflow g where
  corr v := {F.succ v}
  ord := F.ord
  corr_subset := by intro v _ _ w _; exact Finset.mem_univ w
  ord_lt_corr := by
    intro v w _ hv hw
    rw [Finset.mem_singleton] at hw
    rw [hw]
    exact F.ord_lt_succ v hv
  ord_lt_odd := by
    intro v w _ hv hw hwv
    rw [mem_oddNbrs_singleton] at hw
    exact F.ord_lt_of_adj_succ v w hv hwv (by rw [g.adj_symm]; exact hw)
  mem_odd_self := by
    intro v _ hv
    rw [mem_oddNbrs_singleton]
    exact F.succ_adj v hv

namespace Builder

open CatCrypt.Quantum.QCircuit

/-- **Every circuit's graph carries a generalised flow.** -/
theorem gflow_circuitToGraph (k : Circuit n) : Nonempty (Gflow (circuitToGraph k)) :=
  (causalFlow_circuitToGraph k).elim fun F => ⟨F.toGflow⟩

end Builder

end CatCrypt.Quantum.ZXGraph
