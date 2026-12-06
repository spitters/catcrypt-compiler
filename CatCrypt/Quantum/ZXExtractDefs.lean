/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXIdFuse
public import CatCrypt.Quantum.ZXGraphCircuit

/-!
# The rewrites a frontier extractor runs

A circuit's graph is built from the output side: `Builder.append` puts a fresh
spider on one wire between the old frontier and the output, and
`Builder.appendCross` puts two, joined by an edge. Extraction runs those two
steps backwards on an arbitrary graph. `unfuse` removes a frontier spider whose
only other neighbour is a single vertex `w`, reattaching the output to `w`;
`uncross` removes two such spiders at once when they are joined.

Both are stated here over `ZXGraph n n`, on which `graphDenote` is defined, in
the form the residue-level extractor's rewrites reduce to. The denotation
lemmas — the converses of `graphDenote_append` and `graphDenote_appendCross` —
are in `ZXUnfuse` and `ZXUncross`; the terminal graph's denotation is in
`ZXWires`.

## Conventions

Indices follow `graphDenote`: inputs `[0, n)`, outputs `[n, 2n)`, interior
`[2n, 2n + numInterior)`. Wire `q` has input `Builder.inVtx q = n - 1 - q` and
output `Builder.outVtx q = n + (n - 1 - q)`, and `embedGate1 n q` acts on bit
`inVtx q`.

## Main definitions

* `outV`, `inV` — the output and input vertex of a wire, as `Fin` indices.
* `unfuse` — remove one frontier spider.
* `uncross` — remove two joined frontier spiders.
* `zeroPhase` — set one interior phase to `0`.
* `IsWires` — the terminal shape: every wire is `in — f — out` with `f` at
  phase `0`, and every other interior vertex isolated at phase `0`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {n : ℕ}

/-! ## The wire ends -/

/-- The output vertex of wire `q`, at `Builder.outVtx q`. -/
def outV (g : ZXGraph n n) (q : Fin n) : Fin g.totalVertices :=
  ⟨n + (n - 1 - q.val), by
    have := q.isLt; simp only [ZXGraph.totalVertices]; omega⟩

/-- The input vertex of wire `q`, at `Builder.inVtx q`. -/
def inV (g : ZXGraph n n) (q : Fin n) : Fin g.totalVertices :=
  ⟨n - 1 - q.val, by
    have := q.isLt; simp only [ZXGraph.totalVertices]; omega⟩

@[simp] lemma outV_val (g : ZXGraph n n) (q : Fin n) :
    (outV g q).val = n + (n - 1 - q.val) := rfl

@[simp] lemma inV_val (g : ZXGraph n n) (q : Fin n) :
    (inV g q).val = n - 1 - q.val := rfl

lemma not_isInterior_outV (g : ZXGraph n n) (q : Fin n) : ¬ g.isInterior (outV g q) := by
  have := q.isLt
  show ¬ (n + (n - 1 - q.val) ≥ n + n); omega

lemma not_isInterior_inV (g : ZXGraph n n) (q : Fin n) : ¬ g.isInterior (inV g q) := by
  have := q.isLt
  show ¬ (n - 1 - q.val ≥ n + n); omega

lemma outV_injective (g : ZXGraph n n) : Function.Injective (outV g) := by
  intro q r h
  have hq := q.isLt; have hr := r.isLt
  have := congrArg Fin.val h
  simp only [outV_val] at this
  exact Fin.ext (by omega)

lemma inV_injective (g : ZXGraph n n) : Function.Injective (inV g) := by
  intro q r h
  have hq := q.isLt; have hr := r.isLt
  have := congrArg Fin.val h
  simp only [inV_val] at this
  exact Fin.ext (by omega)

lemma outV_ne_inV (g : ZXGraph n n) (q r : Fin n) : outV g q ≠ inV g r := by
  intro h
  have hq := q.isLt; have hr := r.isLt
  have := congrArg Fin.val h
  simp only [outV_val, inV_val] at this
  omega

/-! ## Removing one frontier spider -/

/-- The adjacency after `unfuse`: `f` isolated, and the output of wire `q`
    joined to `w`. The `i = j` case is folded into the first test. -/
def unfuseAdj (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (i j : Fin g.totalVertices) : Bool :=
  if i = f ∨ j = f ∨ i = j then false
  else if (i = outV g q ∧ j = w) ∨ (i = w ∧ j = outV g q) then true
  else g.adj i j

lemma unfuseAdj_symm (g : ZXGraph n n) (q : Fin n) (f w i j : Fin g.totalVertices) :
    unfuseAdj g q f w i j = unfuseAdj g q f w j i := by
  simp only [unfuseAdj]
  by_cases h1 : i = f ∨ j = f ∨ i = j
  · rw [ite_eq_left h1, ite_eq_left (by tauto : j = f ∨ i = f ∨ j = i)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (j = f ∨ i = f ∨ j = i) from fun h => h1 (by tauto))]
    by_cases h2 : (i = outV g q ∧ j = w) ∨ (i = w ∧ j = outV g q)
    · rw [ite_eq_left h2, ite_eq_left (by tauto : (j = outV g q ∧ i = w) ∨ (j = w ∧ i = outV g q))]
    · rw [ite_eq_right h2,
        ite_eq_right (show ¬ ((j = outV g q ∧ i = w) ∨ (j = w ∧ i = outV g q)) from
          fun h => h2 (by tauto)), g.adj_symm]

lemma unfuseAdj_irrefl (g : ZXGraph n n) (q : Fin n) (f w i : Fin g.totalVertices) :
    unfuseAdj g q f w i i = false := by
  simp only [unfuseAdj]
  simp

/-- **Remove a frontier spider.** `f` is isolated with phase `0`, and the output
    of wire `q`, which was `f`'s, is joined to `w`. -/
def unfuse (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices) : ZXGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = f.val then 0 else g.phase i
  adj := unfuseAdj g q f w
  adj_symm := unfuseAdj_symm g q f w
  adj_irrefl := unfuseAdj_irrefl g q f w

@[simp] lemma unfuse_numInterior (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices) :
    (unfuse g q f w).numInterior = g.numInterior := rfl

@[simp] lemma unfuse_adj (g : ZXGraph n n) (q : Fin n) (f w i j : Fin g.totalVertices) :
    (unfuse g q f w).adj i j = unfuseAdj g q f w i j := rfl

/-! ## Removing two joined frontier spiders -/

/-- The adjacency after `uncross`: `fc` and `ft` isolated, the output of `c`
    joined to `wc` and the output of `t` to `wt`. -/
def uncrossAdj (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices)
    (i j : Fin g.totalVertices) : Bool :=
  if i = fc ∨ j = fc ∨ i = ft ∨ j = ft ∨ i = j then false
  else if (i = outV g c ∧ j = wc) ∨ (i = wc ∧ j = outV g c)
      ∨ (i = outV g t ∧ j = wt) ∨ (i = wt ∧ j = outV g t) then true
  else g.adj i j

lemma uncrossAdj_symm (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt i j : Fin g.totalVertices) :
    uncrossAdj g c t fc ft wc wt i j = uncrossAdj g c t fc ft wc wt j i := by
  simp only [uncrossAdj]
  by_cases h1 : i = fc ∨ j = fc ∨ i = ft ∨ j = ft ∨ i = j
  · rw [ite_eq_left h1, ite_eq_left (by tauto : j = fc ∨ i = fc ∨ j = ft ∨ i = ft ∨ j = i)]
  · rw [ite_eq_right h1,
      ite_eq_right (show ¬ (j = fc ∨ i = fc ∨ j = ft ∨ i = ft ∨ j = i) from fun h => h1 (by tauto))]
    by_cases h2 : (i = outV g c ∧ j = wc) ∨ (i = wc ∧ j = outV g c)
        ∨ (i = outV g t ∧ j = wt) ∨ (i = wt ∧ j = outV g t)
    · rw [ite_eq_left h2, ite_eq_left (by tauto : (j = outV g c ∧ i = wc) ∨ (j = wc ∧ i = outV g c)
          ∨ (j = outV g t ∧ i = wt) ∨ (j = wt ∧ i = outV g t))]
    · rw [ite_eq_right h2,
        ite_eq_right (show ¬ ((j = outV g c ∧ i = wc) ∨ (j = wc ∧ i = outV g c)
            ∨ (j = outV g t ∧ i = wt) ∨ (j = wt ∧ i = outV g t)) from
          fun h => h2 (by tauto)), g.adj_symm]

lemma uncrossAdj_irrefl (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt i : Fin g.totalVertices) :
    uncrossAdj g c t fc ft wc wt i i = false := by
  simp only [uncrossAdj]
  simp

/-- **Remove two joined frontier spiders.** `fc` and `ft` are isolated with
    phase `0`; the output of `c` is joined to `wc` and the output of `t` to
    `wt`. -/
def uncross (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices) :
    ZXGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = fc.val ∨ n + n + i.val = ft.val then 0 else g.phase i
  adj := uncrossAdj g c t fc ft wc wt
  adj_symm := uncrossAdj_symm g c t fc ft wc wt
  adj_irrefl := uncrossAdj_irrefl g c t fc ft wc wt

@[simp] lemma uncross_numInterior (g : ZXGraph n n) (c t : Fin n)
    (fc ft wc wt : Fin g.totalVertices) :
    (uncross g c t fc ft wc wt).numInterior = g.numInterior := rfl

/-! ## Resetting an isolated phase -/

/-- Set the phase of one interior vertex to `0`; the adjacency is unchanged. -/
def zeroPhase (g : ZXGraph n n) (v : Fin g.totalVertices) : ZXGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = v.val then 0 else g.phase i
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

@[simp] lemma zeroPhase_numInterior (g : ZXGraph n n) (v : Fin g.totalVertices) :
    (zeroPhase g v).numInterior = g.numInterior := rfl

/-! ## The terminal shape -/

/-- Every wire `q` is `in — f q — out` with `f q` an interior spider at phase
    `0` whose only neighbours are that wire's two ends, the `f q` are distinct,
    every other interior vertex is isolated at phase `0`, and no edge joins two
    boundary vertices. Such a graph is the seed up to relabelling and isolated
    vertices, so it denotes the identity up to a nonzero scalar
    (`graphDenote_wires`). -/
structure IsWires (g : ZXGraph n n) (f : Fin n → Fin g.totalVertices) : Prop where
  interior : ∀ q, g.isInterior (f q)
  phase_zero : ∀ q, g.phase (interiorIndex g (f q) (interior q)) = 0
  injective : Function.Injective f
  nbrs : ∀ q z, g.adj (f q) z = true ↔ (z = outV g q ∨ z = inV g q)
  rest_isolated : ∀ v, g.isInterior v → (∀ q, v ≠ f q) → ∀ z, g.adj v z = false
  rest_phase : ∀ v (hv : g.isInterior v), (∀ q, v ≠ f q) →
    g.phase (interiorIndex g v hv) = 0
  boundary : ∀ u z, ¬ g.isInterior u → ¬ g.isInterior z → g.adj u z = false

end CatCrypt.Quantum.ZXGraph
