/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXCalculus


@[expose] public section
set_option autoImplicit false

/-!
# Graph-Based ZX Diagrams

An adjacency-based representation of ZX diagrams in graph-like form
(all Z-spiders, connected by Hadamard edges). This representation
enables graph-theoretic operations like local complementation and pivot,
which are difficult to express on the tree-structured `ZXDiagram`.

## Design

A `ZXGraph m n` consists of:
- A finite set of interior vertices, each carrying a phase `α : ℝ`
- `m` input boundary vertices and `n` output boundary vertices
- An adjacency relation (Hadamard edges) between all vertices

The key operations are:
- `localComplement v` : complement the neighbourhood of `v`, adjust phases
- `pivot u v` : three local complements + edge removal
- `toZXDiagram` / `ofZXDiagram` : round-trip with the tree representation

## Main definitions

* `ZXGraph m n` — a graph-like diagram with `m` inputs, `n` outputs and interior Z-spiders;
* `ZXGraph.localComplement`, `ZXGraph.pivot` — local complementation and pivoting on graphs;
* `ZXGraph.toZXDiagram` — the diagram of a graph with one interior vertex; the faithful
  denotation of graphs is `graphDenote` of `ZXGraphDenote`.

## References

* Kissinger, van de Wetering -- *Reducing the number of non-Clifford gates
  in quantum circuits*, Physical Review A 2020
* Duncan et al. -- *Graph-theoretic Simplification of Quantum Circuits
  with the ZX-calculus*, Quantum 4, 2020
-/

noncomputable section

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

/-! ## Vertex and Graph Types -/

/-- Vertices in a ZX graph are either boundary (input/output) or interior. -/
inductive VertexKind where
  | input (idx : ℕ)
  | output (idx : ℕ)
  | interior (idx : ℕ)
  deriving DecidableEq, Inhabited

/-- A ZX graph in graph-like form: all interior vertices are Z-spiders
    with a phase, connected by Hadamard edges.

    The graph has `m` input boundary vertices and `n` output boundary
    vertices. Interior vertices are indexed by `Fin numInterior`.

    All edges are Hadamard edges (the graph-like form normal form). -/
structure ZXGraph (m n : ℕ) where
  /-- Number of interior (non-boundary) Z-spider vertices. -/
  numInterior : ℕ
  /-- Phase of each interior vertex. -/
  phase : Fin numInterior → ℝ
  /-- Adjacency between all vertices. The total vertex count is
      `m + n + numInterior`. Adjacency is symmetric (enforced by `adj_symm`).
      Vertices are indexed as: inputs [0..m), outputs [m..m+n),
      interior [m+n..m+n+numInterior). -/
  adj : Fin (m + n + numInterior) → Fin (m + n + numInterior) → Bool
  /-- Adjacency is symmetric. -/
  adj_symm : ∀ i j, adj i j = adj j i
  /-- No self-loops. -/
  adj_irrefl : ∀ i, adj i i = false

namespace ZXGraph

variable {m n : ℕ}

/-- Total number of vertices (boundary + interior). -/
abbrev totalVertices (g : ZXGraph m n) : ℕ := m + n + g.numInterior

/-- The neighbour set of vertex `v`. -/
def neighbours (g : ZXGraph m n) (v : Fin g.totalVertices) : Finset (Fin g.totalVertices) :=
  Finset.univ.filter (fun w => g.adj v w)

/-- Whether a vertex index refers to an interior vertex. -/
def isInterior (g : ZXGraph m n) (v : Fin g.totalVertices) : Prop :=
  v.val ≥ m + n

instance (g : ZXGraph m n) (v : Fin g.totalVertices) : Decidable (g.isInterior v) :=
  inferInstanceAs (Decidable (v.val ≥ m + n))

/-- Toggle an edge: if present remove it, if absent add it.
    The `i ≠ j` guard makes the operation a no-op when `u = v`, preserving
    irreflexivity. -/
def toggleEdge (g : ZXGraph m n) (u v : Fin g.totalVertices) : ZXGraph m n where
  numInterior := g.numInterior
  phase := g.phase
  adj := fun i j =>
    if i ≠ j ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u)) then !g.adj i j
    else g.adj i j
  adj_symm := by
    intro i j
    by_cases h1 : i ≠ j ∧ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))
    · have h2 : j ≠ i ∧ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by
        refine ⟨Ne.symm h1.1, ?_⟩; aesop
      rw [ite_eq_left h1, ite_eq_left h2, g.adj_symm]
    · have h2 : ¬ (j ≠ i ∧ ((j = u ∧ i = v) ∨ (j = v ∧ i = u))) := by
        intro ⟨hne, hor⟩; apply h1; refine ⟨Ne.symm hne, ?_⟩; aesop
      rw [ite_eq_right h1, ite_eq_right h2, g.adj_symm]
  adj_irrefl i := by rw [ite_eq_right (fun h => h.1 rfl)]; exact g.adj_irrefl i

/-- Shift the phase of an interior vertex by `delta`. -/
def shiftPhase (g : ZXGraph m n) (v : Fin g.numInterior) (delta : ℝ) : ZXGraph m n where
  numInterior := g.numInterior
  phase := Function.update g.phase v (g.phase v + delta)
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

/-! ## Local Complementation

Local complementation at an interior vertex `v`:
1. Complement all edges within the neighbourhood of `v`
   (for each pair `(u, w)` of neighbours of `v`, toggle the edge `u-w`)
2. Shift the phase of `v` by `-π/2`
3. Shift the phase of each interior neighbour of `v` by `+π/2`

This preserves the ZX semantic equivalence (up to scalar). -/

/-- Complement all edges within a set of vertices. -/
def complementEdgesIn (g : ZXGraph m n) (s : Finset (Fin g.totalVertices)) : ZXGraph m n where
  numInterior := g.numInterior
  phase := g.phase
  adj := fun i j =>
    if i ∈ s ∧ j ∈ s ∧ i ≠ j then !g.adj i j
    else g.adj i j
  adj_symm := by
    intro i j
    by_cases h1 : i ∈ s ∧ j ∈ s ∧ i ≠ j
    · have h2 : j ∈ s ∧ i ∈ s ∧ j ≠ i := ⟨h1.2.1, h1.1, Ne.symm h1.2.2⟩
      rw [ite_eq_left h1, ite_eq_left h2, g.adj_symm]
    · have h2 : ¬ (j ∈ s ∧ i ∈ s ∧ j ≠ i) :=
        fun ⟨hj, hi, hne⟩ => h1 ⟨hi, hj, Ne.symm hne⟩
      rw [ite_eq_right h1, ite_eq_right h2, g.adj_symm]
  adj_irrefl i := by rw [ite_eq_right (fun h => h.2.2 rfl)]; exact g.adj_irrefl i

/-- Shift phases of all interior neighbours of `v` by `delta`. -/
def shiftNeighbourPhases (g : ZXGraph m n) (v : Fin g.totalVertices) (delta : ℝ) :
    ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    let vi : Fin g.totalVertices :=
      ⟨m + n + i.val, by have := i.isLt; unfold totalVertices; omega⟩
    if g.adj v vi then g.phase i + delta else g.phase i
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

/-- Local complementation at vertex `v`.
    Requires `v` to be an interior vertex (index ≥ m + n).

    The graph-theoretic operation:
    1. Complement all edges within the neighbourhood of `v`.
    2. Shift phase at `v` by `-π/2`.
    3. Shift phase at each interior neighbour by `+π/2`.

    **Gating**: when `g.numInterior ≤ 1`, the operation is the identity.
    Reason: the phase shift at `v` requires *interior-neighbour* phase
    shifts to compensate (otherwise the matrix denotation does not
    survive the operation up to scalar). With ≤ 1 interior vertex there
    are no interior neighbours, so no compensation is possible — running
    the raw operation in that regime would not preserve `≃zx`. -/
def localComplement (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) : ZXGraph m n :=
  if g.numInterior ≤ 1 then
    g
  else
    let nbrs := g.neighbours v
    let g₁ := g.complementEdgesIn nbrs
    let vInt : Fin g.numInterior :=
      ⟨v.val - (m + n), by
        have hv' : v.val < g.totalVertices := v.isLt
        have hint : v.val ≥ m + n := hv
        unfold totalVertices at hv'; omega⟩
    let g₂ := g₁.shiftPhase vInt (-(Real.pi / 2))
    g₂.shiftNeighbourPhases v (Real.pi / 2)

/-- Remove every edge incident to `v`, isolating it. -/
def isolateVertex (g : ZXGraph m n) (v : Fin g.totalVertices) : ZXGraph m n where
  numInterior := g.numInterior
  phase := g.phase
  adj := fun i j => if i = v ∨ j = v then false else g.adj i j
  adj_symm := by
    intro i j
    by_cases h : i = v ∨ j = v
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h hh.symm), g.adj_symm]
  adj_irrefl i := by
    by_cases h : i = v
    · rw [ite_eq_left (Or.inl h)]
    · rw [ite_eq_right (fun hh => hh.elim h h)]; exact g.adj_irrefl i

/-- Local complementation at `v` with neighbour phase shift `δ`: complement the
    edges inside `N(v)`, shift each interior neighbour's phase by `δ`, and
    isolate `v`. The two shifts the `(LC)` rule uses are `∓π/2`, giving
    `localComplementLC` and `localComplementLCneg`; every statement about the
    adjacency alone holds for any `δ`, since the shift touches only phases. -/
def localComplementShift (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ) :
    ZXGraph m n :=
  ((g.complementEdgesIn (g.neighbours v)).shiftNeighbourPhases v δ).isolateVertex v

/-- Adjacency of `localComplementShift`, independent of the shift: `v`-incident
    pairs are removed and pairs inside `N(v)` are toggled. -/
lemma localComplementShift_adj (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (i j : Fin g.totalVertices) :
    (g.localComplementShift v δ).adj i j =
      if i = v ∨ j = v then false
      else if i ∈ g.neighbours v ∧ j ∈ g.neighbours v ∧ i ≠ j then !g.adj i j
      else g.adj i j := rfl

/-- Phases of `localComplementShift`: an interior neighbour of `v` is shifted by
    `δ` and nothing else moves. The companion of `localComplementShift_adj`.
    `complementEdgesIn` and `isolateVertex` both keep the phases, and `v` is not
    among its own neighbours, so the shift reads `g`'s own adjacency. -/
lemma localComplementShift_phase (g : ZXGraph m n) (v : Fin g.totalVertices) (δ : ℝ)
    (i : Fin g.numInterior) :
    (g.localComplementShift v δ).phase i =
      if g.adj v ⟨m + n + i.val, by have := i.isLt; omega⟩
        then g.phase i + δ else g.phase i := by
  have hv : v ∉ g.neighbours v := by
    rw [ZXGraph.neighbours, Finset.mem_filter]
    rintro ⟨-, h⟩
    rw [g.adj_irrefl v] at h
    exact Bool.false_ne_true h
  have hcond : ∀ w : Fin g.totalVertices,
      ((g.complementEdgesIn (g.neighbours v)).adj v w = true) ↔ (g.adj v w = true) := by
    intro w
    show ((if v ∈ g.neighbours v ∧ _ ∧ _ then _ else _) = true) ↔ _
    rw [ite_eq_right (fun h => hv h.1)]
  show (if (g.complementEdgesIn (g.neighbours v)).adj v _ = true then _ else _) = _
  exact if_congr (hcond _) rfl rfl

/-- **Corrected local complementation** — matches the Duncan–Kissinger–Perdrix–van
    de Wetering `(LC)` rule, unlike `localComplement` (which is unsound — see
    `ZXGraphDenote.not_localComplement_preserves` and the `F2GaussSum.lc_pointwise`
    note). At an interior Clifford vertex `v` (phase `±π/2`, required by the
    soundness theorem):

    1. complement the `N(v)` edges (`complementEdgesIn`),
    2. shift each interior neighbour's phase by `−π/2` (NOT `+π/2`),
    3. **isolate** `v` — remove its incident edges, leaving it a disconnected
       `±π/2` spider that contributes the global `(LC)` scalar `1 + i = √2·e^{iπ/4}`.

    Summing out `v`'s bit on the original side gives the factor `1 + i·(-1)^{|x|}`;
    the `−π/2` neighbour shift gives `(-i)^{|x|}` on this side; and after cancelling
    the shared toggled-edge sign the two match *term-by-term* via
    `F2GaussSum.lc_pointwise` with constant `1`, so no phase discrepancy remains.
    The scalar in `ZXGraphDenote.localComplementLC_preserves_clifford` is the
    `√2`-power `∏ p, edgeMag g v p` left by isolating `v`, which removes its
    incident Hadamard edges. The original `localComplement`'s `+π/2` shift and kept
    vertex broke the term-by-term match, which is why no uniform scalar existed
    for it. -/
def localComplementLC (g : ZXGraph m n) (v : Fin g.totalVertices) : ZXGraph m n :=
  g.localComplementShift v (-(Real.pi / 2))

/-! ## Phase negation and the `-π/2` local-complementation variant

`negPhases` negates every interior phase, leaving the adjacency untouched. It is
the conjugation symmetry of the denotation (`conj` of every vertex weight), and
it turns the `+π/2` corrected local-complementation operation `localComplementLC`
into its `-π/2` mirror `localComplementLCneg`. This lets the `-π/2` soundness
theorem reuse the `+π/2` one (`localComplementLC_preserves_clifford`) wholesale,
via the conjugation lemma `graphDenote_negPhases`. -/

/-- Negate every interior phase, keeping `numInterior` and the full adjacency
    relation unchanged. -/
def negPhases (g : ZXGraph m n) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i => -(g.phase i)
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

/-- The `-π/2` variant of corrected local complementation: identical to
    `localComplementLC` except the interior-neighbour phase shift is `+π/2`
    instead of `-π/2`. It is the operation that is sound at an interior vertex of
    Clifford phase `-π/2` (rather than `+π/2`). -/
def localComplementLCneg (g : ZXGraph m n) (v : Fin g.totalVertices) : ZXGraph m n :=
  g.localComplementShift v (Real.pi / 2)

@[simp] lemma negPhases_numInterior (g : ZXGraph m n) :
    (negPhases g).numInterior = g.numInterior := rfl

@[simp] lemma negPhases_totalVertices (g : ZXGraph m n) :
    (negPhases g).totalVertices = g.totalVertices := rfl

@[simp] lemma negPhases_adj (g : ZXGraph m n) :
    (negPhases g).adj = g.adj := rfl

/-- `negPhases` preserves the neighbour set (adjacency is unchanged). -/
@[simp] lemma negPhases_neighbours (g : ZXGraph m n) (v : Fin g.totalVertices) :
    (negPhases g).neighbours v = g.neighbours v := rfl

/-- `negPhases` is an involution: negating all phases twice is the identity. -/
@[simp] lemma negPhases_negPhases (g : ZXGraph m n) : negPhases (negPhases g) = g := by
  cases g with
  | mk N ph ad as ai =>
    simp only [negPhases]
    congr 1
    funext i
    rw [neg_neg]

/-- The key structural identity for the conjugation-symmetry proof: applying
    `negPhases` to the `-π/2` operation yields the `+π/2` operation on the
    `negPhases`-graph. Adjacency is identical on both sides; the phase agrees
    because negating `shiftNeighbourPhases … (+π/2)` (then composed with the
    `negPhases` outer call) gives `shiftNeighbourPhases … (-π/2)` on `negPhases g`. -/
lemma negPhases_localComplementLCneg (g : ZXGraph m n) (v : Fin g.totalVertices) :
    negPhases (g.localComplementLCneg v) = (negPhases g).localComplementLC v := by
  -- The two operations differ only in the sign of the neighbour phase shift.
  -- Adjacency is identical (negPhases keeps adj; both complement N(v) then isolate v).
  simp only [localComplementLCneg, localComplementLC, localComplementShift, isolateVertex,
    shiftNeighbourPhases, complementEdgesIn, negPhases]
  -- `negPhases` only changes `phase`; the `numInterior`/`adj` data already agree,
  -- so the goal becomes the phase-function comparison.
  congr 1
  funext i
  -- The RHS uses the `negPhases`-graph's neighbour set, which is `rfl`-equal to
  -- `g.neighbours v` (adjacency is unchanged by `negPhases`); normalise it so the
  -- two if-conditions become syntactically identical.
  conv_rhs =>
    rw [show (ZXGraph.mk g.numInterior (fun i => -g.phase i) g.adj
        g.adj_symm g.adj_irrefl).neighbours v = g.neighbours v from rfl]
  -- `v ∉ N(v)` (no self-loop), so the inner `if (v∈N(v) ∧ …)` membership guard has
  -- its first conjunct `v ∈ N(v)` = `g.adj v v` = `false`. Collapsing that inner
  -- `if` to its `else` branch on both sides makes the two outer conditions
  -- identical; splitting leaves only the `±π/2` sign bookkeeping, settled by `ring`.
  have hni : v ∉ g.neighbours v := by
    rw [neighbours, Finset.mem_filter]; simp [g.adj_irrefl]
  split_ifs <;> simp_all <;>
    first
      | abel
      | exact absurd ‹v ∈ g.neighbours v ∧ _›.1 hni
      | exact Bool.noConfusion (‹g.adj v _ = true›.symm.trans ‹g.adj v _ = false›)

/-! ## Sound pivot (Pauli-pair elimination)

`pivotLC g u v` is the corrected pivot at an adjacent interior **Pauli** (`phase 0`)
pair `u, v`. Derived from summing out both phase-`0` bits (each contributes only via
its incident Hadamard edges), which yields two parity deltas; the substitution
expands to the pivot rule:
- **isolate** `u` and `v` (Pauli-pair elimination removes both);
- **toggle** every edge `{x,y}` whose endpoints lie in *different* regions among
  `A = N(u)\N(v)`, `B = N(v)\N(u)`, `C = N(u)∩N(v)` (the `A-B,A-C,B-C` cross terms);
- **add `π`** to each `c ∈ C = N(u)∩N(v)` (the `(∑_C b)²` diagonal term).

`graphDenote (pivotLC g u v) = c • graphDenote g` for a nonzero `√2`-power `c`
(`pivotLC_preserves`, in `ZXGraphDenote`), under `g.adj u v` + neighbours interior. -/
def pivotLC (g : ZXGraph m n) (u v : Fin g.totalVertices) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    let wi : Fin g.totalVertices :=
      ⟨m + n + i.val, by have := i.isLt; unfold totalVertices; omega⟩
    if g.adj u wi = true ∧ g.adj v wi = true then g.phase i + Real.pi else g.phase i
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
      by_cases h3 : (g.adj u i = true ∨ g.adj v i = true) ∧ (g.adj u j = true ∨ g.adj v j = true)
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

@[simp] lemma pivotLC_numInterior (g : ZXGraph m n) (u v : Fin g.totalVertices) :
    (g.pivotLC u v).numInterior = g.numInterior := rfl

@[simp] lemma pivotLC_totalVertices (g : ZXGraph m n) (u v : Fin g.totalVertices) :
    (g.pivotLC u v).totalVertices = g.totalVertices := rfl

/-- Adjacency normal form of `pivotLC`: `u,v`-incident pairs removed; cross-region
    pairs (among `A,B,C`) toggled; all others unchanged. -/
lemma pivotLC_adj (g : ZXGraph m n) (u v i j : Fin g.totalVertices) :
    (g.pivotLC u v).adj i j =
      (if i = u ∨ j = u ∨ i = v ∨ j = v then false
       else if (g.adj u i = true ∨ g.adj v i = true) ∧ (g.adj u j = true ∨ g.adj v j = true)
              ∧ ((g.adj u i ≠ g.adj u j) ∨ (g.adj v i ≠ g.adj v j))
            then !g.adj i j else g.adj i j) := rfl

/-- Phase normal form of `pivotLC`: `+π` exactly on `C = N(u)∩N(v)`. -/
lemma pivotLC_phase (g : ZXGraph m n) (u v : Fin g.totalVertices) (i : Fin g.numInterior) :
    (g.pivotLC u v).phase i =
      (if g.adj u ⟨m + n + i.val, Nat.add_lt_add_left i.isLt (m + n)⟩ = true
          ∧ g.adj v ⟨m + n + i.val, Nat.add_lt_add_left i.isLt (m + n)⟩ = true
        then g.phase i + Real.pi else g.phase i) := rfl

/-! ## General Pauli pivot (`0`/`π` phases)

`pivotLCgen g u v pu pv` is the corrected pivot at an adjacent interior **Pauli**
pair `u, v` whose phases are arbitrary multiples of `π`, encoded by the Boolean
is-`π` flags `pu`, `pv` (`pu = true ⇔ α_u = π`, likewise `pv`).

Summing out the two phase-`{0,π}` bits — each contributing its own spider sign
`(-1)^{p}` in addition to its incident-edge parity — yields the joint kernel
`2·(-1)^{(p_u+σ_A')(p_v+σ_B')}`. Expanding the exponent
`(p_u+σ_A')(p_v+σ_B') = σ_A'σ_B' + p_u σ_B' + p_v σ_A' + p_u p_v` gives:

* `σ_A'σ_B'` — the **phase-`0`** pivot content (`pivotLC`): isolate `u, v`,
  toggle the cross-region edges among `A = N(u)\N(v)`, `B = N(v)\N(u)`,
  `C = N(u)∩N(v)`, and `+π` on each `c ∈ C`;
* `p_u·σ_B'` — `+π` on every interior vertex of `B∪C = N(v)\{u}` when `α_u = π`;
* `p_v·σ_A'` — `+π` on every interior vertex of `A∪C = N(u)\{v}` when `α_v = π`;
* `p_u·p_v` — a global `(-1)^{p_u p_v}` **scalar** (folded into the preserved
  scalar `c`).

So `pivotLCgen` shares `pivotLC`'s adjacency (edge toggling is the `σ_A'σ_B'`
content), zeroes the eliminated `u, v` phases, and applies the `C` shift plus the
two conditional region shifts. `graphDenote (pivotLCgen g u v pu pv) = c •
graphDenote g` for a nonzero `√2`-power `c` (`pivotLCgen_preserves`, in
`ZXGraphDenote`), under `g.adj u v`, neighbours interior, and the phase
hypotheses `g.phase u = if pu then π else 0`, `g.phase v = if pv then π else 0`. -/
def pivotLCgen (g : ZXGraph m n) (u v : Fin g.totalVertices) (pu pv : Bool) :
    ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    let wi : Fin g.totalVertices :=
      ⟨m + n + i.val, by have := i.isLt; unfold totalVertices; omega⟩
    if wi = u ∨ wi = v then 0
    else
      g.phase i
        + (if g.adj u wi = true ∧ g.adj v wi = true then Real.pi else 0)
        + (if pu = true ∧ g.adj v wi = true then Real.pi else 0)
        + (if pv = true ∧ g.adj u wi = true then Real.pi else 0)
  adj := (g.pivotLC u v).adj
  adj_symm := (g.pivotLC u v).adj_symm
  adj_irrefl := (g.pivotLC u v).adj_irrefl

@[simp] lemma pivotLCgen_numInterior (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) : (g.pivotLCgen u v pu pv).numInterior = g.numInterior := rfl

@[simp] lemma pivotLCgen_totalVertices (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) : (g.pivotLCgen u v pu pv).totalVertices = g.totalVertices := rfl

/-- `pivotLCgen` shares `pivotLC`'s adjacency: edge toggling is the phase-`0`
    `σ_A'σ_B'` content, unaffected by the `π` flags. -/
@[simp] lemma pivotLCgen_adj (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) (i j : Fin g.totalVertices) :
    (g.pivotLCgen u v pu pv).adj i j = (g.pivotLC u v).adj i j := rfl

/-- Phase normal form of `pivotLCgen`: `u, v` zeroed; on any other interior `w`,
    `+π` for `C = N(u)∩N(v)`, plus `+π` on `N(v)\{u}` if `pu`, plus `+π` on
    `N(u)\{v}` if `pv`. -/
lemma pivotLCgen_phase (g : ZXGraph m n) (u v : Fin g.totalVertices) (pu pv : Bool)
    (i : Fin g.numInterior) :
    (g.pivotLCgen u v pu pv).phase i =
      (let wi : Fin g.totalVertices :=
        ⟨m + n + i.val, Nat.add_lt_add_left i.isLt (m + n)⟩
       if wi = u ∨ wi = v then 0
       else
         g.phase i
           + (if g.adj u wi = true ∧ g.adj v wi = true then Real.pi else 0)
           + (if pu = true ∧ g.adj v wi = true then Real.pi else 0)
           + (if pv = true ∧ g.adj u wi = true then Real.pi else 0)) := rfl

/-! ## Pivot Operation (legacy — superseded by `pivotLC`)

This `pivot` is built from the **unsound** `localComplement` (see
`ZXGraphDenote.not_localComplement_preserves`), so it carries no `graphDenote`
soundness theorem. The denotation-sound pivot is `pivotLC` above
(`ZXGraphDenote.pivotLC_preserves`). This definition is retained only for the
legacy `toZXDiagram`-based development; prefer `pivotLC` for new work.

Pivot on edge `(u, v)`:
1. Local complementation at `u`
2. Local complementation at `v`
3. Local complementation at `u` again
4. Remove the edge between `u` and `v`

This is valid when `u` and `v` are adjacent interior vertices
with Clifford phases. -/

/-- Remove a specific edge from the graph. -/
def removeEdge (g : ZXGraph m n) (u v : Fin g.totalVertices) : ZXGraph m n where
  numInterior := g.numInterior
  phase := g.phase
  adj := fun i j =>
    if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false
    else g.adj i j
  adj_symm := by
    intro i j
    by_cases h1 : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
    · have h2 : (j = u ∧ i = v) ∨ (j = v ∧ i = u) := by aesop
      rw [ite_eq_left h1, ite_eq_left h2]
    · have h2 : ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) := by aesop
      rw [ite_eq_right h1, ite_eq_right h2, g.adj_symm]
  adj_irrefl i := by
    by_cases h : (i = u ∧ i = v) ∨ (i = v ∧ i = u)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact g.adj_irrefl i

/-- `localComplement` preserves `numInterior`. Used to cast vertex indices
    through the pivot chain. -/
@[simp] lemma localComplement_numInterior (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) :
    (g.localComplement v hv).numInterior = g.numInterior := by
  unfold localComplement
  split_ifs <;> rfl

/-- `localComplement` preserves `totalVertices` (as a corollary of preserving
    `numInterior`). -/
@[simp] lemma localComplement_totalVertices (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) :
    (g.localComplement v hv).totalVertices = g.totalVertices := by
  unfold localComplement totalVertices
  split_ifs <;> rfl

/-- `localComplement` preserves `isInterior` of every vertex. -/
lemma localComplement_isInterior {g : ZXGraph m n} {v : Fin g.totalVertices}
    {hv : g.isInterior v} {w : Fin g.totalVertices} (hw : g.isInterior w) :
    (g.localComplement v hv).isInterior
      ⟨w.val, by rw [localComplement_totalVertices]; exact w.isLt⟩ := hw

/-- Cast a vertex index through `localComplement`'s preserved `totalVertices`. -/
def castVertex {g : ZXGraph m n} {u : Fin g.totalVertices}
    (hu : g.isInterior u) (w : Fin g.totalVertices) :
    Fin (g.localComplement u hu).totalVertices :=
  ⟨w.val, by rw [localComplement_totalVertices]; exact w.isLt⟩

/-- Pivot on edge `(u, v)`. Both must be interior vertices.
    Sequence: three local complementations alternating u, v, u, then remove
    the (u, v) edge.

    **Gating**: when `g.numInterior ≤ 1`, returns `g` unchanged. The
    pivot operation only makes sense when there are at least two interior
    vertices to pivot on; with ≤ 1 the chained `localComplement` calls
    are no-ops anyway. -/
@[deprecated pivotLC "built from the unsound localComplement; the denotation-sound pivot is \
  pivotLC (ZXGraphDenote.pivotLC_preserves)" (since := "2026-10-21")]
def pivot (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v) : ZXGraph m n :=
  if g.numInterior ≤ 1 then
    g
  else
    let g₁ := g.localComplement u hu
    let v₁ := castVertex hu v
    let hv₁ : g₁.isInterior v₁ := localComplement_isInterior (hv := hu) hv
    let g₂ := g₁.localComplement v₁ hv₁
    let u₂ : Fin g₂.totalVertices := castVertex hv₁ (castVertex hu u)
    let hu₂ : g₂.isInterior u₂ := localComplement_isInterior (hv := hv₁)
      (localComplement_isInterior (hv := hu) hu)
    let g₃ := g₂.localComplement u₂ hu₂
    let u' : Fin g₃.totalVertices := castVertex hu₂ u₂
    let v' : Fin g₃.totalVertices :=
      castVertex hu₂ (castVertex hv₁ v₁)
    g₃.removeEdge u' v'

/-! ## Conversion from ZXDiagram (Graph-Like Form)

We convert tree-shaped ZX diagrams into graph form. For a diagram already
in graph-like form (all Z-spiders with Hadamard edges), this extracts the
graph structure. -/

/-- Convert a single Z-spider `Z(m, n, α)` into a trivial graph with one
    interior vertex and the appropriate boundary connections. -/
def ofZSpider (m' n' : ℕ) (α : ℝ) : ZXGraph m' n' where
  numInterior := 1
  phase := fun _ => α
  adj := fun i j =>
    if (i.val = m' + n' ∧ j.val < m' + n') ∨ (j.val = m' + n' ∧ i.val < m' + n') then true
    else false
  adj_symm := by
    intro i j
    by_cases h : (i.val = m' + n' ∧ j.val < m' + n') ∨ (j.val = m' + n' ∧ i.val < m' + n')
    · rw [ite_eq_left h, ite_eq_left (h.symm : _ ∨ _)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]
  adj_irrefl := by
    intro i
    rw [ite_eq_right]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega

/-- The empty graph (no interior vertices, no edges). -/
def emptyGraph (m' n' : ℕ) : ZXGraph m' n' where
  numInterior := 0
  phase := Fin.elim0
  adj := fun _ _ => false
  adj_symm := by simp
  adj_irrefl := by simp

/-! ## Semantics

The semantic denotation of a ZX graph produces the same type of matrix
as `ZXDiagram.denote`. For a graph-like ZX diagram (all Z-spiders,
Hadamard edges), the denotation is:

  ⟨out| M |in⟩ = ∑_{assignments} ∏_v spider_v ∏_{(u,v)} hadamard_{u,v}

where the sum is over all computational basis assignments to edges.

For our purposes, we establish equivalence via round-tripping through
`ZXDiagram` rather than defining an independent matrix semantics. -/

/-- Convert a `ZXGraph` back to a `ZXDiagram`.

    **Partial faithfulness**:
    * `numInterior = 1`: faithfully returns the single Z-spider
      `Z(m, n, phase[0])`.  This is the diagram represented
      by a graph with one interior vertex connected to all boundaries
      via Hadamard edges (in graph-like form), modulo the Hadamards
      themselves which can be absorbed into the spider's denotation
      via colour change.
    * Other cases (0 or ≥ 2 interior vertices): falls back to the
      placeholder `.zSpider m n 0`. A fully faithful version of these
      cases requires assembling a multi-spider compose/tensor tree,
      which is non-trivial and tracked as future work. -/
def toZXDiagram (g : ZXGraph m n) : ZXDiagram m n :=
  if h : g.numInterior = 1 then
    .zSpider m n (g.phase ⟨0, by omega⟩)
  else
    .zSpider m n 0

/-! ## `toZXDiagram` under the graph operations

`toZXDiagram` is faithful only at `numInterior ≤ 1`; above that it is the
constant `.zSpider m n 0`. So `localComplement` and `pivot` leave its image
literally unchanged (`toZXDiagram_localComplement`, `toZXDiagram_pivot`), and
the `≃zx` corollaries below carry no information about either operation.

The denotational statements are in `ZXGraphDenote`, over the faithful
`graphDenote`: `localComplementLC_preserves_clifford` and `pivotLC_preserves`,
for the corrected operations `localComplementLC` and `pivotLC`. -/

/-- `toZXDiagram` does not see local complementation: at `numInterior ≤ 1` the
    operation is gated to the identity, and at `numInterior ≥ 2` both sides are
    the constant stub `.zSpider m n 0`. The denotational content of the rule is
    `ZXGraphDenote.localComplementLC_preserves_clifford`, over `graphDenote` and
    for the corrected operation `localComplementLC`; `localComplement` itself is
    unsound (`ZXGraphDenote.not_localComplement_preserves`). -/
theorem toZXDiagram_localComplement (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) :
    (g.localComplement v hv).toZXDiagram = g.toZXDiagram := by
  by_cases h : g.numInterior ≤ 1
  · have heq : g.localComplement v hv = g := by
      unfold localComplement; rw [ite_eq_left h]
    rw [heq]
  · have h2 : g.numInterior ≠ 1 := by omega
    have h2' : (g.localComplement v hv).numInterior ≠ 1 := by
      rw [localComplement_numInterior]; exact h2
    unfold toZXDiagram
    rw [dite_eq_right h2', dite_eq_right h2]

/-- Local complementation preserves ZX equivalence of the `toZXDiagram` images,
    by `toZXDiagram_localComplement`. -/
theorem localComplement_equiv (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) :
    (g.localComplement v hv).toZXDiagram ≃zx g.toZXDiagram := by
  rw [toZXDiagram_localComplement]
  exact equiv_refl _

/-- `removeEdge` preserves `numInterior`. -/
@[simp] lemma removeEdge_numInterior (g : ZXGraph m n) (u v : Fin g.totalVertices) :
    (g.removeEdge u v).numInterior = g.numInterior := rfl

set_option linter.deprecated false in
/-- `pivot` preserves `numInterior`: the chain of `localComplement`s and
    the trailing `removeEdge` all preserve `numInterior`. -/
@[simp] lemma pivot_numInterior (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v) :
    (g.pivot u v hu hv).numInterior = g.numInterior := by
  unfold pivot
  split_ifs with h
  · rfl
  · exact (removeEdge_numInterior _ _ _).trans ((localComplement_numInterior _ _ _).trans
      ((localComplement_numInterior _ _ _).trans (localComplement_numInterior _ _ _)))
set_option linter.deprecated false in
/-- `toZXDiagram` does not see the pivot: at `numInterior ≤ 1` the operation is
    gated to the identity, and at `numInterior ≥ 2` both sides are the constant
    stub `.zSpider m n 0`, since `pivot` preserves `numInterior`. The
    denotational content of the rule is `ZXGraphDenote.pivotLC_preserves`, over
    `graphDenote` and for the corrected operation `pivotLC`. -/
theorem toZXDiagram_pivot (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v) :
    (g.pivot u v hu hv).toZXDiagram = g.toZXDiagram := by
  by_cases h : g.numInterior ≤ 1
  · have heq : g.pivot u v hu hv = g := by
      unfold pivot; rw [ite_eq_left h]
    rw [heq]
  · have h2 : g.numInterior ≠ 1 := by omega
    have h2' : (g.pivot u v hu hv).numInterior ≠ 1 := by
      rw [pivot_numInterior]; exact h2
    unfold toZXDiagram
    rw [dite_eq_right h2', dite_eq_right h2]

set_option linter.deprecated false in
/-- The pivot preserves ZX equivalence of the `toZXDiagram` images, by
    `toZXDiagram_pivot`. -/
theorem pivot_equiv (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v) :
    (g.pivot u v hu hv).toZXDiagram ≃zx g.toZXDiagram := by
  rw [toZXDiagram_pivot]
  exact equiv_refl _

end ZXGraph

end CatCrypt.Quantum.ZXGraph
