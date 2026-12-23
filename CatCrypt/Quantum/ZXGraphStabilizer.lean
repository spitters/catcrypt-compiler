/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphBoundary

/-!
# The stabilizer fragment of a graph-like ZX graph

A `ZXGraph` is in the stabilizer fragment when every interior phase is an integer
multiple of `π/2` (`IsStabilizer`). Backens' completeness theorem for stabilizer
quantum mechanics is stated over this fragment, and the graph rewrites whose
denotational soundness is proved in `ZXGraphDenote` — `localComplementLC` and
`pivotLC` — are the rewrites its normal-form reduction uses.

The fragment is where the rewrites' phase hypotheses live: a *Pauli* phase is a
multiple of `π`, a *proper Clifford* phase is a Clifford phase that is not Pauli,
and `localComplementLC_preserves_clifford` applies at a proper Clifford vertex
while `pivotLCgen_preserves` applies at a pair of adjacent Pauli vertices.

Phases are real numbers, so a Clifford phase is not one of four values but one of
four values modulo `2π`. `graphDenote` sees a phase only through
`Complex.exp (I * α)`, so `graphDenote_congr_exp` is what carries a
phase to its representative; `expPhase_eq_of_clifford` computes the four values.

## Main definitions

* `IsPauliPhase`, `IsCliffordPhase`, `IsProperCliffordPhase` — the phase strata.
* `IsStabilizer` — every interior phase of the graph is Clifford.
* `IsPhaseNormal` — every interior phase is one of `0`, `π/2`, `π`, `-(π/2)`.
* `normalisePhases` — the graph with each phase at its representative.
* `connected`, `connectedCount` — the vertices an edge touches, and their number.
* `IsLCSite` — a vertex the local-complementation rule applies at.

## Main results

* `IsCliffordPhase` is closed under `+`, `-`, and under adding `±π/2`; the Pauli
  phases are closed under `+` and `-`.
* `expPhase_eq_of_clifford`, `exists_cliffordRep` — the exponential of a Clifford
  phase is one of `1`, `I`, `-1`, `-I`, hence equals that of a representative
  drawn from `{0, π/2, π, -π/2}`.
* `graphDenote_normalisePhases` — normalising the phases preserves the
  denotation exactly.
* `isStabilizer_localComplementLC`, `isStabilizer_pivotLC`,
  `isStabilizer_pivotLCgen` — the fragment is closed under the sound rewrites.
* `connectedCount_localComplementShift_lt`, `connectedCount_pivotLC_lt` — each
  rewrite strictly decreases the measure at a vertex an edge touches.
* `exists_step_of_lcSite`, `exists_step_of_pivotSite` — one step of the reduction:
  sound up to a nonzero scalar, inside the fragment, and measure-decreasing.
* `exists_reduced` — the reduction reaches a graph with no site of either kind.
* `connectedBelow` — the measure that survives subdivision, and the three
  `connectedBelow_*_lt` / `_le` results against it.
* `graphDenote_insulateList` — any sequence of edge subdivisions preserves the
  denotation exactly.
* `exists_insulated` — subdividing a vertex's boundary edges one at a time makes
  every neighbour of it interior, at no cost to the denotation.
* `exists_step_of_boundaryAdjacent` — the third elimination with no restriction
  on the neighbour.
  every neighbour of it interior.
* `exists_step_of_boundaryPivotSite` — the third elimination: subdivide the one
  boundary edge, then pivot.
* `exists_reduced_pauli_independent` — the reduced form, positively: the interior
  spiders carry Pauli phases and are pairwise non-adjacent.
* `exists_step_of_properClifford`, `exists_step_of_boundaryAdjacent` — the two
  steps after insulation, with no condition on the vertex's neighbourhood.
* `exists_no_step` — the reduction run to exhaustion below a fixed index.
* `exists_normalForm` — the remaining form, positively: every marked vertex an
  edge still touches is Pauli, and every interior neighbour of such a vertex that
  is an interior spider is proper Clifford.
* `exists_step_of_markedSpider`, `exists_step_of_markedInterior` — a step at any
  marked interior vertex an edge touches, with no hypothesis on its phase or its
  neighbourhood.
* `exists_stabilizerNormalForm` — the normal form: every vertex of the original
  graph is on the boundary or isolated.
* `hadamard_phase_sum` — the kernel of a phased subdivision, the first step
  towards vertex operators on a boundary wire.
* `extendEdgePhase` — that subdivision, agreeing with `ZXGraph.extendEdge` at
  phase `0`.

## References

* Backens — *The ZX-calculus is complete for stabilizer quantum mechanics*,
  New Journal of Physics 16, 093021 (2014).
* Duncan, Kissinger, Perdrix, van de Wetering — *Graph-theoretic Simplification
  of Quantum Circuits with the ZX-calculus*, Quantum 4, 279 (2020), §5.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

-- The graph transforms keep `numInterior` (`extendEdge` adds two); unfolding them
-- when implicit arguments are checked lets `Fin g.totalVertices` and
-- `Fin (f g).totalVertices` be identified.
attribute [local implicit_reducible] ZXGraph.shiftPhase ZXGraph.complementEdgesIn
  ZXGraph.shiftNeighbourPhases ZXGraph.isolateVertex ZXGraph.localComplementShift
  ZXGraph.localComplementLC ZXGraph.negPhases ZXGraph.pivotLC ZXGraph.pivotLCgen
  ZXGraph.extendEdge

/-! ## Phase strata -/

/-- A phase is *Pauli* when it is an integer multiple of `π`. -/
def IsPauliPhase (α : ℝ) : Prop := ∃ k : ℤ, α = k * Real.pi

/-- A phase is *Clifford* when it is an integer multiple of `π/2`. -/
def IsCliffordPhase (α : ℝ) : Prop := ∃ k : ℤ, α = k * (Real.pi / 2)

/-- A phase is *proper Clifford* when it is Clifford but not Pauli, i.e. an odd
    multiple of `π/2`. -/
def IsProperCliffordPhase (α : ℝ) : Prop := IsCliffordPhase α ∧ ¬ IsPauliPhase α

lemma isCliffordPhase_of_isPauliPhase {α : ℝ} (h : IsPauliPhase α) :
    IsCliffordPhase α := by
  obtain ⟨k, hk⟩ := h
  exact ⟨2 * k, by push_cast; rw [hk]; ring⟩

@[simp] lemma isPauliPhase_zero : IsPauliPhase (0 : ℝ) := ⟨0, by simp⟩

@[simp] lemma isPauliPhase_pi : IsPauliPhase Real.pi := ⟨1, by simp⟩

@[simp] lemma isCliffordPhase_zero : IsCliffordPhase (0 : ℝ) := ⟨0, by simp⟩

@[simp] lemma isCliffordPhase_pi_div_two : IsCliffordPhase (Real.pi / 2) :=
  ⟨1, by simp⟩

@[simp] lemma isCliffordPhase_neg_pi_div_two : IsCliffordPhase (-(Real.pi / 2)) :=
  ⟨-1, by simp⟩

lemma IsPauliPhase.add {α β : ℝ} (ha : IsPauliPhase α) (hb : IsPauliPhase β) :
    IsPauliPhase (α + β) := by
  obtain ⟨j, hj⟩ := ha; obtain ⟨k, hk⟩ := hb
  exact ⟨j + k, by push_cast; rw [hj, hk]; ring⟩

lemma IsPauliPhase.neg {α : ℝ} (ha : IsPauliPhase α) : IsPauliPhase (-α) := by
  obtain ⟨j, hj⟩ := ha
  exact ⟨-j, by push_cast; rw [hj]; ring⟩

lemma IsCliffordPhase.add {α β : ℝ} (ha : IsCliffordPhase α)
    (hb : IsCliffordPhase β) : IsCliffordPhase (α + β) := by
  obtain ⟨j, hj⟩ := ha; obtain ⟨k, hk⟩ := hb
  exact ⟨j + k, by push_cast; rw [hj, hk]; ring⟩

lemma IsCliffordPhase.neg {α : ℝ} (ha : IsCliffordPhase α) :
    IsCliffordPhase (-α) := by
  obtain ⟨j, hj⟩ := ha
  exact ⟨-j, by push_cast; rw [hj]; ring⟩

lemma IsCliffordPhase.sub {α β : ℝ} (ha : IsCliffordPhase α)
    (hb : IsCliffordPhase β) : IsCliffordPhase (α - β) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

/-- The phase shift `localComplementLC` applies to the interior neighbours of the
    complemented vertex keeps the fragment. -/
lemma IsCliffordPhase.sub_pi_div_two {α : ℝ} (ha : IsCliffordPhase α) :
    IsCliffordPhase (α + -(Real.pi / 2)) :=
  ha.add isCliffordPhase_neg_pi_div_two

/-- The phase shift `pivotLCgen` applies to its regions keeps the fragment. -/
lemma IsCliffordPhase.add_pi {α : ℝ} (ha : IsCliffordPhase α) :
    IsCliffordPhase (α + Real.pi) :=
  ha.add (isCliffordPhase_of_isPauliPhase isPauliPhase_pi)

/-! ## Exponentials of Clifford phases -/

/-- `exp (I · k·(π/2)) = I ^ k`. -/
lemma expPhase_int_mul (k : ℤ) :
    Complex.exp (Complex.I * ((k : ℝ) * (Real.pi / 2) : ℝ)) = Complex.I ^ k := by
  have h : (Complex.I * (((k : ℝ) * (Real.pi / 2) : ℝ) : ℂ))
      = (k : ℂ) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h, Complex.exp_intCast_mul, exp_pi_div_two_eq_I]


/-- `Complex.I` has order four, so an integer power of `I` is one of four values. -/
lemma I_zpow_eq_of_emod (k : ℤ) :
    Complex.I ^ k = Complex.I ^ (k % 4) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod k 4]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
  rw [show ((4 : ℤ)) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four,
    one_zpow, one_mul]

/-- The exponential of a Clifford phase is one of `1`, `I`, `-1`, `-I`. -/
theorem expPhase_eq_of_clifford {α : ℝ} (h : IsCliffordPhase α) :
    Complex.exp (Complex.I * α) = 1 ∨ Complex.exp (Complex.I * α) = Complex.I ∨
      Complex.exp (Complex.I * α) = -1 ∨ Complex.exp (Complex.I * α) = -Complex.I := by
  obtain ⟨k, hk⟩ := h
  subst hk
  rw [expPhase_int_mul, I_zpow_eq_of_emod]
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  interval_cases h : (k % 4)
  · left; norm_num
  · right; left; norm_num
  · right; right; left
    rw [show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact Complex.I_sq
  · right; right; right
    rw [show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, Complex.I_sq]
    ring

/-- Every Clifford phase has the same exponential as one of `0`, `π/2`, `π`,
    `-(π/2)`. This is the phase normalisation that
    `graphDenote_congr_exp` consumes: a graph in the stabilizer
    fragment has the same denotation as one whose phases are those four values. -/
theorem exists_cliffordRep {α : ℝ} (h : IsCliffordPhase α) :
    ∃ β : ℝ, (β = 0 ∨ β = Real.pi / 2 ∨ β = Real.pi ∨ β = -(Real.pi / 2)) ∧
      Complex.exp (Complex.I * α) = Complex.exp (Complex.I * β) := by
  have hexp := expPhase_eq_of_clifford h
  have e0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have e1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I :=
    exp_pi_div_two_eq_I
  have e2 : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show (Complex.I * ((Real.pi : ℝ) : ℂ)) = ((Real.pi : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    simp
  have e3 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [show (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))
        = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rcases hexp with h' | h' | h' | h'
  · exact ⟨0, Or.inl rfl, by rw [h', e0]⟩
  · exact ⟨Real.pi / 2, Or.inr (Or.inl rfl), by rw [h', e1]⟩
  · exact ⟨Real.pi, Or.inr (Or.inr (Or.inl rfl)), by rw [h', e2]⟩
  · exact ⟨-(Real.pi / 2), Or.inr (Or.inr (Or.inr rfl)), by rw [h', e3]⟩

/-! ## The fragment on graphs -/

/-- A graph is in the stabilizer fragment when every interior phase is Clifford. -/
def IsStabilizer (g : ZXGraph m n) : Prop := ∀ i, IsCliffordPhase (g.phase i)

lemma isCliffordPhase_ite {c : Prop} [Decidable c] :
    IsCliffordPhase (if c then Real.pi else 0) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; exact isCliffordPhase_of_isPauliPhase isPauliPhase_pi
  · rw [ite_eq_right hc]; exact isCliffordPhase_zero

/-- The fragment is closed under the corrected local complementation. -/
theorem isStabilizer_localComplementLC {g : ZXGraph m n} (hg : IsStabilizer g)
    (v : Fin g.totalVertices) : IsStabilizer (g.localComplementLC v) := by
  intro i
  rw [localComplementLC_phase]
  split_ifs
  · exact (hg i).sub_pi_div_two
  · exact hg i

/-- The fragment is closed under the corrected pivot. -/
theorem isStabilizer_pivotLC {g : ZXGraph m n} (hg : IsStabilizer g)
    (u v : Fin g.totalVertices) : IsStabilizer (g.pivotLC u v) := by
  intro i
  rw [ZXGraph.pivotLC_phase]
  split_ifs
  · exact (hg i).add_pi
  · exact hg i

/-- The fragment is closed under the general Pauli pivot. -/
theorem isStabilizer_pivotLCgen {g : ZXGraph m n} (hg : IsStabilizer g)
    (u v : Fin g.totalVertices) (pu pv : Bool) :
    IsStabilizer (g.pivotLCgen u v pu pv) := by
  intro i
  rw [ZXGraph.pivotLCgen_phase]
  dsimp only
  split_ifs <;> (try simp only [add_zero]) <;>
    first
      | exact isCliffordPhase_zero
      | exact hg i
      | exact (hg i).add_pi
      | exact ((hg i).add_pi).add_pi
      | exact (((hg i).add_pi).add_pi).add_pi

/-- The fragment is closed under phase negation. -/
theorem isStabilizer_negPhases {g : ZXGraph m n} (hg : IsStabilizer g) :
    IsStabilizer (ZXGraph.negPhases g) := fun i => (hg i).neg

/-! ## Phase normalisation

Backens' normal form is stated for phases drawn from `{0, π/2, π, -π/2}`. A
Clifford phase is any integer multiple of `π/2`, so normalising means replacing
each phase by the representative with the same exponential — which
`graphDenote` cannot distinguish. -/

/-- Every interior phase lies in `{0, π/2, π, -π/2}`. -/
def IsPhaseNormal (g : ZXGraph m n) : Prop :=
  ∀ i, g.phase i = 0 ∨ g.phase i = Real.pi / 2 ∨ g.phase i = Real.pi
    ∨ g.phase i = -(Real.pi / 2)

/-- The graph with every Clifford phase replaced by its representative in
    `{0, π/2, π, -π/2}`, with the adjacency untouched. -/
def normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i => Classical.choose (exists_cliffordRep (hg i))
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

attribute [local implicit_reducible] normalisePhases

@[simp] lemma normalisePhases_numInterior (g : ZXGraph m n) (hg : IsStabilizer g) :
    (normalisePhases g hg).numInterior = g.numInterior := rfl

@[simp] lemma normalisePhases_adj (g : ZXGraph m n) (hg : IsStabilizer g)
    (i j : Fin g.totalVertices) : (normalisePhases g hg).adj i j = g.adj i j := rfl

/-- The normalised graph is phase-normal. -/
theorem isPhaseNormal_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g) :
    IsPhaseNormal (normalisePhases g hg) :=
  fun i => (Classical.choose_spec (exists_cliffordRep (hg i))).1

/-- The normalised graph is still in the fragment. -/
theorem isStabilizer_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g) :
    IsStabilizer (normalisePhases g hg) := by
  intro i
  rcases isPhaseNormal_normalisePhases g hg i with h | h | h | h <;> rw [h]
  · exact isCliffordPhase_zero
  · exact isCliffordPhase_pi_div_two
  · exact isCliffordPhase_of_isPauliPhase isPauliPhase_pi
  · exact isCliffordPhase_neg_pi_div_two

/-- **Phase normalisation preserves the denotation.** A graph in the stabilizer
    fragment denotes the same matrix as the graph with each phase replaced by its
    representative in `{0, π/2, π, -π/2}`: `graphDenote` reads a phase only
    through `Complex.exp (I * α)`, and the representative has the same
    exponential. -/
theorem graphDenote_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g) :
    graphDenote (normalisePhases g hg) = graphDenote g := by
  refine graphDenote_congr_exp (normalisePhases g hg) g rfl (fun i j => rfl)
    (fun v hv => ?_)
  exact (Classical.choose_spec (exists_cliffordRep (hg _))).2.symm

/-- Every graph in the stabilizer fragment has the same denotation as a
    phase-normal graph in the fragment. -/
theorem exists_phaseNormal (g : ZXGraph m n) (hg : IsStabilizer g) :
    ∃ g' : ZXGraph m n, IsPhaseNormal g' ∧ IsStabilizer g' ∧
      g'.numInterior = g.numInterior ∧ graphDenote g' = graphDenote g :=
  ⟨normalisePhases g hg, isPhaseNormal_normalisePhases g hg,
    isStabilizer_normalisePhases g hg, rfl, graphDenote_normalisePhases g hg⟩


/-! ## The elimination measure

`localComplementLC` isolates the vertex it acts at rather than deleting it, and
`pivotLC` isolates both of its vertices. The count of vertices some edge touches
is therefore what decreases along a reduction: no isolated vertex can become
connected, since only a neighbour of the rewritten vertex gains an edge. This is
the termination argument of the reduction to a normal form, adapted to a model
where a vertex is isolated rather than removed. -/

/-- The vertices some edge touches. -/
def connected (g : ZXGraph m n) : Finset (Fin g.totalVertices) :=
  Finset.univ.filter (fun v => ∃ w, g.adj v w = true)

/-- The number of vertices some edge touches. -/
def connectedCount (g : ZXGraph m n) : ℕ := (connected g).card

lemma mem_connected {g : ZXGraph m n} {v : Fin g.totalVertices} :
    v ∈ connected g ↔ ∃ w, g.adj v w = true := by
  simp [connected]

/-- Local complementation leaves `v` untouched by any edge, and gives an edge
    only to vertices that already had one. The shift plays no part: it touches
    only phases. -/
lemma connected_localComplementShift_subset (g : ZXGraph m n)
    (v : Fin g.totalVertices) (δ : ℝ) :
    connected (g.localComplementShift v δ) ⊆ (connected g).erase v := by
  intro w hw
  rw [mem_connected] at hw
  obtain ⟨u, hu⟩ := hw
  rw [ZXGraph.localComplementShift_adj] at hu
  split_ifs at hu with h1 h2
  · have hwv : w ≠ v := fun h => h1 (Or.inl h)
    refine Finset.mem_erase.mpr ⟨hwv, mem_connected.mpr ⟨v, ?_⟩⟩
    rw [g.adj_symm]
    exact (mem_neighbours g v w).mp h2.1
  · have hwv : w ≠ v := fun h => h1 (Or.inl h)
    exact Finset.mem_erase.mpr ⟨hwv, mem_connected.mpr ⟨u, hu⟩⟩

/-- The measure strictly decreases at a vertex some edge touches. -/
theorem connectedCount_localComplementShift_lt (g : ZXGraph m n)
    (v : Fin g.totalVertices) (δ : ℝ) (hv : ∃ w, g.adj v w = true) :
    connectedCount (g.localComplementShift v δ) < connectedCount g := by
  have hmem : v ∈ connected g := mem_connected.mpr hv
  have hsub : (connected (g.localComplementShift v δ)).card ≤ ((connected g).erase v).card :=
    Finset.card_le_card (connected_localComplementShift_subset g v δ)
  rw [Finset.card_erase_of_mem hmem] at hsub
  have hpos : 0 < (connected g).card := Finset.card_pos.mpr ⟨v, hmem⟩
  unfold connectedCount
  omega

/-- The pivot at `u, v` leaves both untouched by any edge, and gives an edge only
    to vertices that already had one. -/
lemma connected_pivotLC_subset (g : ZXGraph m n) (u v : Fin g.totalVertices) :
    connected (g.pivotLC u v) ⊆ ((connected g).erase u).erase v := by
  intro w hw
  rw [mem_connected] at hw
  obtain ⟨x, hx⟩ := hw
  rw [ZXGraph.pivotLC_adj] at hx
  split_ifs at hx with h1 h2
  · have hwu : w ≠ u := fun h => h1 (Or.inl h)
    have hwv : w ≠ v := fun h => h1 (Or.inr (Or.inr (Or.inl h)))
    refine Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, mem_connected.mpr ?_⟩⟩
    rcases h2.1 with h | h
    · exact ⟨u, by rw [g.adj_symm]; exact h⟩
    · exact ⟨v, by rw [g.adj_symm]; exact h⟩
  · have hwu : w ≠ u := fun h => h1 (Or.inl h)
    have hwv : w ≠ v := fun h => h1 (Or.inr (Or.inr (Or.inl h)))
    exact Finset.mem_erase.mpr
      ⟨hwv, Finset.mem_erase.mpr ⟨hwu, mem_connected.mpr ⟨x, hx⟩⟩⟩



/-- The fragment is closed under the `-π/2` local complementation. -/
theorem isStabilizer_localComplementLCneg {g : ZXGraph m n} (hg : IsStabilizer g)
    (v : Fin g.totalVertices) : IsStabilizer (g.localComplementLCneg v) := by
  intro i
  show IsCliffordPhase (if _ then _ + Real.pi / 2 else _)
  split_ifs
  · exact (hg i).add isCliffordPhase_pi_div_two
  · exact hg i

/-- The pivot removes both of its vertices from the connected set. -/
theorem connectedCount_pivotLC_lt (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (huv : u ≠ v) (hu : ∃ w, g.adj u w = true) (hv : ∃ w, g.adj v w = true) :
    connectedCount (g.pivotLC u v) < connectedCount g := by
  have hmemu : u ∈ connected g := mem_connected.mpr hu
  have hmemv : v ∈ connected g := mem_connected.mpr hv
  have hmemv' : v ∈ (connected g).erase u :=
    Finset.mem_erase.mpr ⟨fun h => huv h.symm, hmemv⟩
  have hsub : (connected (g.pivotLC u v)).card ≤ (((connected g).erase u).erase v).card :=
    Finset.card_le_card (connected_pivotLC_subset g u v)
  rw [Finset.card_erase_of_mem hmemv', Finset.card_erase_of_mem hmemu] at hsub
  have hpos : 0 < (connected g).card := Finset.card_pos.mpr ⟨u, hmemu⟩
  unfold connectedCount
  omega

/-! ## One step of the reduction -/

/-- The phase of a vertex, `0` at a boundary vertex. -/
def phaseAt (g : ZXGraph m n) (v : Fin g.totalVertices) : ℝ :=
  if h : g.isInterior v then g.phase (interiorIndex g v h) else 0

/-- A vertex the local-complementation rule applies at: interior, every
    neighbour interior, touched by an edge, and carrying a proper Clifford phase
    in normal form. -/
def IsLCSite (g : ZXGraph m n) (v : Fin g.totalVertices) : Prop :=
  g.isInterior v ∧ allNeighboursInterior g v ∧
    (∃ w, g.adj v w = true) ∧
    (phaseAt g v = Real.pi / 2 ∨ phaseAt g v = -(Real.pi / 2))

/-- **One step of the reduction to a normal form.** At a vertex the rule applies
    at, local complementation preserves the denotation up to a nonzero scalar,
    keeps the stabilizer fragment, and strictly decreases the number of vertices
    an edge touches. Iterating it is the reduction Backens' normal form runs;
    `connectedCount` is what makes the iteration terminate. -/
theorem exists_step_of_lcSite (g : ZXGraph m n) (hg : IsStabilizer g)
    (v : Fin g.totalVertices) (hv : IsLCSite g v) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedCount g' < connectedCount g := by
  obtain ⟨hint, hnb, hconn, hph⟩ := hv
  rcases hph with h | h
  · refine ⟨g.localComplementLC v, ?_, isStabilizer_localComplementLC hg v,
      connectedCount_localComplementShift_lt g v _ hconn⟩
    refine localComplementLC_preserves_clifford g v hint ?_ hnb
    rw [phaseAt, dite_eq_left hint] at h
    exact h
  · refine ⟨g.localComplementLCneg v, ?_, isStabilizer_localComplementLCneg hg v,
      connectedCount_localComplementShift_lt g v _ hconn⟩
    refine localComplementLCneg_preserves_clifford g v hint ?_ hnb
    rw [phaseAt, dite_eq_left hint] at h
    exact h

/-! ## The reduction loop

A step rewrites at a site and then renormalises the phases, which leaves the
adjacency — hence the measure — untouched. Iterating on the measure reaches a
graph with no site left. -/

@[simp] lemma connectedCount_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g) :
    connectedCount (normalisePhases g hg) = connectedCount g := rfl

/-- One step, staying phase-normal: rewrite at the site, then move every phase
    back to its representative. Renormalising preserves the denotation and the
    adjacency, so the measure still drops. -/
theorem exists_step_normal (g : ZXGraph m n) (hg : IsStabilizer g)
    (v : Fin g.totalVertices) (hv : IsLCSite g v) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      connectedCount g' < connectedCount g := by
  obtain ⟨g1, heq1, hg1, hlt1⟩ := exists_step_of_lcSite g hg v hv
  refine ⟨normalisePhases g1 hg1, isStabilizer_normalisePhases g1 hg1,
    isPhaseNormal_normalisePhases g1 hg1, ?_, ?_⟩
  · exact ((graphDenote_normalisePhases g1 hg1) ▸ heq1)
  · exact (connectedCount_normalisePhases g1 hg1) ▸ hlt1


/-! ## Pivot sites

The second elimination of the reduction: an adjacent pair of interior Pauli
vertices, removed by `pivotLCgen`. Its adjacency is `pivotLC`'s, so the measure
argument is the one already proved. -/

/-- A pair the pivot applies at: adjacent interior vertices, each with every
    neighbour interior, each carrying a Pauli phase in normal form. -/
def IsPivotSite (g : ZXGraph m n) (u v : Fin g.totalVertices) : Prop :=
  g.isInterior u ∧ g.isInterior v ∧ g.adj u v = true ∧
    allNeighboursInterior g u ∧ allNeighboursInterior g v ∧
    (phaseAt g u = 0 ∨ phaseAt g u = Real.pi) ∧
    (phaseAt g v = 0 ∨ phaseAt g v = Real.pi)

theorem connectedCount_pivotLCgen_lt (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) (huv : u ≠ v) (hu : ∃ w, g.adj u w = true)
    (hv : ∃ w, g.adj v w = true) :
    connectedCount (g.pivotLCgen u v pu pv) < connectedCount g :=
  connectedCount_pivotLC_lt g u v huv hu hv

/-- **One pivot step.** At an adjacent pair of interior Pauli vertices the
    general pivot preserves the denotation up to a nonzero scalar, keeps the
    stabilizer fragment, and drops the measure. -/
theorem exists_step_of_pivotSite (g : ZXGraph m n) (hg : IsStabilizer g)
    (u v : Fin g.totalVertices) (h : IsPivotSite g u v) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedCount g' < connectedCount g := by
  obtain ⟨hu, hv, hadj, hnbu, hnbv, hphu, hphv⟩ := h
  have huv : u ≠ v := by
    rintro rfl; rw [g.adj_irrefl] at hadj; exact Bool.noConfusion hadj
  have hcu : ∃ w, g.adj u w = true := ⟨v, hadj⟩
  have hcv : ∃ w, g.adj v w = true := ⟨u, by rw [g.adj_symm]; exact hadj⟩
  rw [phaseAt, dite_eq_left hu] at hphu
  rw [phaseAt, dite_eq_left hv] at hphv
  rcases hphu with hpu | hpu <;> rcases hphv with hpv | hpv
  · exact ⟨g.pivotLCgen u v false false,
      pivotLCgen_preserves g u v hu hv false false hadj (by simpa using hpu)
        (by simpa using hpv) hnbu hnbv,
      isStabilizer_pivotLCgen hg u v false false,
      connectedCount_pivotLCgen_lt g u v false false huv hcu hcv⟩
  · exact ⟨g.pivotLCgen u v false true,
      pivotLCgen_preserves g u v hu hv false true hadj (by simpa using hpu)
        (by simpa using hpv) hnbu hnbv,
      isStabilizer_pivotLCgen hg u v false true,
      connectedCount_pivotLCgen_lt g u v false true huv hcu hcv⟩
  · exact ⟨g.pivotLCgen u v true false,
      pivotLCgen_preserves g u v hu hv true false hadj (by simpa using hpu)
        (by simpa using hpv) hnbu hnbv,
      isStabilizer_pivotLCgen hg u v true false,
      connectedCount_pivotLCgen_lt g u v true false huv hcu hcv⟩
  · exact ⟨g.pivotLCgen u v true true,
      pivotLCgen_preserves g u v hu hv true true hadj (by simpa using hpu)
        (by simpa using hpv) hnbu hnbv,
      isStabilizer_pivotLCgen hg u v true true,
      connectedCount_pivotLCgen_lt g u v true true huv hcu hcv⟩

/-! ## The reduced form -/

/-- No local-complementation site and no pivot site: the Clifford-fragment case
    of the form Duncan–Kissinger–Perdrix–van de Wetering Theorem 5.4 reaches. -/
def IsReduced (g : ZXGraph m n) : Prop :=
  (∀ v : Fin g.totalVertices, ¬ IsLCSite g v) ∧
    (∀ u v : Fin g.totalVertices, ¬ IsPivotSite g u v)

/-- One step at either kind of site, landing phase-normal. -/
theorem exists_step_of_site (g : ZXGraph m n) (hg : IsStabilizer g)
    (h : ¬ IsReduced g) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      connectedCount g' < connectedCount g := by
  have hstep : ∃ g1 : ZXGraph m n,
      ZXGraph.GraphEquiv (graphDenote g1) (graphDenote g) ∧
      IsStabilizer g1 ∧ connectedCount g1 < connectedCount g := by
    by_cases hlc : ∀ v : Fin g.totalVertices, ¬ IsLCSite g v
    · have hpv : ¬ ∀ u v : Fin g.totalVertices, ¬ IsPivotSite g u v := by
        intro hp; exact h ⟨hlc, hp⟩
      push Not at hpv
      obtain ⟨u, v, hsite⟩ := hpv
      exact exists_step_of_pivotSite g hg u v hsite
    · push Not at hlc
      obtain ⟨v, hv⟩ := hlc
      exact exists_step_of_lcSite g hg v hv
  obtain ⟨g1, heq1, hg1, hlt1⟩ := hstep
  exact ⟨normalisePhases g1 hg1, isStabilizer_normalisePhases g1 hg1,
    isPhaseNormal_normalisePhases g1 hg1,
    (graphDenote_normalisePhases g1 hg1) ▸ heq1,
    (connectedCount_normalisePhases g1 hg1) ▸ hlt1⟩

/-- **The reduction reaches a reduced graph.** Every phase-normal graph in the
    stabilizer fragment denotes, up to a nonzero scalar, a phase-normal graph in
    the fragment with no local-complementation site and no pivot site. This is
    the Clifford case of Theorem 5.4: the eliminations available are local
    complementation at a proper Clifford vertex and the pivot at an adjacent
    Pauli pair, and `connectedCount` bounds how often either can fire. -/
theorem exists_reduced_of_phaseNormal (g : ZXGraph m n) (hg : IsStabilizer g)
    (hn : IsPhaseNormal g) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧ IsReduced g' := by
  suffices hloop : ∀ N : ℕ, ∀ g0 : ZXGraph m n, IsStabilizer g0 → IsPhaseNormal g0 →
      connectedCount g0 = N →
      ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
        ZXGraph.GraphEquiv (graphDenote g') (graphDenote g0) ∧ IsReduced g' by
    exact hloop (connectedCount g) g hg hn rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g0 hg0 hn0 hN
    by_cases h : IsReduced g0
    · exact ⟨g0, hg0, hn0, ZXGraph.GraphEquiv.refl _, h⟩
    · obtain ⟨g1, hg1, hn1, heq1, hlt1⟩ := exists_step_of_site g0 hg0 h
      obtain ⟨g2, hg2, hn2, heq2, hred⟩ :=
        ih (connectedCount g1) (hN ▸ hlt1) g1 hg1 hn1 rfl
      exact ⟨g2, hg2, hn2, heq2.trans heq1, hred⟩

/-- Every graph in the stabilizer fragment reduces: normalise the phases, then
    run the loop. -/
theorem exists_reduced (g : ZXGraph m n) (hg : IsStabilizer g) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧ IsReduced g' := by
  obtain ⟨g1, hg1, hn1, heq1, hred⟩ :=
    exists_reduced_of_phaseNormal (normalisePhases g hg)
      (isStabilizer_normalisePhases g hg) (isPhaseNormal_normalisePhases g hg)
  exact ⟨g1, hg1, hn1, (graphDenote_normalisePhases g hg) ▸ heq1, hred⟩

/-! ## What the reduced form says

`IsReduced` is stated negatively, as the absence of a site. On a phase-normal
stabilizer graph it has a positive reading, and it is the Clifford case of
Duncan–Kissinger–Perdrix–van de Wetering Theorem 5.4: the spiders their §5 calls
*interior* — not connected to an input or an output — carry Pauli phases and are
pairwise non-adjacent. -/

/-- A spider that is *interior* in the sense of Duncan et al. §5: it is not a
    boundary vertex and it is not connected to one. -/
def IsInteriorSpider (g : ZXGraph m n) (v : Fin g.totalVertices) : Prop :=
  g.isInterior v ∧ allNeighboursInterior g v

/-- In a reduced phase-normal graph, a connected interior spider carries a Pauli
    phase: a proper Clifford phase there would be a local-complementation
    site. -/
theorem isPauli_of_isReduced (g : ZXGraph m n) (hn : IsPhaseNormal g)
    (hred : IsReduced g) (v : Fin g.totalVertices) (hv : IsInteriorSpider g v)
    (hconn : ∃ w, g.adj v w = true) :
    phaseAt g v = 0 ∨ phaseAt g v = Real.pi := by
  obtain ⟨hint, hnb⟩ := hv
  have hph : phaseAt g v = 0 ∨ phaseAt g v = Real.pi / 2 ∨ phaseAt g v = Real.pi
      ∨ phaseAt g v = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hint]; exact hn _
  rcases hph with h | h | h | h
  · exact Or.inl h
  · exact absurd ⟨hint, hnb, hconn, Or.inl h⟩ (hred.1 v)
  · exact Or.inr h
  · exact absurd ⟨hint, hnb, hconn, Or.inr h⟩ (hred.1 v)

/-- **In a reduced phase-normal graph no two interior spiders are adjacent.**
    Both would carry Pauli phases, and an adjacent Pauli pair is a pivot site. -/
theorem not_adj_of_isReduced (g : ZXGraph m n) (hn : IsPhaseNormal g)
    (hred : IsReduced g) (u v : Fin g.totalVertices)
    (hu : IsInteriorSpider g u) (hv : IsInteriorSpider g v) :
    g.adj u v = false := by
  by_contra hadj
  have hadj' : g.adj u v = true := by
    cases h : g.adj u v with
    | false => exact absurd h hadj
    | true => rfl
  have hcu : ∃ w, g.adj u w = true := ⟨v, hadj'⟩
  have hcv : ∃ w, g.adj v w = true := ⟨u, by rw [g.adj_symm]; exact hadj'⟩
  exact hred.2 u v ⟨hu.1, hv.1, hadj', hu.2, hv.2,
    isPauli_of_isReduced g hn hred u hu hcu,
    isPauli_of_isReduced g hn hred v hv hcv⟩

/-- **The reduced form, positively.** Every graph in the stabilizer fragment
    denotes, up to a nonzero scalar, a phase-normal graph in the fragment whose
    interior spiders carry Pauli phases and are pairwise non-adjacent. -/
theorem exists_reduced_pauli_independent (g : ZXGraph m n) (hg : IsStabilizer g) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      (∀ v : Fin g'.totalVertices, IsInteriorSpider g' v → (∃ w, g'.adj v w = true) →
        phaseAt g' v = 0 ∨ phaseAt g' v = Real.pi) ∧
      (∀ u v : Fin g'.totalVertices, IsInteriorSpider g' u → IsInteriorSpider g' v →
        g'.adj u v = false) := by
  obtain ⟨g', hg', hn', heq', hred'⟩ := exists_reduced g hg
  exact ⟨g', hg', hn', heq',
    fun v hv hc => isPauli_of_isReduced g' hn' hred' v hv hc,
    fun u v hu hv => not_adj_of_isReduced g' hn' hred' u v hu hv⟩

/-! ## Iterated boundary extension

`extendEdge` subdivides one edge. A vertex with several boundary neighbours needs
one subdivision per boundary edge, and each of them changes `numInterior`, so the
iteration cannot carry `Fin`-indexed edges across steps. Natural-number indices
are stable — a boundary index stays a boundary index and an old vertex keeps its
value — so the iteration runs over `List (ℕ × ℕ)` and each step re-derives the
bounds it needs. The denotation is preserved exactly at every step. -/

/-- Subdivide the edge between the vertices at natural-number indices `a` and
    `b`, when the graph has one; otherwise leave the graph alone. -/
def extendEdgeNat (g : ZXGraph m n) (a b : ℕ) : ZXGraph m n :=
  if h : a < g.totalVertices ∧ b < g.totalVertices then
    if g.adj ⟨a, h.1⟩ ⟨b, h.2⟩ = true then g.extendEdge ⟨a, h.1⟩ ⟨b, h.2⟩ else g
  else g

/-- Subdividing an edge preserves the denotation exactly, and doing nothing
    preserves it too. -/
theorem graphDenote_extendEdgeNat (g : ZXGraph m n) (a b : ℕ) :
    graphDenote (extendEdgeNat g a b) = graphDenote g := by
  unfold extendEdgeNat
  split_ifs with h hadj
  · exact graphDenote_extendEdge g ⟨a, h.1⟩ ⟨b, h.2⟩ hadj
  · rfl
  · rfl

/-- The fresh vertices carry phase `0`, so the fragment is preserved. -/
theorem isStabilizer_extendEdgeNat {g : ZXGraph m n} (hg : IsStabilizer g)
    (a b : ℕ) : IsStabilizer (extendEdgeNat g a b) := by
  unfold extendEdgeNat
  split_ifs with h hadj
  · intro i
    rw [ZXGraph.extendEdge_phase]
    split_ifs
    · exact hg _
    · exact isCliffordPhase_zero
  · exact hg
  · exact hg

/-- Subdivide each edge of a list in turn. -/
def insulateList (g : ZXGraph m n) : List (ℕ × ℕ) → ZXGraph m n
  | [] => g
  | p :: rest => insulateList (extendEdgeNat g p.1 p.2) rest

/-- **Any sequence of edge subdivisions preserves the denotation exactly.** This
    is what makes the boundary extension usable in the reduction: it costs no
    scalar, so a reduction that interleaves it with the graph rewrites still
    reports the scalar of the rewrites alone. -/
theorem graphDenote_insulateList (g : ZXGraph m n) (l : List (ℕ × ℕ)) :
    graphDenote (insulateList g l) = graphDenote g := by
  induction l generalizing g with
  | nil => rfl
  | cons p rest ih =>
    rw [insulateList, ih, graphDenote_extendEdgeNat]

/-- The fragment is preserved by any sequence of subdivisions. -/
theorem isStabilizer_insulateList {g : ZXGraph m n} (hg : IsStabilizer g)
    (l : List (ℕ × ℕ)) : IsStabilizer (insulateList g l) := by
  induction l generalizing g with
  | nil => exact hg
  | cons p rest ih => exact ih (isStabilizer_extendEdgeNat hg p.1 p.2)

/-! ## A measure that survives subdivision

`connectedCount` counts every vertex an edge touches, and subdivision adds two
such vertices, so it cannot bound a reduction that interleaves subdivision with
the rewrites. Counting only the vertices below a fixed index does: the fresh
vertices of a subdivision are appended, so they are never counted, and an old
vertex gains an edge only if it is an endpoint of the subdivided edge, which it
already had. This is the marking of Duncan–Kissinger–Perdrix–van de Wetering
Theorem 5.4 — mark the interior Clifford spiders once, and no rule adds a marked
node — made concrete as an index bound. -/

/-- Some edge touches the vertex at natural-number index `a`. -/
def connNat (g : ZXGraph m n) (a : ℕ) : Prop :=
  ∃ b ∈ Finset.range g.totalVertices, g.adjNat a b = true

instance (g : ZXGraph m n) : DecidablePred (connNat g) :=
  fun _ => inferInstanceAs (Decidable (∃ _ ∈ _, _))

/-- The number of vertices below `N` that some edge touches. -/
def connectedBelow (g : ZXGraph m n) (N : ℕ) : ℕ :=
  ((Finset.range N).filter (connNat g)).card

lemma connNat_iff {g : ZXGraph m n} {a : ℕ} (ha : a < g.totalVertices) :
    connNat g a ↔ ∃ w : Fin g.totalVertices, g.adj ⟨a, ha⟩ w = true := by
  constructor
  · rintro ⟨b, hb, hab⟩
    rw [Finset.mem_range] at hb
    exact ⟨⟨b, hb⟩, by rw [← ZXGraph.adjNat_mk]; exact hab⟩
  · rintro ⟨w, hw⟩
    exact ⟨w.val, Finset.mem_range.mpr w.isLt, by
      show g.adjNat (⟨a, ha⟩ : Fin g.totalVertices).val w.val = true
      rw [ZXGraph.adjNat_mk]; exact hw⟩

lemma not_connNat_of_not_lt {g : ZXGraph m n} {a : ℕ} (ha : ¬ a < g.totalVertices) :
    ¬ connNat g a := by
  rintro ⟨b, _, hab⟩
  rw [ZXGraph.adjNat_of_not_lt g ha] at hab
  exact Bool.noConfusion hab
/-- `adjNat` on an extended graph is the extended natural-index adjacency. -/
lemma extendEdge_adjNat (g : ZXGraph m n) (x y : Fin g.totalVertices) {a b : ℕ}
    (ha : a < (g.extendEdge x y).totalVertices)
    (hb : b < (g.extendEdge x y).totalVertices) :
    (g.extendEdge x y).adjNat a b = ZXGraph.extendAdjNat g x y a b := by
  rw [ZXGraph.adjNat, dite_eq_left ha, dite_eq_left hb]; rfl

/-- Subdividing an existing edge does not newly connect a vertex of the original
    graph: the fresh vertices are adjacent only to the endpoints, which the edge
    already touched. -/
lemma connNat_extendEdge {g : ZXGraph m n} {x y : Fin g.totalVertices}
    (hxy : g.adj x y = true) {a : ℕ} (ha : a < g.totalVertices)
    (h : connNat (g.extendEdge x y) a) : connNat g a := by
  obtain ⟨b, hb, hab⟩ := h
  rw [Finset.mem_range] at hb
  have ha' : a < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  rw [extendEdge_adjNat g x y ha' hb, ZXGraph.extendAdjNat] at hab
  have hx : x.val < g.totalVertices := x.isLt
  have hy : y.val < g.totalVertices := y.isLt
  have hxa : connNat g x.val := ⟨y.val, Finset.mem_range.mpr hy, by
    rw [ZXGraph.adjNat_mk]; exact hxy⟩
  have hya : connNat g y.val := ⟨x.val, Finset.mem_range.mpr hx, by
    rw [ZXGraph.adjNat_mk, ZXGraph.adj_symm]; exact hxy⟩
  split_ifs at hab with h1 h2
  · -- an edge to a fresh vertex: `a` is `x` or `y`
    have hax : a = x.val ∨ a = y.val := by omega
    rcases hax with h | h <;> rw [h] <;> assumption
  · have hbg : b < g.totalVertices := by
      by_contra hbb
      rw [ZXGraph.adjNat, dite_eq_left ha, dite_eq_right hbb] at hab
      exact Bool.noConfusion hab
    exact ⟨b, Finset.mem_range.mpr hbg, hab⟩

/-- Subdividing does not increase the count of connected vertices below the old
    vertex count. -/
theorem connectedBelow_extendEdge_le (g : ZXGraph m n) (x y : Fin g.totalVertices)
    (hxy : g.adj x y = true) (N : ℕ) (hN : N ≤ g.totalVertices) :
    connectedBelow (g.extendEdge x y) N ≤ connectedBelow g N := by
  refine Finset.card_le_card ?_
  intro a ha
  rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
  exact ⟨ha.1, connNat_extendEdge hxy (by omega) ha.2⟩

/-- Subdivision only adds vertices. -/
lemma totalVertices_le_extendEdgeNat (g : ZXGraph m n) (a b : ℕ) :
    g.totalVertices ≤ (extendEdgeNat g a b).totalVertices := by
  unfold extendEdgeNat
  split_ifs
  · rw [ZXGraph.extendEdge_totalVertices]; omega
  · exact le_rfl
  · exact le_rfl

/-- The guarded subdivision does not increase the count either. -/
theorem connectedBelow_extendEdgeNat_le (g : ZXGraph m n) (a b : ℕ) (N : ℕ)
    (hN : N ≤ g.totalVertices) :
    connectedBelow (extendEdgeNat g a b) N ≤ connectedBelow g N := by
  unfold extendEdgeNat
  split_ifs with h hadj
  · exact connectedBelow_extendEdge_le g ⟨a, h.1⟩ ⟨b, h.2⟩ hadj N hN
  · exact le_rfl
  · exact le_rfl

/-- A list of subdivisions does not increase the count. -/
theorem connectedBelow_insulateList_le (g : ZXGraph m n) (l : List (ℕ × ℕ)) (N : ℕ)
    (hN : N ≤ g.totalVertices) :
    connectedBelow (insulateList g l) N ≤ connectedBelow g N := by
  induction l generalizing g with
  | nil => exact le_rfl
  | cons p rest ih =>
    refine le_trans (ih (extendEdgeNat g p.1 p.2) ?_)
      (connectedBelow_extendEdgeNat_le g p.1 p.2 N hN)
    exact le_trans hN (totalVertices_le_extendEdgeNat g p.1 p.2)


/-! ## The rewrites against the bounded measure -/

lemma connNat_iff_mem_connected {g : ZXGraph m n} {a : ℕ} (ha : a < g.totalVertices) :
    connNat g a ↔ (⟨a, ha⟩ : Fin g.totalVertices) ∈ connected g := by
  exact (connNat_iff ha).trans mem_connected.symm

/-- The pivot strictly decreases the bounded count when its first vertex is
    below the bound. -/
theorem connectedBelow_pivotLC_lt (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (N : ℕ) (huN : u.val < N) (hu : ∃ w, g.adj u w = true) :
    connectedBelow (g.pivotLC u v) N < connectedBelow g N := by
  have hmem : u.val ∈ (Finset.range N).filter (connNat g) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨huN, (connNat_iff u.isLt).mpr hu⟩
  have hsub : (Finset.range N).filter (connNat (g.pivotLC u v)) ⊆
      ((Finset.range N).filter (connNat g)).erase u.val := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨haN, hconn⟩ := ha
    have halt : a < g.totalVertices := by
      have := (Finset.mem_range.mpr haN)
      by_contra hc
      exact not_connNat_of_not_lt (by
        rw [ZXGraph.pivotLC_totalVertices]; exact hc) hconn
    have halt' : a < (g.pivotLC u v).totalVertices := by
      rw [ZXGraph.pivotLC_totalVertices]; exact halt
    have hmemc := (connNat_iff_mem_connected halt').mp hconn
    have := connected_pivotLC_subset g u v hmemc
    obtain ⟨hav, hrest⟩ := Finset.mem_erase.mp this
    obtain ⟨hau, hmg⟩ := Finset.mem_erase.mp hrest
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hcon
      exact hau (Fin.ext hcon)
    · rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨haN, (connNat_iff_mem_connected halt).mpr hmg⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  have hpos : 0 < ((Finset.range N).filter (connNat g)).card :=
    Finset.card_pos.mpr ⟨u.val, hmem⟩
  unfold connectedBelow
  omega

/-- The general pivot has the pivot's adjacency, so it decreases the bounded
    count too. -/
theorem connectedBelow_pivotLCgen_lt (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) (N : ℕ) (huN : u.val < N) (hu : ∃ w, g.adj u w = true) :
    connectedBelow (g.pivotLCgen u v pu pv) N < connectedBelow g N :=
  connectedBelow_pivotLC_lt g u v N huN hu

/-- Local complementation strictly decreases the bounded count when its vertex is
    below the bound. -/
theorem connectedBelow_localComplementShift_lt (g : ZXGraph m n)
    (v : Fin g.totalVertices) (δ : ℝ) (N : ℕ) (hvN : v.val < N)
    (hv : ∃ w, g.adj v w = true) :
    connectedBelow (g.localComplementShift v δ) N < connectedBelow g N := by
  have hmem : v.val ∈ (Finset.range N).filter (connNat g) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hvN, (connNat_iff v.isLt).mpr hv⟩
  have hsub : (Finset.range N).filter (connNat (g.localComplementShift v δ)) ⊆
      ((Finset.range N).filter (connNat g)).erase v.val := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    obtain ⟨haN, hconn⟩ := ha
    have halt : a < g.totalVertices := by
      by_contra hc
      exact not_connNat_of_not_lt (by
        show ¬ a < (g.localComplementShift v δ).totalVertices
        exact hc) hconn
    have halt' : a < (g.localComplementShift v δ).totalVertices := halt
    have hmemc := (connNat_iff_mem_connected halt').mp hconn
    have := connected_localComplementShift_subset g v δ hmemc
    obtain ⟨hav, hmg⟩ := Finset.mem_erase.mp this
    refine Finset.mem_erase.mpr ⟨fun hcon => hav (Fin.ext hcon), ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨haN, (connNat_iff_mem_connected halt).mpr hmg⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at hcard
  have hpos : 0 < ((Finset.range N).filter (connNat g)).card :=
    Finset.card_pos.mpr ⟨v.val, hmem⟩
  unfold connectedBelow
  omega

/-! ## Subdivision keeps interior spiders interior

The fresh vertices of a subdivision are interior, and an old vertex's remaining
neighbours are old neighbours, so a vertex whose neighbours were all interior
still has all neighbours interior — whichever edge was subdivided. -/

lemma allNeighboursInterior_extendEdge_cast (g : ZXGraph m n)
    (x y v : Fin g.totalVertices) (hv : allNeighboursInterior g v) :
    allNeighboursInterior (g.extendEdge x y) (ZXGraph.extendCast g x y v) := by
  intro z hz
  by_cases hzlt : z.val < g.totalVertices
  · have hvz : g.adjNat v.val z.val = true := by
      have hvlt : v.val < (g.extendEdge x y).totalVertices := by
        have := v.isLt; rw [ZXGraph.extendEdge_totalVertices]; omega
      have hzlt' : z.val < (g.extendEdge x y).totalVertices := z.isLt
      have hnat : (g.extendEdge x y).adjNat v.val z.val = true := by
        have hcast : (g.extendEdge x y).adjNat (ZXGraph.extendCast g x y v).val z.val = true := by
          rw [ZXGraph.adjNat_mk]; exact hz
        rwa [ZXGraph.extendCast_val] at hcast
      rw [extendEdge_adjNat g x y hvlt hzlt', ZXGraph.extendAdjNat] at hnat
      have hvlt' := v.isLt
      have hmn : m + n ≤ g.totalVertices := by rw [ZXGraph.totalVertices]; omega
      split_ifs at hnat with h1 h2
      · omega
      · exact hnat
    have : g.adj v ⟨z.val, hzlt⟩ = true := by
      rw [← ZXGraph.adjNat_mk]; exact hvz
    exact hv ⟨z.val, hzlt⟩ this
  · show m + n ≤ z.val
    have := ZXGraph.totalVertices (g := g)
    have hT : m + n ≤ g.totalVertices := by
      rw [ZXGraph.totalVertices]; omega
    omega

/-- Subdivision keeps an interior spider one, as long as it is not an endpoint of
    the subdivided edge — and it is one even then, since the fresh neighbour is
    interior. -/
lemma isInteriorSpider_extendEdge_cast (g : ZXGraph m n)
    (x y v : Fin g.totalVertices) (hv : IsInteriorSpider g v) :
    IsInteriorSpider (g.extendEdge x y) (ZXGraph.extendCast g x y v) :=
  ⟨ZXGraph.extendEdge_isInterior_cast g x y v hv.1,
    allNeighboursInterior_extendEdge_cast g x y v hv.2⟩

/-! ## The third elimination

An interior Pauli spider adjacent to a spider that touches the boundary. Duncan
–Kissinger–Perdrix–van de Wetering handle it with their equation (8): subdivide
the boundary edge, which makes the neighbour interior, then pivot. Subdivision
costs no scalar and does not raise `connectedBelow`; the pivot lowers it. -/

theorem isStabilizer_extendEdge {g : ZXGraph m n} (hg : IsStabilizer g)
    (x y : Fin g.totalVertices) : IsStabilizer (g.extendEdge x y) := by
  intro i
  rw [ZXGraph.extendEdge_phase]
  split_ifs
  · exact hg _
  · exact isCliffordPhase_zero

theorem isPhaseNormal_extendEdge {g : ZXGraph m n} (hn : IsPhaseNormal g)
    (x y : Fin g.totalVertices) : IsPhaseNormal (g.extendEdge x y) := by
  intro i
  rw [ZXGraph.extendEdge_phase]
  split_ifs
  · exact hn _
  · exact Or.inl rfl

/-- A vertex the third elimination applies at: an interior Pauli spider `v`
    adjacent to an interior Pauli vertex `w` whose only boundary neighbour is
    `b`. -/
def IsBoundaryPivotSite (g : ZXGraph m n) (v w b : Fin g.totalVertices) : Prop :=
  IsInteriorSpider g v ∧ g.isInterior w ∧ g.adj v w = true ∧
    ¬ g.isInterior b ∧ g.adj w b = true ∧
    (∀ u, g.adj w u = true → u = b ∨ g.isInterior u) ∧
    (phaseAt g v = 0 ∨ phaseAt g v = Real.pi) ∧
    (phaseAt g w = 0 ∨ phaseAt g w = Real.pi)

/-- **The third elimination.** Subdividing the one boundary edge of `w` makes it
    an interior spider without touching the denotation, and the pivot at `v, w`
    then applies: the result denotes the same matrix up to a nonzero scalar,
    stays in the stabilizer fragment, and strictly lowers the bounded count. -/
theorem exists_step_of_boundaryPivotSite (g : ZXGraph m n) (hg : IsStabilizer g)
    (v w b : Fin g.totalVertices) (N : ℕ) (hvN : v.val < N)
    (hN : N ≤ g.totalVertices) (h : IsBoundaryPivotSite g v w b) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedBelow g' N < connectedBelow g N := by
  obtain ⟨hv, hw, hadj, hbnd, hwb, hrest, hpv, hpw⟩ := h
  set g1 := g.extendEdge w b with hg1def
  have hvw : v ≠ w := by
    rintro rfl; rw [g.adj_irrefl] at hadj; exact Bool.noConfusion hadj
  have hvb : v ≠ b := by rintro rfl; exact hbnd hv.1
  -- the two vertices in the subdivided graph
  set v1 := ZXGraph.extendCast g w b v with hv1def
  set w1 := ZXGraph.extendCast g w b w with hw1def
  have hv1int : g1.isInterior v1 := ZXGraph.extendEdge_isInterior_cast g w b v hv.1
  have hw1int : g1.isInterior w1 := ZXGraph.extendEdge_isInterior_cast g w b w hw
  have hv1nb : allNeighboursInterior g1 v1 :=
    allNeighboursInterior_extendEdge_cast g w b v hv.2
  have hw1nb : allNeighboursInterior g1 w1 :=
    allNeighboursInterior_extendEdge g w b hwb hrest
  have hadj1 : g1.adj v1 w1 = true := by
    show (g.extendEdge w b).adj (ZXGraph.extendCast g w b v)
      (ZXGraph.extendCast g w b w) = true
    rw [ZXGraph.extendEdge_adj_cast, ite_eq_right (by
      rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact hvw h1
      · exact hvb h1)]
    exact hadj
  -- phases transport
  have heqv : g1.phase (interiorIndex g1 v1 hv1int) = g.phase (interiorIndex g v hv.1) :=
    extendEdge_phase_interiorIndex g w b v hv.1
  have heqw : g1.phase (interiorIndex g1 w1 hw1int) = g.phase (interiorIndex g w hw) :=
    extendEdge_phase_interiorIndex g w b w hw
  have hpv1 : g1.phase (interiorIndex g1 v1 hv1int) = 0 ∨
      g1.phase (interiorIndex g1 v1 hv1int) = Real.pi := by
    rw [heqv]
    rw [phaseAt, dite_eq_left hv.1] at hpv; exact hpv
  have hpw1 : g1.phase (interiorIndex g1 w1 hw1int) = 0 ∨
      g1.phase (interiorIndex g1 w1 hw1int) = Real.pi := by
    rw [heqw]
    rw [phaseAt, dite_eq_left hw] at hpw; exact hpw
  -- the measure
  have hmeas1 : connectedBelow g1 N ≤ connectedBelow g N :=
    connectedBelow_extendEdge_le g w b hwb N hN
  have hv1N : v1.val < N := by rw [hv1def, ZXGraph.extendCast_val]; exact hvN
  have hv1c : ∃ z, g1.adj v1 z = true := ⟨w1, hadj1⟩
  have hg1stab : IsStabilizer g1 := isStabilizer_extendEdge hg w b
  have hden1 : graphDenote g1 = graphDenote g := graphDenote_extendEdge g w b hwb
  -- pivot at `v1, w1`
  rcases hpv1 with hp1 | hp1 <;> rcases hpw1 with hp2 | hp2
  · exact ⟨g1.pivotLCgen v1 w1 false false,
      (hden1 ▸ pivotLCgen_preserves g1 v1 w1 hv1int hw1int false false hadj1
        (by simpa using hp1) (by simpa using hp2) hv1nb hw1nb),
      isStabilizer_pivotLCgen hg1stab v1 w1 false false,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 v1 w1 false false N hv1N hv1c) hmeas1⟩
  · exact ⟨g1.pivotLCgen v1 w1 false true,
      (hden1 ▸ pivotLCgen_preserves g1 v1 w1 hv1int hw1int false true hadj1
        (by simpa using hp1) (by simpa using hp2) hv1nb hw1nb),
      isStabilizer_pivotLCgen hg1stab v1 w1 false true,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 v1 w1 false true N hv1N hv1c) hmeas1⟩
  · exact ⟨g1.pivotLCgen v1 w1 true false,
      (hden1 ▸ pivotLCgen_preserves g1 v1 w1 hv1int hw1int true false hadj1
        (by simpa using hp1) (by simpa using hp2) hv1nb hw1nb),
      isStabilizer_pivotLCgen hg1stab v1 w1 true false,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 v1 w1 true false N hv1N hv1c) hmeas1⟩
  · exact ⟨g1.pivotLCgen v1 w1 true true,
      (hden1 ▸ pivotLCgen_preserves g1 v1 w1 hv1int hw1int true true hadj1
        (by simpa using hp1) (by simpa using hp2) hv1nb hw1nb),
      isStabilizer_pivotLCgen hg1stab v1 w1 true true,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 v1 w1 true true N hv1N hv1c) hmeas1⟩

/-! ## Insulating a vertex

A vertex may touch the boundary along several edges. Boundary vertices are
exactly the indices below `m + n`, whatever the graph, so the count of a
vertex's boundary neighbours is a `Finset ℕ` over a fixed range and is
comparable across subdivisions. Each subdivision at one of those edges drops the
count by one, so the induction is on that count. -/

/-- The number of boundary vertices adjacent to the vertex at index `a`. -/
def boundaryDegNat (g : ZXGraph m n) (a : ℕ) : ℕ :=
  ((Finset.range (m + n)).filter (fun c => g.adjNat a c = true)).card

lemma allNeighboursInterior_iff_boundaryDegNat {g : ZXGraph m n}
    {v : Fin g.totalVertices} :
    allNeighboursInterior g v ↔ boundaryDegNat g v.val = 0 := by
  rw [boundaryDegNat, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c hc
    rw [Finset.mem_range] at hc
    intro hadj
    have hclt : c < g.totalVertices := by
      rw [ZXGraph.totalVertices]; omega
    have : g.adj v ⟨c, hclt⟩ = true := by rw [← ZXGraph.adjNat_mk]; exact hadj
    have hint := h ⟨c, hclt⟩ this
    have hge : m + n ≤ c := hint
    omega
  · intro h z hz
    show m + n ≤ z.val
    by_contra hc
    have hzlt : z.val < m + n := by omega
    rw [← ZXGraph.adjNat_mk] at hz
    exact h (Finset.mem_range.mpr hzlt) hz

/-- Subdividing one boundary edge of a vertex drops its boundary degree by one:
    the edge is gone and the fresh neighbour is interior. -/
theorem boundaryDegNat_extendEdge (g : ZXGraph m n) (v b : Fin g.totalVertices)
    (hb : b.val < m + n) (hvb : g.adj v b = true) :
    boundaryDegNat (g.extendEdge v b) v.val + 1 = boundaryDegNat g v.val := by
  have hvbne : v.val ≠ b.val := by
    intro hh
    have hvb' : v = b := Fin.ext hh
    rw [hvb', g.adj_irrefl] at hvb
    exact Bool.noConfusion hvb
  have hvlt : v.val < (g.extendEdge v b).totalVertices := by
    have := v.isLt; rw [ZXGraph.extendEdge_totalVertices]; omega
  have hkey : (Finset.range (m + n)).filter
      (fun c => (g.extendEdge v b).adjNat v.val c = true)
      = ((Finset.range (m + n)).filter (fun c => g.adjNat v.val c = true)).erase b.val := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hc, hadj⟩
      have hclt : c < (g.extendEdge v b).totalVertices := by
        rw [ZXGraph.extendEdge_totalVertices]
        have hmn : m + n ≤ g.totalVertices := by rw [ZXGraph.totalVertices]; omega
        omega
      rw [extendEdge_adjNat g v b hvlt hclt, ZXGraph.extendAdjNat] at hadj
      have hvlt' := v.isLt
      have hmn : m + n ≤ g.totalVertices := by rw [ZXGraph.totalVertices]; omega
      have hblt' := b.isLt
      split_ifs at hadj with h1 h2
      · omega
      · exact ⟨fun hcb => h2 (Or.inl ⟨rfl, hcb⟩), hc, hadj⟩
    · rintro ⟨hcb, hc, hadj⟩
      refine ⟨hc, ?_⟩
      have hclt : c < (g.extendEdge v b).totalVertices := by
        rw [ZXGraph.extendEdge_totalVertices]
        have hmn : m + n ≤ g.totalVertices := by rw [ZXGraph.totalVertices]; omega
        omega
      rw [extendEdge_adjNat g v b hvlt hclt, ZXGraph.extendAdjNat]
      have hvlt' := v.isLt
      have hmn : m + n ≤ g.totalVertices := by rw [ZXGraph.totalVertices]; omega
      rw [ite_eq_right (by omega), ite_eq_right (by
        rintro (⟨_, h2⟩ | ⟨_, h2⟩)
        · exact hcb h2
        · exact hvbne h2)]
      exact hadj
  have hmem : b.val ∈ (Finset.range (m + n)).filter (fun c => g.adjNat v.val c = true) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hb, by rw [ZXGraph.adjNat_mk]; exact hvb⟩
  rw [boundaryDegNat, boundaryDegNat, hkey, Finset.card_erase_of_mem hmem]
  have := Finset.card_pos.mpr ⟨b.val, hmem⟩
  omega


/-- Subdividing an edge with a boundary endpoint leaves the adjacency of two
    interior vertices alone. -/
lemma extendEdge_adjNat_of_interior (g : ZXGraph m n) (x y : Fin g.totalVertices)
    (hy : y.val < m + n) {c d : ℕ} (hc : m + n ≤ c) (hd : m + n ≤ d)
    (hcl : c < g.totalVertices) (hdl : d < g.totalVertices) :
    (g.extendEdge x y).adjNat c d = g.adjNat c d := by
  have hcl' : c < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  have hdl' : d < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  rw [extendEdge_adjNat g x y hcl' hdl', ZXGraph.extendAdjNat]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The natural-index form of `allNeighboursInterior_extendEdge_cast`. -/
lemma allNeighboursInterior_extendEdge_nat (g : ZXGraph m n)
    (x y : Fin g.totalVertices) {c : ℕ} (hc : c < g.totalVertices)
    (hc' : c < (g.extendEdge x y).totalVertices)
    (h : allNeighboursInterior g ⟨c, hc⟩) :
    allNeighboursInterior (g.extendEdge x y) ⟨c, hc'⟩ :=
  allNeighboursInterior_extendEdge_cast g x y ⟨c, hc⟩ h

/-- Subdivision leaves the phase of every old vertex alone. -/
lemma phaseAt_extendEdge_nat (g : ZXGraph m n) (x y : Fin g.totalVertices)
    {c : ℕ} (hc : c < g.totalVertices)
    (hc' : c < (g.extendEdge x y).totalVertices) :
    phaseAt (g.extendEdge x y) ⟨c, hc'⟩ = phaseAt g ⟨c, hc⟩ := by
  by_cases hi : (g.extendEdge x y).isInterior ⟨c, hc'⟩
  · have hi2 : g.isInterior ⟨c, hc⟩ := hi
    rw [phaseAt, dite_eq_left hi, phaseAt, dite_eq_left hi2]
    exact extendEdge_phase_interiorIndex g x y ⟨c, hc⟩ hi2
  · have hi2 : ¬ g.isInterior ⟨c, hc⟩ := hi
    rw [phaseAt, dite_eq_right hi, phaseAt, dite_eq_right hi2]


/-- Subdividing an edge keeps every vertex that an edge touched touched: the two
    endpoints trade the subdivided edge for one to a fresh vertex, and no other
    vertex loses an edge. -/
lemma connNat_extendEdge_of (g : ZXGraph m n) (x y : Fin g.totalVertices)
    {c : ℕ} (hc : c < g.totalVertices)
    (h : connNat g c) : connNat (g.extendEdge x y) c := by
  obtain ⟨e, he, hce⟩ := h
  rw [Finset.mem_range] at he
  have hclt : c < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  have helt : e < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  have hTlt : g.totalVertices < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  have hT1lt : g.totalVertices + 1 < (g.extendEdge x y).totalVertices := by
    rw [ZXGraph.extendEdge_totalVertices]; omega
  by_cases hcx : c = x.val
  · -- `x` trades the edge to `y` for one to the first fresh vertex
    refine ⟨g.totalVertices, Finset.mem_range.mpr hTlt, ?_⟩
    rw [extendEdge_adjNat g x y hclt hTlt, ZXGraph.extendAdjNat]
    rw [ite_eq_left (by omega)]
  · by_cases hcy : c = y.val
    · refine ⟨g.totalVertices + 1, Finset.mem_range.mpr hT1lt, ?_⟩
      rw [extendEdge_adjNat g x y hclt hT1lt, ZXGraph.extendAdjNat]
      rw [ite_eq_left (by omega)]
    · refine ⟨e, Finset.mem_range.mpr helt, ?_⟩
      rw [extendEdge_adjNat g x y hclt helt, ZXGraph.extendAdjNat]
      have hvx := x.isLt
      have hvy := y.isLt
      rw [ite_eq_right (by omega), ite_eq_right (by
        rintro (⟨h1, _⟩ | ⟨_, h1⟩)
        · exact hcx h1
        · exact hcy h1)]
      exact hce
/-- **Insulating a vertex.** Subdividing its boundary edges one at a time makes
    every neighbour of a vertex interior. The denotation is untouched, the
    fragment is kept, the bounded count does not rise, every other vertex that
    had all neighbours interior still does, and adjacency between two interior
    vertices is unchanged; the induction is on the vertex's boundary degree,
    which each subdivision drops by one. -/
theorem exists_insulated (g : ZXGraph m n) (hg : IsStabilizer g) (a : ℕ)
    (ha : a < g.totalVertices) (N : ℕ) (hN : N ≤ g.totalVertices) :
    ∃ (g' : ZXGraph m n) (ha' : a < g'.totalVertices),
      graphDenote g' = graphDenote g ∧ IsStabilizer g' ∧
      g.totalVertices ≤ g'.totalVertices ∧
      connectedBelow g' N ≤ connectedBelow g N ∧
      allNeighboursInterior g' ⟨a, ha'⟩ ∧
      (∀ (c : ℕ) (hc : c < g.totalVertices) (hc' : c < g'.totalVertices),
        allNeighboursInterior g ⟨c, hc⟩ → allNeighboursInterior g' ⟨c, hc'⟩) ∧
      (∀ c d : ℕ, m + n ≤ c → m + n ≤ d → c < g.totalVertices →
        d < g.totalVertices →
        g'.adjNat c d = g.adjNat c d) ∧
      (∀ (c : ℕ) (hc : c < g.totalVertices) (hc' : c < g'.totalVertices),
        phaseAt g' ⟨c, hc'⟩ = phaseAt g ⟨c, hc⟩) ∧
      (∀ c : ℕ, c < g.totalVertices → connNat g c → connNat g' c) ∧
      (IsPhaseNormal g → IsPhaseNormal g') := by
  suffices hloop : ∀ d : ℕ, ∀ g0 : ZXGraph m n, IsStabilizer g0 →
      ∀ ha0 : a < g0.totalVertices, N ≤ g0.totalVertices →
      boundaryDegNat g0 a = d →
      ∃ (g' : ZXGraph m n) (ha' : a < g'.totalVertices),
        graphDenote g' = graphDenote g0 ∧ IsStabilizer g' ∧
        g0.totalVertices ≤ g'.totalVertices ∧
        connectedBelow g' N ≤ connectedBelow g0 N ∧
        allNeighboursInterior g' ⟨a, ha'⟩ ∧
        (∀ (c : ℕ) (hc : c < g0.totalVertices) (hc' : c < g'.totalVertices),
          allNeighboursInterior g0 ⟨c, hc⟩ → allNeighboursInterior g' ⟨c, hc'⟩) ∧
        (∀ c e : ℕ, m + n ≤ c → m + n ≤ e → c < g0.totalVertices →
          e < g0.totalVertices →
          g'.adjNat c e = g0.adjNat c e) ∧
        (∀ (c : ℕ) (hc : c < g0.totalVertices) (hc' : c < g'.totalVertices),
          phaseAt g' ⟨c, hc'⟩ = phaseAt g0 ⟨c, hc⟩) ∧
        (∀ c : ℕ, c < g0.totalVertices → connNat g0 c → connNat g' c) ∧
        (IsPhaseNormal g0 → IsPhaseNormal g') by
    exact hloop (boundaryDegNat g a) g hg ha hN rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g0 hg0 ha0 hN0 hd
    by_cases h0 : boundaryDegNat g0 a = 0
    · exact ⟨g0, ha0, rfl, hg0, le_rfl, le_rfl,
        allNeighboursInterior_iff_boundaryDegNat.mpr h0,
        fun _ _ _ h => h, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ h => h,
        fun h => h⟩
    · have hne : ((Finset.range (m + n)).filter
          (fun c => g0.adjNat a c = true)).Nonempty := by
        rw [← Finset.card_pos]
        rw [boundaryDegNat] at h0
        omega
      obtain ⟨b, hb⟩ := hne
      rw [Finset.mem_filter, Finset.mem_range] at hb
      have hmn : m + n ≤ g0.totalVertices := by rw [ZXGraph.totalVertices]; omega
      have hblt : b < g0.totalVertices := by omega
      have hadj : g0.adj ⟨a, ha0⟩ ⟨b, hblt⟩ = true := by
        rw [← ZXGraph.adjNat_mk]; exact hb.2
      set g1 := g0.extendEdge ⟨a, ha0⟩ ⟨b, hblt⟩ with hg1def
      have hdeg : boundaryDegNat g1 a + 1 = boundaryDegNat g0 a :=
        boundaryDegNat_extendEdge g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hb.1 hadj
      have ha1 : a < g1.totalVertices := by
        rw [hg1def, ZXGraph.extendEdge_totalVertices]; omega
      have htot1 : g0.totalVertices ≤ g1.totalVertices := by
        rw [hg1def, ZXGraph.extendEdge_totalVertices]; omega
      have hden1 : graphDenote g1 = graphDenote g0 :=
        graphDenote_extendEdge g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hadj
      have hstab1 : IsStabilizer g1 := isStabilizer_extendEdge hg0 _ _
      have hmeas1 : connectedBelow g1 N ≤ connectedBelow g0 N :=
        connectedBelow_extendEdge_le g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hadj N hN0
      obtain ⟨g2, ha2, hden2, hstab2, htot2, hmeas2, hnb2, hpres2, hadjp2, hph2, hcon2,
        hnorm2⟩ :=
        ih (boundaryDegNat g1 a) (by omega) g1 hstab1 ha1 (le_trans hN0 htot1) rfl
      refine ⟨g2, ha2, hden2.trans hden1, hstab2, le_trans htot1 htot2,
        le_trans hmeas2 hmeas1, hnb2, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc hc' hnbc
        exact hpres2 c (by omega) hc'
          (allNeighboursInterior_extendEdge_nat g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hc
            (lt_of_lt_of_le hc htot1) hnbc)
      · intro c e hci hei hcl hel
        rw [hadjp2 c e hci hei (by omega) (by omega)]
        exact extendEdge_adjNat_of_interior g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hb.1 hci hei hcl hel
      · intro c hc hc'
        exact (hph2 c (lt_of_lt_of_le hc htot1) hc').trans
          (phaseAt_extendEdge_nat g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hc (lt_of_lt_of_le hc htot1))
      · intro c hc hcon
        exact hcon2 c (lt_of_lt_of_le hc htot1)
          (connNat_extendEdge_of g0 ⟨a, ha0⟩ ⟨b, hblt⟩ hc hcon)
      · exact fun hnorm => hnorm2 (isPhaseNormal_extendEdge hnorm _ _)

/-- **The third elimination, without a restriction on the neighbour.** An
    interior Pauli spider adjacent to any interior Pauli vertex can be
    eliminated: insulate the neighbour from the boundary, which costs no scalar
    and does not raise the bounded count, and then pivot. -/
theorem exists_step_of_boundaryAdjacent (g : ZXGraph m n) (hg : IsStabilizer g)
    (v w : Fin g.totalVertices) (N : ℕ) (hvN : v.val < N) (hN : N ≤ g.totalVertices)
    (hv : IsInteriorSpider g v) (hw : g.isInterior w) (hadj : g.adj v w = true)
    (hpv : phaseAt g v = 0 ∨ phaseAt g v = Real.pi)
    (hpw : phaseAt g w = 0 ∨ phaseAt g w = Real.pi) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedBelow g' N < connectedBelow g N ∧
      N ≤ g'.totalVertices := by
  obtain ⟨g1, hw1, hden1, hstab1, htot1, hmeas1, hnbw1, hpres1, hadjp1, hph1, hcon1, _⟩ :=
    exists_insulated g hg w.val w.isLt N hN
  have hv1 : v.val < g1.totalVertices := lt_of_lt_of_le v.isLt htot1
  set V : Fin g1.totalVertices := ⟨v.val, hv1⟩ with hVdef
  set W : Fin g1.totalVertices := ⟨w.val, hw1⟩ with hWdef
  have hVint : g1.isInterior V := hv.1
  have hWint : g1.isInterior W := hw
  have hVnb : allNeighboursInterior g1 V := hpres1 v.val v.isLt hv1 hv.2
  have hadj1 : g1.adj V W = true := by
    rw [← ZXGraph.adjNat_mk]
    show g1.adjNat v.val w.val = true
    rw [hadjp1 v.val w.val hv.1 hw v.isLt w.isLt, ZXGraph.adjNat_mk]
    exact hadj
  have hpV : phaseAt g1 V = 0 ∨ phaseAt g1 V = Real.pi := by
    rw [hVdef, hph1 v.val v.isLt hv1]; exact hpv
  have hpW : phaseAt g1 W = 0 ∨ phaseAt g1 W = Real.pi := by
    rw [hWdef, hph1 w.val w.isLt hw1]; exact hpw
  have hpV' : g1.phase (interiorIndex g1 V hVint) = 0 ∨
      g1.phase (interiorIndex g1 V hVint) = Real.pi := by
    rw [phaseAt, dite_eq_left hVint] at hpV; exact hpV
  have hpW' : g1.phase (interiorIndex g1 W hWint) = 0 ∨
      g1.phase (interiorIndex g1 W hWint) = Real.pi := by
    rw [phaseAt, dite_eq_left hWint] at hpW; exact hpW
  have hVN : V.val < N := hvN
  have hVc : ∃ z, g1.adj V z = true := ⟨W, hadj1⟩
  rcases hpV' with hp1 | hp1 <;> rcases hpW' with hp2 | hp2
  · exact ⟨g1.pivotLCgen V W false false,
      hden1 ▸ pivotLCgen_preserves g1 V W hVint hWint false false hadj1
        (by simpa using hp1) (by simpa using hp2) hVnb hnbw1,
      isStabilizer_pivotLCgen hstab1 V W false false,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 V W false false N hVN hVc) hmeas1,
      le_trans hN htot1⟩
  · exact ⟨g1.pivotLCgen V W false true,
      hden1 ▸ pivotLCgen_preserves g1 V W hVint hWint false true hadj1
        (by simpa using hp1) (by simpa using hp2) hVnb hnbw1,
      isStabilizer_pivotLCgen hstab1 V W false true,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 V W false true N hVN hVc) hmeas1,
      le_trans hN htot1⟩
  · exact ⟨g1.pivotLCgen V W true false,
      hden1 ▸ pivotLCgen_preserves g1 V W hVint hWint true false hadj1
        (by simpa using hp1) (by simpa using hp2) hVnb hnbw1,
      isStabilizer_pivotLCgen hstab1 V W true false,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 V W true false N hVN hVc) hmeas1,
      le_trans hN htot1⟩
  · exact ⟨g1.pivotLCgen V W true true,
      hden1 ▸ pivotLCgen_preserves g1 V W hVint hWint true true hadj1
        (by simpa using hp1) (by simpa using hp2) hVnb hnbw1,
      isStabilizer_pivotLCgen hstab1 V W true true,
      lt_of_lt_of_le (connectedBelow_pivotLCgen_lt g1 V W true true N hVN hVc) hmeas1,
      le_trans hN htot1⟩

/-- **Local complementation at any connected interior proper Clifford vertex.**
    Insulate it from the boundary — no scalar, no rise in the bounded count —
    and the rule applies. -/
theorem exists_step_of_properClifford (g : ZXGraph m n) (hg : IsStabilizer g)
    (v : Fin g.totalVertices) (N : ℕ) (hvN : v.val < N) (hN : N ≤ g.totalVertices)
    (hvi : g.isInterior v) (hconn : connNat g v.val)
    (hp : phaseAt g v = Real.pi / 2 ∨ phaseAt g v = -(Real.pi / 2)) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedBelow g' N < connectedBelow g N ∧
      N ≤ g'.totalVertices := by
  obtain ⟨g1, hv1, hden1, hstab1, htot1, hmeas1, hnbv1, _, _, hph1, hcon1, _⟩ :=
    exists_insulated g hg v.val v.isLt N hN
  set V : Fin g1.totalVertices := ⟨v.val, hv1⟩ with hVdef
  have hVint : g1.isInterior V := hvi
  have hVc : ∃ z, g1.adj V z = true :=
    (connNat_iff hv1).mp (hcon1 v.val v.isLt hconn)
  have hpV : phaseAt g1 V = Real.pi / 2 ∨ phaseAt g1 V = -(Real.pi / 2) := by
    rw [hVdef, hph1 v.val v.isLt hv1]; exact hp
  have hpV' : g1.phase (interiorIndex g1 V hVint) = Real.pi / 2 ∨
      g1.phase (interiorIndex g1 V hVint) = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hVint] at hpV; exact hpV
  have hVN : V.val < N := hvN
  rcases hpV' with hp1 | hp1
  · exact ⟨g1.localComplementLC V,
      hden1 ▸ localComplementLC_preserves_clifford g1 V hVint hp1 hnbv1,
      isStabilizer_localComplementLC hstab1 V,
      lt_of_lt_of_le
        (connectedBelow_localComplementShift_lt g1 V (-(Real.pi / 2)) N hVN hVc) hmeas1,
      le_trans hN htot1⟩
  · exact ⟨g1.localComplementLCneg V,
      hden1 ▸ localComplementLCneg_preserves_clifford g1 V hVint hp1 hnbv1,
      isStabilizer_localComplementLCneg hstab1 V,
      lt_of_lt_of_le
        (connectedBelow_localComplementShift_lt g1 V (Real.pi / 2) N hVN hVc) hmeas1,
      le_trans hN htot1⟩

/-! ## The reduction, run to exhaustion

A step is available at a marked vertex — one below the index bound, interior, and
touched by an edge — when either its phase is proper Clifford, or it is an
interior spider with a Pauli phase and an interior Pauli neighbour. The first
case is local complementation after insulation, the second the pivot after
insulating the neighbour. Each lowers the bounded count, so the reduction
terminates at a graph with no such vertex. -/

/-- A marked vertex at which one of the two steps applies. -/
def HasStep (g : ZXGraph m n) (N : ℕ) : Prop :=
  ∃ v : Fin g.totalVertices, v.val < N ∧ g.isInterior v ∧ connNat g v.val ∧
    ((phaseAt g v = Real.pi / 2 ∨ phaseAt g v = -(Real.pi / 2)) ∨
      (IsInteriorSpider g v ∧ (phaseAt g v = 0 ∨ phaseAt g v = Real.pi) ∧
        ∃ w : Fin g.totalVertices, g.adj v w = true ∧ g.isInterior w ∧
          (phaseAt g w = 0 ∨ phaseAt g w = Real.pi)))

@[simp] lemma connectedBelow_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g)
    (N : ℕ) : connectedBelow (normalisePhases g hg) N = connectedBelow g N := rfl

theorem exists_step_of_hasStep (g : ZXGraph m n) (hg : IsStabilizer g) (N : ℕ)
    (hN : N ≤ g.totalVertices) (h : HasStep g N) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      connectedBelow g' N < connectedBelow g N ∧ N ≤ g'.totalVertices := by
  have hstep : ∃ g1 : ZXGraph m n,
      ZXGraph.GraphEquiv (graphDenote g1) (graphDenote g) ∧ IsStabilizer g1 ∧
      connectedBelow g1 N < connectedBelow g N ∧ N ≤ g1.totalVertices := by
    obtain ⟨v, hvN, hvi, hconn, hcase⟩ := h
    rcases hcase with hp | ⟨hspider, hpauli, w, hadj, hwi, hpw⟩
    · exact exists_step_of_properClifford g hg v N hvN hN hvi hconn hp
    · exact exists_step_of_boundaryAdjacent g hg v w N hvN hN hspider hwi hadj hpauli hpw
  obtain ⟨g1, heq1, hg1, hlt1, hN1⟩ := hstep
  exact ⟨normalisePhases g1 hg1, isStabilizer_normalisePhases g1 hg1,
    isPhaseNormal_normalisePhases g1 hg1,
    (graphDenote_normalisePhases g1 hg1) ▸ heq1,
    (connectedBelow_normalisePhases g1 hg1 N) ▸ hlt1, hN1⟩

/-- **The reduction runs to exhaustion.** Every graph in the stabilizer fragment
    denotes, up to a nonzero scalar, a graph in the fragment at which no step
    applies below the original vertex count. Termination is the bounded count:
    subdivision never raises it and each rewrite lowers it. -/
theorem exists_no_step (g : ZXGraph m n) (hg : IsStabilizer g) (N : ℕ)
    (hN : N ≤ g.totalVertices) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      N ≤ g'.totalVertices ∧ ¬ HasStep g' N := by
  suffices hloop : ∀ k : ℕ, ∀ g0 : ZXGraph m n, IsStabilizer g0 → IsPhaseNormal g0 →
      N ≤ g0.totalVertices → connectedBelow g0 N = k →
      ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
        ZXGraph.GraphEquiv (graphDenote g') (graphDenote g0) ∧
        N ≤ g'.totalVertices ∧ ¬ HasStep g' N by
    obtain ⟨g1, hg1, hn1, heq1, hN1, hno⟩ :=
      hloop (connectedBelow (normalisePhases g hg) N) (normalisePhases g hg)
        (isStabilizer_normalisePhases g hg) (isPhaseNormal_normalisePhases g hg) hN rfl
    exact ⟨g1, hg1, hn1, (graphDenote_normalisePhases g hg) ▸ heq1, hN1, hno⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g0 hg0 hn0 hN0 hk
    by_cases h : HasStep g0 N
    · obtain ⟨g1, hg1, hn1, heq1, hlt1, hN1⟩ := exists_step_of_hasStep g0 hg0 N hN0 h
      obtain ⟨g2, hg2, hn2, heq2, hN2, hno⟩ :=
        ih (connectedBelow g1 N) (hk ▸ hlt1) g1 hg1 hn1 hN1 rfl
      exact ⟨g2, hg2, hn2, heq2.trans heq1, hN2, hno⟩
    · exact ⟨g0, hg0, hn0, ZXGraph.GraphEquiv.refl _, hN0, h⟩


/-- **The residual form, positively.** At a graph where no step applies, every
    marked vertex that an edge still touches carries a Pauli phase, and if it is
    an interior spider then every interior vertex adjacent to it carries a proper
    Clifford phase. -/
theorem residual_of_not_hasStep (g : ZXGraph m n) (hn : IsPhaseNormal g) (N : ℕ)
    (h : ¬ HasStep g N) (v : Fin g.totalVertices) (hvN : v.val < N)
    (hvi : g.isInterior v) (hconn : connNat g v.val) :
    (phaseAt g v = 0 ∨ phaseAt g v = Real.pi) ∧
      (IsInteriorSpider g v → ∀ w : Fin g.totalVertices, g.adj v w = true →
        g.isInterior w →
        phaseAt g w = Real.pi / 2 ∨ phaseAt g w = -(Real.pi / 2)) := by
  have hph : phaseAt g v = 0 ∨ phaseAt g v = Real.pi / 2 ∨ phaseAt g v = Real.pi
      ∨ phaseAt g v = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hvi]; exact hn _
  have hpauli : phaseAt g v = 0 ∨ phaseAt g v = Real.pi := by
    rcases hph with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd ⟨v, hvN, hvi, hconn, Or.inl (Or.inl h1)⟩ h
    · exact Or.inr h1
    · exact absurd ⟨v, hvN, hvi, hconn, Or.inl (Or.inr h1)⟩ h
  refine ⟨hpauli, fun hspider w hadj hwi => ?_⟩
  have hphw : phaseAt g w = 0 ∨ phaseAt g w = Real.pi / 2 ∨ phaseAt g w = Real.pi
      ∨ phaseAt g w = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hwi]; exact hn _
  rcases hphw with h1 | h1 | h1 | h1
  · exact absurd ⟨v, hvN, hvi, hconn,
      Or.inr ⟨hspider, hpauli, w, hadj, hwi, Or.inl h1⟩⟩ h
  · exact Or.inl h1
  · exact absurd ⟨v, hvN, hvi, hconn,
      Or.inr ⟨hspider, hpauli, w, hadj, hwi, Or.inr h1⟩⟩ h
  · exact Or.inr h1

/-- **The stabilizer normal form.** Every graph in the stabilizer fragment
    denotes, up to a nonzero scalar, a phase-normal graph in the fragment in
    which every marked vertex an edge still touches is Pauli, and every interior
    neighbour of such a vertex that is an interior spider is proper Clifford. -/
theorem exists_normalForm (g : ZXGraph m n) (hg : IsStabilizer g) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      g.totalVertices ≤ g'.totalVertices ∧
      ∀ v : Fin g'.totalVertices, v.val < g.totalVertices → g'.isInterior v →
        connNat g' v.val →
        (phaseAt g' v = 0 ∨ phaseAt g' v = Real.pi) ∧
          (IsInteriorSpider g' v → ∀ w : Fin g'.totalVertices, g'.adj v w = true →
            g'.isInterior w →
            phaseAt g' w = Real.pi / 2 ∨ phaseAt g' w = -(Real.pi / 2)) := by
  obtain ⟨g', hg', hn', heq', hN', hno⟩ := exists_no_step g hg g.totalVertices le_rfl
  exact ⟨g', hg', hn', heq', hN',
    fun v hvN hvi hconn => residual_of_not_hasStep g' hn' g.totalVertices hno v hvN hvi hconn⟩

/-! ## Unblocking a marked Pauli vertex

The residual class is a marked Pauli interior spider whose interior neighbours
all carry proper Clifford phases. Local complementation at such a neighbour is
sound, does not raise the bounded count, and shifts the marked vertex's phase by
`∓π/2` — so the marked vertex becomes proper Clifford, where a step does lower
the count. If the marked vertex loses its last edge in the process, the count
drops there and then. -/

/-- Local complementation never raises the bounded count. -/
theorem connectedBelow_localComplementShift_le (g : ZXGraph m n)
    (v : Fin g.totalVertices) (δ : ℝ) (N : ℕ) :
    connectedBelow (g.localComplementShift v δ) N ≤ connectedBelow g N := by
  refine Finset.card_le_card ?_
  intro a ha
  rw [Finset.mem_filter, Finset.mem_range] at ha ⊢
  obtain ⟨haN, hconn⟩ := ha
  have halt : a < g.totalVertices := by
    by_contra hc
    exact not_connNat_of_not_lt (show ¬ a < (g.localComplementShift v δ).totalVertices
      from hc) hconn
  have hmemc := (connNat_iff_mem_connected (show a < (g.localComplementShift v δ).totalVertices
    from halt)).mp hconn
  have hsub := connected_localComplementShift_subset g v δ hmemc
  exact ⟨haN, (connNat_iff_mem_connected halt).mpr (Finset.mem_erase.mp hsub).2⟩

/-- A vertex whose neighbours are all interior keeps that property under local
    complementation at another such vertex: the edges local complementation adds
    land inside the complemented vertex's neighbourhood, which is interior. -/
theorem allNeighboursInterior_localComplementShift (g : ZXGraph m n)
    (u v : Fin g.totalVertices) (δ : ℝ) (hu : allNeighboursInterior g u)
    (hv : allNeighboursInterior g v) :
    allNeighboursInterior (g.localComplementShift v δ) u := by
  intro z hz
  rw [ZXGraph.localComplementShift_adj] at hz
  split_ifs at hz with h1 h2
  · exact hv z ((mem_neighbours g v z).mp h2.2.1)
  · exact hu z hz


/-- A phase in normal form whose exponential is `±I` is `±π/2`. -/
lemma phaseNormal_properClifford {β : ℝ}
    (hβ : β = 0 ∨ β = Real.pi / 2 ∨ β = Real.pi ∨ β = -(Real.pi / 2))
    (hexp : Complex.exp (Complex.I * β) = Complex.I ∨
      Complex.exp (Complex.I * β) = -Complex.I) :
    β = Real.pi / 2 ∨ β = -(Real.pi / 2) := by
  have e0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have e2 : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show (Complex.I * ((Real.pi : ℝ) : ℂ)) = ((Real.pi : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    simp
  rcases hβ with h | h | h | h
  · subst h
    rw [e0] at hexp
    rcases hexp with h' | h' <;> exact absurd h' (by simp [Complex.ext_iff])
  · exact Or.inl h
  · subst h
    rw [e2] at hexp
    rcases hexp with h' | h' <;> exact absurd h' (by simp [Complex.ext_iff])
  · exact Or.inr h

/-- Phase normal form of `localComplementShift`: a neighbour of the complemented
    vertex is shifted by `δ`, everything else is unchanged. -/
lemma localComplementShift_phase (g : ZXGraph m n) (v : Fin g.totalVertices)
    (δ : ℝ) (i : Fin g.numInterior) :
    (g.localComplementShift v δ).phase i =
      (if g.adj v ⟨m + n + i.val, by have := i.isLt; omega⟩
        then g.phase i + δ else g.phase i) := by
  simp only [ZXGraph.localComplementShift, ZXGraph.isolateVertex,
    ZXGraph.shiftNeighbourPhases]
  rw [complementEdgesIn_adj_v]
  rfl

/-- The phase local complementation puts on a neighbour of the complemented
    vertex. -/
lemma phaseAt_localComplementShift_adj (g : ZXGraph m n)
    (v u : Fin g.totalVertices) (δ : ℝ) (hu : g.isInterior u)
    (hadj : g.adj v u = true) :
    phaseAt (g.localComplementShift v δ) u = phaseAt g u + δ := by
  have hu' : (g.localComplementShift v δ).isInterior u := hu
  rw [phaseAt, dite_eq_left hu', phaseAt, dite_eq_left hu, localComplementShift_phase]
  have hmn : m + n ≤ u.val := hu
  split_ifs with hc
  · rfl
  · exfalso
    refine hc ?_
    convert hadj using 2
    exact Fin.ext (by
      show m + n + (u.val - (m + n)) = u.val
      omega)


/-- Local complementation only ever disconnects. -/
lemma connNat_localComplementShift {g : ZXGraph m n} {v : Fin g.totalVertices}
    {δ : ℝ} {a : ℕ} (h : connNat (g.localComplementShift v δ) a) : connNat g a := by
  have halt : a < g.totalVertices := by
    by_contra hc
    exact not_connNat_of_not_lt
      (show ¬ a < (g.localComplementShift v δ).totalVertices from hc) h
  have hmemc := (connNat_iff_mem_connected
    (show a < (g.localComplementShift v δ).totalVertices from halt)).mp h
  exact (connNat_iff_mem_connected halt).mpr
    (Finset.mem_erase.mp (connected_localComplementShift_subset g v δ hmemc)).2

/-- A vertex below the bound that an edge touches in one graph and not in the
    other lowers the count. -/
lemma connectedBelow_lt_of_disconnected (g g' : ZXGraph m n) (N : ℕ)
    (hsub : ∀ a : ℕ, connNat g' a → connNat g a)
    (a : ℕ) (haN : a < N) (ha : connNat g a) (ha' : ¬ connNat g' a) :
    connectedBelow g' N < connectedBelow g N := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro c hc
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hsub c hc.2⟩
  · intro hcon
    exact ha' (Finset.mem_filter.mp
      (hcon (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haN, ha⟩))).2

/-- A Pauli phase shifted by `±π/2` has exponential `±I`. -/
lemma expPhase_pauli_add_half {α δ : ℝ} (hα : α = 0 ∨ α = Real.pi)
    (hδ : δ = -(Real.pi / 2) ∨ δ = Real.pi / 2) :
    Complex.exp (Complex.I * ((α + δ : ℝ) : ℂ)) = Complex.I ∨
      Complex.exp (Complex.I * ((α + δ : ℝ) : ℂ)) = -Complex.I := by
  have e1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I :=
    exp_pi_div_two_eq_I
  have e2 : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
    rw [show (Complex.I * ((Real.pi : ℝ) : ℂ)) = ((Real.pi : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi, Real.sin_pi]
    simp
  have e3 : Complex.exp (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) = -Complex.I := by
    rw [show (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ))
        = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rcases hα with h1 | h1 <;> rcases hδ with h2 | h2 <;> subst h1 <;> subst h2
  · right; rw [show ((0 + -(Real.pi / 2) : ℝ)) = (-(Real.pi / 2) : ℝ) by ring]; exact e3
  · left; rw [show ((0 + Real.pi / 2 : ℝ)) = (Real.pi / 2 : ℝ) by ring]; exact e1
  · left; rw [show ((Real.pi + -(Real.pi / 2) : ℝ)) = (Real.pi / 2 : ℝ) by ring]; exact e1
  · right
    rw [show (Complex.I * ((Real.pi + Real.pi / 2 : ℝ) : ℂ))
        = Complex.I * ((Real.pi : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_add, e1, e2]
    ring

@[simp] lemma connNat_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g)
    (a : ℕ) : connNat (normalisePhases g hg) a ↔ connNat g a := Iff.rfl

/-- Normalising a phase does not change its exponential, so it does not change
    the denotation — nor, vertex by vertex, what the rewrites can read. -/
lemma expPhaseAt_normalisePhases (g : ZXGraph m n) (hg : IsStabilizer g)
    (u : Fin g.totalVertices) :
    Complex.exp (Complex.I * ((phaseAt (normalisePhases g hg) u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((phaseAt g u : ℝ) : ℂ)) := by
  by_cases hi : g.isInterior u
  · have hi' : (normalisePhases g hg).isInterior u := hi
    rw [phaseAt, dite_eq_left hi', phaseAt, dite_eq_left hi]
    exact (Classical.choose_spec (exists_cliffordRep (hg _))).2.symm
  · have hi' : ¬ (normalisePhases g hg).isInterior u := hi
    rw [phaseAt, dite_eq_right hi', phaseAt, dite_eq_right hi]

/-- **A step at any marked interior spider an edge touches.** Its phase is proper
    Clifford, and local complementation applies after insulation; or it is Pauli
    and a neighbour is Pauli, and the pivot applies; or it is Pauli and a
    neighbour is proper Clifford, and complementing at the neighbour either takes
    the last edge off the marked vertex or shifts its phase to proper Clifford,
    where the first case applies. -/
theorem exists_step_of_markedSpider (g : ZXGraph m n) (hg : IsStabilizer g)
    (hn : IsPhaseNormal g) (v : Fin g.totalVertices) (N : ℕ) (hvN : v.val < N)
    (hN : N ≤ g.totalVertices) (hspider : IsInteriorSpider g v)
    (hconn : connNat g v.val) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedBelow g' N < connectedBelow g N ∧
      N ≤ g'.totalVertices := by
  have hvi : g.isInterior v := hspider.1
  have hphv : phaseAt g v = 0 ∨ phaseAt g v = Real.pi / 2 ∨ phaseAt g v = Real.pi
      ∨ phaseAt g v = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hvi]; exact hn _
  -- the proper Clifford case is immediate
  by_cases hpc : phaseAt g v = Real.pi / 2 ∨ phaseAt g v = -(Real.pi / 2)
  · exact exists_step_of_properClifford g hg v N hvN hN hvi hconn hpc
  push Not at hpc
  have hpauli : phaseAt g v = 0 ∨ phaseAt g v = Real.pi := by
    rcases hphv with h | h | h | h
    · exact Or.inl h
    · exact absurd h hpc.1
    · exact Or.inr h
    · exact absurd h hpc.2
  obtain ⟨w, hadj⟩ := (connNat_iff v.isLt).mp hconn
  have hwi : g.isInterior w := hspider.2 w hadj
  have hphw : phaseAt g w = 0 ∨ phaseAt g w = Real.pi / 2 ∨ phaseAt g w = Real.pi
      ∨ phaseAt g w = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hwi]; exact hn _
  by_cases hpw : phaseAt g w = 0 ∨ phaseAt g w = Real.pi
  · exact exists_step_of_boundaryAdjacent g hg v w N hvN hN hspider hwi hadj hpauli hpw
  -- the neighbour is proper Clifford: complement at it
  have hpwc : phaseAt g w = Real.pi / 2 ∨ phaseAt g w = -(Real.pi / 2) := by
    push Not at hpw
    rcases hphw with h | h | h | h
    · exact absurd h hpw.1
    · exact Or.inl h
    · exact absurd h hpw.2
    · exact Or.inr h
  obtain ⟨g1, hw1, hden1, hstab1, htot1, hmeas1, hnbw1, hpres1, hadjp1, hph1, hcon1, _⟩ :=
    exists_insulated g hg w.val w.isLt N hN
  have hv1 : v.val < g1.totalVertices := lt_of_lt_of_le v.isLt htot1
  set V : Fin g1.totalVertices := ⟨v.val, hv1⟩ with hVdef
  set W : Fin g1.totalVertices := ⟨w.val, hw1⟩ with hWdef
  have hVi : g1.isInterior V := hvi
  have hWi : g1.isInterior W := hwi
  have hVnb : allNeighboursInterior g1 V := hpres1 v.val v.isLt hv1 hspider.2
  have hadj1 : g1.adj W V = true := by
    rw [← ZXGraph.adjNat_mk]
    show g1.adjNat w.val v.val = true
    rw [hadjp1 w.val v.val hwi hvi w.isLt v.isLt, ZXGraph.adjNat_mk, g.adj_symm]
    exact hadj
  have hpW : phaseAt g1 W = Real.pi / 2 ∨ phaseAt g1 W = -(Real.pi / 2) := by
    rw [hWdef, hph1 w.val w.isLt hw1]; exact hpwc
  have hpV : phaseAt g1 V = 0 ∨ phaseAt g1 V = Real.pi := by
    rw [hVdef, hph1 v.val v.isLt hv1]; exact hpauli
  have hconV : connNat g1 v.val := hcon1 v.val v.isLt hconn
  have hpW' : g1.phase (interiorIndex g1 W hWi) = Real.pi / 2 ∨
      g1.phase (interiorIndex g1 W hWi) = -(Real.pi / 2) := by
    rw [phaseAt, dite_eq_left hWi] at hpW; exact hpW
  -- complement at `W`; the denotation and the fragment survive, the count cannot rise
  obtain ⟨δ, hδ, hequiv⟩ : ∃ δ : ℝ, (δ = -(Real.pi / 2) ∨ δ = Real.pi / 2) ∧
      ZXGraph.GraphEquiv (graphDenote (g1.localComplementShift W δ)) (graphDenote g1) := by
    rcases hpW' with h | h
    · exact ⟨-(Real.pi / 2), Or.inl rfl,
        localComplementLC_preserves_clifford g1 W hWi h hnbw1⟩
    · exact ⟨Real.pi / 2, Or.inr rfl,
        localComplementLCneg_preserves_clifford g1 W hWi h hnbw1⟩
  set g2 := g1.localComplementShift W δ with hg2def
  have hstab2 : IsStabilizer g2 := by
    intro i
    show IsCliffordPhase ((g1.localComplementShift W δ).phase i)
    rw [localComplementShift_phase]
    split_ifs
    · rcases hδ with h | h <;> rw [h]
      · exact (hstab1 i).add isCliffordPhase_neg_pi_div_two
      · exact (hstab1 i).add isCliffordPhase_pi_div_two
    · exact hstab1 i
  have hmeas2 : connectedBelow g2 N ≤ connectedBelow g1 N :=
    connectedBelow_localComplementShift_le g1 W δ N
  have hVnb2 : allNeighboursInterior g2 V :=
    allNeighboursInterior_localComplementShift g1 V W δ hVnb hnbw1
  by_cases hc2 : connNat g2 v.val
  · -- the marked vertex is now proper Clifford; normalise and step at it
    set g3 := normalisePhases g2 hstab2 with hg3def
    have hstab3 : IsStabilizer g3 := isStabilizer_normalisePhases g2 hstab2
    have hVi3 : g3.isInterior V := hVi
    have hconn3 : connNat g3 v.val := hc2
    have hphV2 : phaseAt g2 V = phaseAt g1 V + δ :=
      phaseAt_localComplementShift_adj g1 W V δ hVi hadj1
    have hexp2 : Complex.exp (Complex.I * ((phaseAt g2 V : ℝ) : ℂ)) = Complex.I ∨
        Complex.exp (Complex.I * ((phaseAt g2 V : ℝ) : ℂ)) = -Complex.I := by
      rw [hphV2]; exact expPhase_pauli_add_half hpV hδ
    have hpc3 : phaseAt g3 V = Real.pi / 2 ∨ phaseAt g3 V = -(Real.pi / 2) := by
      refine phaseNormal_properClifford ?_ ?_
      · have := isPhaseNormal_normalisePhases g2 hstab2 (interiorIndex g2 V hVi)
        rw [phaseAt, dite_eq_left hVi3]
        exact this
      · rw [expPhaseAt_normalisePhases g2 hstab2 V]; exact hexp2
    obtain ⟨g4, heq4, hstab4, hlt4, hN4⟩ :=
      exists_step_of_properClifford g3 hstab3 V N hvN (le_trans hN htot1) hVi3 hconn3 hpc3
    refine ⟨g4, ?_, hstab4, ?_, hN4⟩
    · refine heq4.trans ?_
      rw [hg3def, graphDenote_normalisePhases g2 hstab2]
      exact hequiv.trans (by rw [hden1])
    · exact lt_of_lt_of_le (lt_of_lt_of_le hlt4 (le_of_eq rfl)) (le_trans hmeas2 hmeas1)
  · exact ⟨g2, hequiv.trans (by rw [hden1]), hstab2,
      lt_of_lt_of_le (connectedBelow_lt_of_disconnected g1 g2 N
        (fun a ha => connNat_localComplementShift ha) v.val hvN hconV hc2) hmeas1,
      le_trans hN htot1⟩

/-- **A step at any marked interior vertex an edge touches.** Insulating it makes
    it an interior spider, after which `exists_step_of_markedSpider` applies. No
    hypothesis is left on its phase or on its neighbourhood. -/
theorem exists_step_of_markedInterior (g : ZXGraph m n) (hg : IsStabilizer g)
    (hn : IsPhaseNormal g) (v : Fin g.totalVertices) (N : ℕ) (hvN : v.val < N)
    (hN : N ≤ g.totalVertices) (hvi : g.isInterior v) (hconn : connNat g v.val) :
    ∃ g' : ZXGraph m n, ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      IsStabilizer g' ∧ connectedBelow g' N < connectedBelow g N ∧
      N ≤ g'.totalVertices := by
  obtain ⟨g1, hv1, hden1, hstab1, htot1, hmeas1, hnbv1, _, _, _, hcon1, hnorm1⟩ :=
    exists_insulated g hg v.val v.isLt N hN
  obtain ⟨g2, heq2, hstab2, hlt2, hN2⟩ :=
    exists_step_of_markedSpider g1 hstab1 (hnorm1 hn) ⟨v.val, hv1⟩ N hvN
      (le_trans hN htot1) ⟨hvi, hnbv1⟩ (hcon1 v.val v.isLt hconn)
  exact ⟨g2, heq2.trans (by rw [hden1]), hstab2, lt_of_lt_of_le hlt2 hmeas1, hN2⟩

/-- A marked vertex that is interior and that an edge still touches. -/
def HasMarkedInterior (g : ZXGraph m n) (N : ℕ) : Prop :=
  ∃ v : Fin g.totalVertices, v.val < N ∧ g.isInterior v ∧ connNat g v.val

/-- **The stabilizer normal form: no marked interior vertex is left connected.**
    Every graph in the stabilizer fragment denotes, up to a nonzero scalar, a
    phase-normal graph in the fragment in which every vertex below the original
    vertex count is either a boundary vertex or isolated. This is the Clifford
    case of Duncan–Kissinger–Perdrix–van de Wetering Theorem 5.4, with their
    marking read as an index bound. -/
theorem exists_noMarkedInterior (g : ZXGraph m n) (hg : IsStabilizer g) (N : ℕ)
    (hN : N ≤ g.totalVertices) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      N ≤ g'.totalVertices ∧ ¬ HasMarkedInterior g' N := by
  suffices hloop : ∀ k : ℕ, ∀ g0 : ZXGraph m n, IsStabilizer g0 → IsPhaseNormal g0 →
      N ≤ g0.totalVertices → connectedBelow g0 N = k →
      ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
        ZXGraph.GraphEquiv (graphDenote g') (graphDenote g0) ∧
        N ≤ g'.totalVertices ∧ ¬ HasMarkedInterior g' N by
    obtain ⟨g1, hg1, hn1, heq1, hN1, hno⟩ :=
      hloop (connectedBelow (normalisePhases g hg) N) (normalisePhases g hg)
        (isStabilizer_normalisePhases g hg) (isPhaseNormal_normalisePhases g hg) hN rfl
    exact ⟨g1, hg1, hn1, (graphDenote_normalisePhases g hg) ▸ heq1, hN1, hno⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro g0 hg0 hn0 hN0 hk
    by_cases h : HasMarkedInterior g0 N
    · obtain ⟨v, hvN, hvi, hconn⟩ := h
      obtain ⟨g1, heq1, hg1, hlt1, hN1⟩ :=
        exists_step_of_markedInterior g0 hg0 hn0 v N hvN hN0 hvi hconn
      obtain ⟨g2, hg2, hn2, heq2, hN2, hno⟩ :=
        ih (connectedBelow (normalisePhases g1 hg1) N) (hk ▸ hlt1)
          (normalisePhases g1 hg1) (isStabilizer_normalisePhases g1 hg1)
          (isPhaseNormal_normalisePhases g1 hg1) hN1 rfl
      exact ⟨g2, hg2, hn2,
        heq2.trans (((graphDenote_normalisePhases g1 hg1) ▸ heq1)), hN2, hno⟩
    · exact ⟨g0, hg0, hn0, ZXGraph.GraphEquiv.refl _, hN0, h⟩

/-- **The stabilizer normal form.** Every graph in the stabilizer fragment
    denotes, up to a nonzero scalar, a phase-normal graph in the fragment in
    which every vertex of the original graph is either on the boundary or
    isolated: the graph's remaining structure lives entirely on the vertices the
    reduction introduced. -/
theorem exists_stabilizerNormalForm (g : ZXGraph m n) (hg : IsStabilizer g) :
    ∃ g' : ZXGraph m n, IsStabilizer g' ∧ IsPhaseNormal g' ∧
      ZXGraph.GraphEquiv (graphDenote g') (graphDenote g) ∧
      g.totalVertices ≤ g'.totalVertices ∧
      ∀ v : Fin g'.totalVertices, v.val < g.totalVertices → g'.isInterior v →
        ∀ w : Fin g'.totalVertices, g'.adj v w = false := by
  obtain ⟨g', hg', hn', heq', hN', hno⟩ := exists_noMarkedInterior g hg g.totalVertices le_rfl
  refine ⟨g', hg', hn', heq', hN', fun v hvN hvi w => ?_⟩
  by_contra hc
  have hadj : g'.adj v w = true := by
    cases h : g'.adj v w with
    | false => exact absurd h hc
    | true => rfl
  exact hno ⟨v, hvN, hvi, (connNat_iff v.isLt).mpr ⟨w, hadj⟩⟩

/-! ## Towards vertex operators

A local Clifford on a boundary wire is what Backens' GS-LC form carries at each
output. In this model a wire's operator is a chain of spiders on the boundary
edge, and the kernel below is what such a chain contributes: a phase `α` on the
first inserted vertex of a two-vertex subdivision is absorbed into the spider at
the far end of the subdivided edge. -/

/-- Summing a phased vertex and a phase-`0` vertex out of a subdivided edge
    leaves the edge's own Hadamard factor together with the phase, moved to the
    far endpoint. With `α = 0` this is `hadamard_cubed_sum`. -/
lemma hadamard_phase_sum (α : ℝ) (a c : Fin 2) :
    (∑ p : Fin 2, ∑ q : Fin 2,
        hadamardMatrix a p * (if p = 1 then Complex.exp (Complex.I * α) else 1) *
          hadamardMatrix p q * hadamardMatrix q c)
      = hadamardMatrix a c * (if c = 1 then Complex.exp (Complex.I * α) else 1) := by
  have hHH : ∀ p c : Fin 2, (∑ q : Fin 2, hadamardMatrix p q * hadamardMatrix q c)
      = if p = c then 1 else 0 := by
    intro p c
    have hmul : (∑ q : Fin 2, hadamardMatrix p q * hadamardMatrix q c)
        = (hadamardMatrix * hadamardMatrix) p c := rfl
    rw [hmul, hadamardMatrix_sq]
    by_cases h : p = c
    · rw [ite_eq_left h, h]; simp
    · rw [ite_eq_right h]; simp [Matrix.one_apply_ne h]
  calc (∑ p : Fin 2, ∑ q : Fin 2,
        hadamardMatrix a p * (if p = 1 then Complex.exp (Complex.I * α) else 1) *
          hadamardMatrix p q * hadamardMatrix q c)
      = ∑ p : Fin 2, (hadamardMatrix a p *
          (if p = 1 then Complex.exp (Complex.I * α) else 1)) *
          ∑ q : Fin 2, hadamardMatrix p q * hadamardMatrix q c := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun q _ => by ring)
    _ = hadamardMatrix a c * (if c = 1 then Complex.exp (Complex.I * α) else 1) := by
        simp only [hHH]
        rw [Fin.sum_univ_two]
        fin_cases c <;> simp

/-- Subdivide the edge `{x, y}` as `extendEdge` does, but give the first fresh
    vertex the phase `α`. At `α = 0` this is `ZXGraph.extendEdge`. -/
def extendEdgePhase (g : ZXGraph m n) (x y : Fin g.totalVertices) (α : ℝ) :
    ZXGraph m n where
  numInterior := g.numInterior + 2
  phase := fun i =>
    if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩
    else if i.val = g.numInterior then α else 0
  adj := fun i j => ZXGraph.extendAdjNat g x y i.val j.val
  adj_symm := fun i j => ZXGraph.extendAdjNat_symm g x y i.val j.val
  adj_irrefl := fun i => ZXGraph.extendAdjNat_irrefl g x y i.val

@[simp] lemma extendEdgePhase_numInterior (g : ZXGraph m n)
    (x y : Fin g.totalVertices) (α : ℝ) :
    (extendEdgePhase g x y α).numInterior = g.numInterior + 2 := rfl

@[simp] lemma extendEdgePhase_totalVertices (g : ZXGraph m n)
    (x y : Fin g.totalVertices) (α : ℝ) :
    (extendEdgePhase g x y α).totalVertices = g.totalVertices + 2 := by
  simp only [ZXGraph.totalVertices, extendEdgePhase_numInterior]; omega

/-- The phased subdivision has the adjacency of the unphased one. -/
lemma extendEdgePhase_adj (g : ZXGraph m n) (x y : Fin g.totalVertices) (α : ℝ)
    (i j : Fin (extendEdgePhase g x y α).totalVertices) :
    (extendEdgePhase g x y α).adj i j = ZXGraph.extendAdjNat g x y i.val j.val := rfl

/-- Old phases are unchanged; the first fresh vertex carries `α` and the second
    carries `0`. -/
lemma extendEdgePhase_phase (g : ZXGraph m n) (x y : Fin g.totalVertices) (α : ℝ)
    (i : Fin (extendEdgePhase g x y α).numInterior) :
    (extendEdgePhase g x y α).phase i =
      if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩
      else if i.val = g.numInterior then α else 0 := rfl

/-- At phase `0` the phased subdivision is `ZXGraph.extendEdge`. -/
lemma extendEdgePhase_zero (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    extendEdgePhase g x y 0 = g.extendEdge x y := by
  have hph : (fun i : Fin (g.numInterior + 2) =>
      if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩
      else if i.val = g.numInterior then (0 : ℝ) else 0)
      = fun i : Fin (g.numInterior + 2) =>
        if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0 := by
    funext i
    by_cases h : i.val < g.numInterior
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h]
      split_ifs <;> rfl
  show ZXGraph.mk (g.numInterior + 2) _ _ _ _ = _
  congr 1

/-- The phased subdivision is the unphased one with the phase put on the first
    fresh vertex. Every statement about `ZXGraph.extendEdge`'s adjacency — which
    is all of the reindexing machinery — therefore applies to it unchanged. -/
lemma extendEdgePhase_eq_shiftPhase (g : ZXGraph m n) (x y : Fin g.totalVertices)
    (α : ℝ) :
    extendEdgePhase g x y α =
      (g.extendEdge x y).shiftPhase ⟨g.numInterior, by
        rw [ZXGraph.extendEdge_numInterior]; omega⟩ α := by
  show ZXGraph.mk (g.numInterior + 2) _ _ _ _ = _
  congr 1
  funext i
  by_cases h : i.val < g.numInterior
  · simp [Function.update, ZXGraph.extendEdge_phase, h,
      show i.val ≠ g.numInterior by omega, Fin.ext_iff]
  · by_cases h2 : i.val = g.numInterior
    · simp [Function.update, ZXGraph.extendEdge_phase, h2, Fin.ext_iff]
    · simp [Function.update, ZXGraph.extendEdge_phase, h, h2, Fin.ext_iff]

end CatCrypt.Quantum.ZXGraph

end
