/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraph


@[expose] public section
set_option autoImplicit false

/-!
# Faithful Denotation of Graph-Like ZX Graphs

The `ZXGraph.toZXDiagram` conversion in `ZXGraph.lean` is a *stub*: for
`numInterior ≠ 1` it discards the graph and returns the placeholder
`.zSpider m n 0`. Consequently the equivalence theorems `localComplement_equiv`
and `pivot_equiv` proved there are **vacuous** for the interesting
multi-vertex regime — they only relate two copies of the same placeholder.

This file provides a *faithful* matrix denotation `graphDenote` that
depends on every edge and every phase of the graph, via the standard
tensor-network semantics of a graph-like ZX diagram:

  ⟨out i | M | in j⟩
    = ∑_{assignments b compatible with i, j}
        ∏_v (spider weight of v under b)
        ∏_{Hadamard edges (u,v)} H(b_u, b_v)

where the sum ranges over all `Fin 2`-assignments to the interior vertices
(boundary vertices are pinned by the bits of the input column index `j` and
output row index `i`), each interior Z-spider with phase `α` contributes
`exp(i·α)` when its bit is `1` and `1` otherwise, and each Hadamard edge
contributes the corresponding entry of the 2×2 Hadamard matrix
`(1/√2)·(-1)^(b_u·b_v)`.

## Main results

* `graphDenote` — the matrix of a graph-like diagram as a sum over assignments of the interior
  vertices, depending on every edge and phase;
* `GraphEquiv`, `SoundRewrite` — equality up to a nonzero scalar, and rewrites that preserve it;
* `localComplementLC_preserves_clifford`, `pivotLC_preserves` — local complementation at an
  interior vertex of phase `π/2`, and pivoting along an edge between interior vertices of phase `0`,
  each with all neighbours interior and with the phase corrections, preserve `graphDenote` up to a
  nonzero scalar;
* `not_localComplement_preserves` — local complementation without the corrections does not.

## Non-vacuity

`graphDenote` is faithful: distinct edge/phase data produce distinct
matrices. The `example` `graphDenote_not_vacuous` exhibits a concrete two-interior
-vertex, one-edge graph whose `(0,0)` scalar entry equals `√2`, which is **not**
the `(0,0)` entry (`= 2`) of the placeholder `.zSpider 0 0 0`. Hence the
denotation truly sees the edge — it is not the discarding stub.

## Local complementation (GOAL a2)

`localComplement_preserves` is the Duncan et al. local-complementation soundness
statement against this faithful denotation. As *universally* quantified over
every interior vertex it is **false**: `not_localComplement_preserves` gives a
machine-checked counterexample (`isoPiGraph` — an isolated interior vertex of
phase `π`, whose denotation is the zero scalar while its local complement's is
`2 + 2i`). The faithful denotation sees this obstruction. The corrected,
well-posed statement is `localComplement_preserves_clifford`, under the three
preconditions the refutations pin down: `v`'s phase `= +π/2` (the Clifford domain;
`−π/2` also vanishes), `graphDenote g ≠ 0` (non-degeneracy), and
`allNeighboursInterior g v` (`localComplement` compensates phases only on interior
neighbours). It is proved modulo a single documented core lemma
`localComplement_entry_uniform_scalar` — the 𝔽₂ Gaussian-character sum over `N(v)`.

## References

* Kissinger, van de Wetering — *Reducing the number of non-Clifford gates in
  quantum circuits*, Physical Review A 2020
* Duncan, Kissinger, Perdrix, van de Wetering — *Graph-theoretic Simplification
  of Quantum Circuits with the ZX-calculus*, Quantum 4, 2020
* Backens — *The ZX-calculus is complete for stabilizer quantum mechanics*,
  New J. Phys. 16, 2014 (graph-like normal form)
-/

open scoped Matrix ComplexOrder

noncomputable section

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

-- The graph transforms keep `numInterior`; unfolding them when implicit
-- arguments are checked lets `Fin g.totalVertices` and `Fin (f g).totalVertices`
-- be identified.
attribute [local implicit_reducible] ZXGraph.shiftPhase ZXGraph.complementEdgesIn
  ZXGraph.shiftNeighbourPhases ZXGraph.isolateVertex ZXGraph.localComplementShift
  ZXGraph.localComplementLC ZXGraph.negPhases ZXGraph.pivotLC ZXGraph.pivotLCgen

/-! ## Bit extraction for boundary pinning -/

/-- The `k`-th bit of a natural number `x` (little-endian), as `Fin 2`. -/
def bitOf (x k : ℕ) : Fin 2 := if x / 2 ^ k % 2 = 1 then 1 else 0

lemma bitOf_eq_testBit (x k : ℕ) : bitOf x k = if x.testBit k then 1 else 0 := by
  unfold bitOf
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ k % 2 = 1 <;> simp [h]

/-- A number below `2 ^ n` is determined by its first `n` bits. -/
lemma eq_of_bitOf_eq {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k, k < n → bitOf x k = bitOf y k) : x = y := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < n
  · have hb := h k hk
    rw [bitOf_eq_testBit, bitOf_eq_testBit] at hb
    revert hb
    cases x.testBit k <;> cases y.testBit k <;> simp
  · have hle : (2 : ℕ) ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy hle)]


/-- A matrix index below `2 ^ n` viewed as its bit vector. `graphDenote` pins
    the boundary through `bitOf`, so this is the change of variables that turns
    a statement about a row or column index into one about the boundary bits. -/
def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
  Equiv.ofBijective (fun i k => bitOf i.val k.val)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun i j h => Fin.ext (eq_of_bitOf_eq i.isLt j.isLt fun k hk => congrFun h ⟨k, hk⟩),
        by simp⟩)

@[simp] lemma bitsEquiv_apply (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) :
    bitsEquiv n i k = bitOf i.val k.val := rfl

/-- The index agreeing with `i` except that its `k`-th bit is `x`. A step lemma
    that resums one boundary bit lands on this index. -/
def setBit (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) (x : Fin 2) : Fin (2 ^ n) :=
  (bitsEquiv n).symm (Function.update (bitsEquiv n i) k x)

@[simp] lemma bitsEquiv_setBit (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) (x : Fin 2) :
    bitsEquiv n (setBit n i k x) = Function.update (bitsEquiv n i) k x :=
  (bitsEquiv n).apply_symm_apply _

@[simp] lemma bitOf_setBit_self (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) (x : Fin 2) :
    bitOf (setBit n i k x).val k.val = x := by
  have h := congrFun (bitsEquiv_setBit n i k x) k
  rwa [Function.update_self] at h

lemma bitOf_setBit_of_ne (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) (x : Fin 2)
    {l : ℕ} (hl : l < n) (hlk : l ≠ k.val) :
    bitOf (setBit n i k x).val l = bitOf i.val l := by
  have h := congrFun (bitsEquiv_setBit n i k x) ⟨l, hl⟩
  rwa [Function.update_of_ne (fun hc => hlk (congrArg Fin.val hc))] at h


@[simp] lemma setBit_idem (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) (x y : Fin 2) :
    setBit n (setBit n i k x) k y = setBit n i k y := by
  rw [setBit, bitsEquiv_setBit, Function.update_idem, setBit]
@[simp] lemma setBit_bitOf (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) :
    setBit n i k (bitOf i.val k.val) = i := by
  rw [setBit, show Function.update (bitsEquiv n i) k (bitOf i.val k.val) = bitsEquiv n i from
    funext fun l => by
      by_cases h : l = k
      · subst h; rw [Function.update_self, bitsEquiv_apply]
      · rw [Function.update_of_ne h]]
  exact (bitsEquiv n).symm_apply_apply i
/-! ## Local weights of the tensor network -/

/-- Spider weight of vertex `v` under assignment `b`.

    Interior vertices carry their phase `α`: weight `exp(i·α)` if `b v = 1`,
    else `1`. Boundary vertices are phase-`0` Z-spiders, contributing `1`. -/
def vertexWeight (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (v : Fin g.totalVertices) : ℂ :=
  if h : v.val ≥ m + n then
    -- interior vertex: index into the phase array
    let vi : Fin g.numInterior :=
      ⟨v.val - (m + n), by
        have := v.isLt; simp only [ZXGraph.totalVertices] at this; omega⟩
    if b v = 1 then Complex.exp (Complex.I * ↑(g.phase vi)) else 1
  else
    -- boundary vertex: phase 0 ⇒ weight 1 regardless of bit
    1

/-- Hadamard-edge factor for the ordered pair `(i, j)`.

    Each undirected Hadamard edge `{i,j}` (`g.adj i j = true`) is counted once,
    on its `i.val < j.val` representative, contributing the Hadamard matrix
    entry `H(b_i, b_j) = (1/√2)·(-1)^(b_i·b_j)`. All other pairs contribute `1`. -/
def edgeFactor (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  if p.1.val < p.2.val ∧ g.adj p.1 p.2 then hadamardMatrix (b p.1) (b p.2) else 1

/-- Weight of a complete vertex assignment: the product of all spider weights
    and all Hadamard-edge factors. -/
def assignWeight (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ v, vertexWeight g b v) *
    (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p)

/-- Whether an assignment `b` is compatible with output row index `i` and
    input column index `j`: every input boundary vertex (index `k < m`) carries
    the `k`-th bit of `j`, and every output boundary vertex (index `m + k`,
    `k < n`) carries the `k`-th bit of `i`. -/
def compatible (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (b : Fin g.totalVertices → Fin 2) : Prop :=
  (∀ k : Fin m, b ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
      = bitOf j.val k.val) ∧
  (∀ k : Fin n, b ⟨m + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
      = bitOf i.val k.val)

instance (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (b : Fin g.totalVertices → Fin 2) : Decidable (compatible g i j b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## The faithful denotation -/

/-- **Faithful matrix denotation of a graph-like ZX graph.**

    The `(i, j)` entry is the sum, over all assignments `b` compatible with the
    boundary pinning given by `i` and `j`, of the assignment weight
    `assignWeight g b`. This is the standard tensor-network contraction for a
    graph-like ZX diagram and depends on every edge and phase of `g`
    (cf. `graphDenote_not_vacuous`). -/
def graphDenote (g : ZXGraph m n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ :=
  Matrix.of fun i j =>
    ∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b

/-! ## Non-vacuity: the denotation sees edges and phases

We exhibit a concrete graph with two interior vertices and a single Hadamard
edge between them, no boundaries (`m = n = 0`), whose scalar denotation is `√2`,
distinguishing it from the placeholder `.zSpider 0 0 0` (whose scalar is `2`). -/

/-- A two-interior-vertex graph with a single Hadamard edge `{0,1}` and both
    phases `0`, with no boundary wires. Used to certify that `graphDenote`
    actually depends on the edge structure. -/
def twoVertexEdge : ZXGraph 0 0 where
  numInterior := 2
  phase := fun _ => 0
  adj := fun i j => (i ≠ j)
  adj_symm := by intro i j; by_cases h : i = j <;> simp [h, eq_comm]
  adj_irrefl := by intro i; simp

/-- `twoVertexEdge` has two interior vertices. -/
@[simp] lemma twoVertexEdge_totalVertices : twoVertexEdge.totalVertices = 2 := rfl

/-- For `twoVertexEdge`, the assignment weight reduces to the single Hadamard-edge
    factor `H(b 0, b 1)`: all spider weights are `1` (phase `0`) and the only edge
    with `i < j` is `{0,1}`. -/
lemma twoVertexEdge_assignWeight (b : Fin twoVertexEdge.totalVertices → Fin 2) :
    assignWeight twoVertexEdge b =
      hadamardMatrix (b ⟨0, by simp⟩) (b ⟨1, by simp⟩) := by
  have hv : (∏ x : Fin twoVertexEdge.totalVertices, vertexWeight twoVertexEdge b x) = 1 := by
    apply Finset.prod_eq_one
    intro x _
    simp [vertexWeight, twoVertexEdge]
  have he : (∏ p : Fin twoVertexEdge.totalVertices × Fin twoVertexEdge.totalVertices,
      edgeFactor twoVertexEdge b p) = hadamardMatrix (b ⟨0, by simp⟩) (b ⟨1, by simp⟩) := by
    rw [Fintype.prod_prod_type]
    refine Eq.trans (Fin.prod_univ_two _) ?_
    refine (congrArg₂ (· * ·) (Fin.prod_univ_two _) (Fin.prod_univ_two _)).trans ?_
    simp only [edgeFactor, twoVertexEdge]
    norm_num
  rw [assignWeight, hv, he, one_mul]

/-- The scalar denotation of `twoVertexEdge` is `√2` — manifestly *not* the
    scalar `2` of the placeholder `.zSpider 0 0 0`, certifying that `graphDenote`
    reads the edge. -/
lemma graphDenote_twoVertexEdge_zero :
    graphDenote twoVertexEdge ⟨0, by simp⟩ ⟨0, by simp⟩ = (↑(Real.sqrt 2) : ℂ) := by
  simp only [graphDenote, Matrix.of_apply, compatible, IsEmpty.forall_iff, and_self, ite_true,
    one_mul, twoVertexEdge_assignWeight]
  -- The summand depends only on `(b 0, b 1)`; reindex over `Fin 2 × Fin 2`.
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _
      (fun p => hadamardMatrix p.1 p.2)
      (by intro x; simp [finTwoArrowEquiv_apply, piFinTwoEquiv])).trans ?_
  -- Evaluate the four-term sum: H00 + H01 + H10 + H11 = s + s + s + (-s) = 2·s = √2.
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hadamardMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  ring_nf
  rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_mul, Complex.ofReal_inj]
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity : Real.sqrt 2 ≠ 0),
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- **Non-vacuity of `graphDenote`.**

    The faithful denotation distinguishes the one-edge two-vertex graph
    `twoVertexEdge` from the placeholder `.zSpider 0 0 0` to which the stub
    `ZXGraph.toZXDiagram` collapses every multi-vertex graph: their `(0,0)`
    entries are `√2` and `2` respectively. Hence `graphDenote` truly depends on
    the edges/phases of the graph — it is not the discarding stub. -/
example :
    graphDenote twoVertexEdge ≠
      (ZXDiagram.zSpider 0 0 0 : ZXDiagram 0 0).denote := by
  intro h
  have hentry : graphDenote twoVertexEdge ⟨0, by simp⟩ ⟨0, by simp⟩
      = (ZXDiagram.zSpider 0 0 0 : ZXDiagram 0 0).denote ⟨0, by simp⟩ ⟨0, by simp⟩ := by
    rw [h]
  rw [graphDenote_twoVertexEdge_zero] at hentry
  -- RHS entry is `2`; `√2 ≠ 2`.
  simp only [ZXDiagram.denote, zSpiderMatrix, Matrix.of_apply, repeatedBasisKet,
    Complex.exp_zero, Complex.ofReal_zero, mul_zero] at hentry
  norm_num at hentry
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_inj] at hentry
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

/-! ## Scalar equivalence for the matrix denotation

The ZX calculus identifies diagrams up to a nonzero global scalar. We use the
matrix-level analogue of `ZXDiagram.equiv` for `graphDenote`. -/

/-- Two graph denotations are equivalent if equal up to a nonzero complex scalar
    (the matrix-level analogue of `ZXDiagram.equiv`). -/
def GraphEquiv {m n : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ A = c • B

namespace GraphEquiv

/-- `GraphEquiv` is reflexive (scalar `1`). -/
@[refl] lemma refl {m n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ) :
    GraphEquiv A A := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

/-- `GraphEquiv` is symmetric (invert the scalar). -/
lemma symm {m n : ℕ} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (h : GraphEquiv A B) : GraphEquiv B A := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- `GraphEquiv` is transitive (multiply the scalars) — the engine for composing
    local-complementation / elimination steps up to a single global scalar. -/
lemma trans {m n : ℕ} {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ}
    (h1 : GraphEquiv A B) (h2 : GraphEquiv B C) : GraphEquiv A C := by
  obtain ⟨c1, hc1, rfl⟩ := h1
  obtain ⟨c2, hc2, rfl⟩ := h2
  exact ⟨c1 * c2, mul_ne_zero hc1 hc2, by rw [smul_smul]⟩

end GraphEquiv

/-! ## Verified ZX-normalisation pipeline -/

/-- A ZX graph rewrite is **sound** if it preserves `graphDenote` up to a nonzero
    scalar (a `GraphEquiv`). The proven local-complementation / pivot theorems
    (`localComplementLC_preserves_clifford`, `localComplementLCneg_preserves_clifford`,
    `pivotLC_preserves`) exhibit this for their operations under the stated
    preconditions; a *total* sound rewrite guards on those preconditions (apply the
    operation where eligible, else identity). -/
def SoundRewrite (r : ZXGraph m n → ZXGraph m n) : Prop :=
  ∀ g : ZXGraph m n, GraphEquiv (graphDenote (r g)) (graphDenote g)

/-- **ZX-normalisation pipeline certificate.** Any finite sequence of sound rewrites,
    applied left-to-right, preserves `graphDenote` up to a single nonzero scalar — by
    `GraphEquiv.trans`. This is the ZX-level analogue of the `unitaryDenote` verified-pass
    pipeline (`fullOptimize`). Connecting it to the `Circuit`/`unitaryDenote` optimiser
    additionally needs the ZX→`Circuit` extraction (the open `b` frontier); at the ZX
    level the certificate is complete. -/
lemma SoundRewrite.foldl_preserves (rs : List (ZXGraph m n → ZXGraph m n))
    (h : ∀ r ∈ rs, SoundRewrite r) (g : ZXGraph m n) :
    GraphEquiv (graphDenote (rs.foldl (fun g r => r g) g)) (graphDenote g) := by
  induction rs generalizing g with
  | nil => exact GraphEquiv.refl _
  | cons r rest ih =>
    have hr : SoundRewrite r := h r (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ s ∈ rest, SoundRewrite s := fun s hs => h s (List.mem_cons.mpr (Or.inr hs))
    simp only [List.foldl_cons]
    exact (ih hrest (r g)).trans (hr g)

/-! ## A counterexample to the unconditional statement

The statement `localComplement_preserves` below (`graphDenote (LC g v) = c •
graphDenote g` for a *nonzero* scalar `c`) is **false as written** once one
takes `v` to be an interior vertex whose phase makes its summed-out bit-factor
vanish, *and* `v` is isolated (so local complementation only shifts `v`'s phase
with nothing to compensate against).

Concretely take a boundary-free graph with two interior vertices, **no edges**,
phases `[π, 0]`. Vertex `0` is isolated, so:

* `graphDenote g` factors as `(1 + e^{iπ}) · (1 + e^{i·0}) = 0 · 2 = 0` — the
  zero (1×1) matrix.
* `localComplement g 0` shifts vertex `0`'s phase by `-π/2` (no neighbour
  toggles, no neighbour phase shifts, since `N(0) = ∅`), giving
  `(1 + e^{i(π - π/2)}) · 2 = (1 + i)·2 ≠ 0`.

`GraphEquiv A B` demands `A = c • B`; with `B = 0` and `A ≠ 0` no `c` works.
This is the *isolated-Clifford-phase* obstruction: the Duncan et al.
local-complementation theorem holds for a vertex carrying phase `±π/2` and
relies on the toggled neighbourhood, not for an arbitrary interior phase on an
isolated vertex. The denotation is faithful (it sees this), so the unconditional
statement is false as stated. The lemmas below pin this down. -/

/-- A boundary-free graph: two interior vertices, **no edges**, phases `[π, 0]`.
    Vertex `0` is isolated and carries phase `π`, the configuration that breaks
    the unconditional local-complementation statement. -/
def isoPiGraph : ZXGraph 0 0 where
  numInterior := 2
  phase := fun i => if i = 0 then Real.pi else 0
  adj := fun _ _ => false
  adj_symm := by intro i j; rfl
  adj_irrefl := by intro i; rfl

@[simp] lemma isoPiGraph_totalVertices : isoPiGraph.totalVertices = 2 := rfl

/-- For `isoPiGraph`, every Hadamard-edge factor is `1` (there are no edges),
    so `assignWeight` is the bare product of the two vertex weights. -/
lemma isoPiGraph_assignWeight (b : Fin isoPiGraph.totalVertices → Fin 2) :
    assignWeight isoPiGraph b =
      vertexWeight isoPiGraph b ⟨0, by simp⟩ * vertexWeight isoPiGraph b ⟨1, by simp⟩ := by
  have he : (∏ p : Fin isoPiGraph.totalVertices × Fin isoPiGraph.totalVertices,
      edgeFactor isoPiGraph b p) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    simp [edgeFactor, isoPiGraph]
  have hv : (∏ x : Fin isoPiGraph.totalVertices, vertexWeight isoPiGraph b x) =
      vertexWeight isoPiGraph b ⟨0, by simp⟩ * vertexWeight isoPiGraph b ⟨1, by simp⟩ :=
    Fin.prod_univ_two (vertexWeight isoPiGraph b)
  rw [assignWeight, hv, he, mul_one]

/-- The interior vertex `⟨0,…⟩` of `isoPiGraph` is interior (all vertices are,
    since `m = n = 0`). -/
lemma isoPiGraph_isInterior_zero : isoPiGraph.isInterior ⟨0, by simp⟩ := by
  simp [ZXGraph.isInterior]

/-- The neighbourhood of vertex `0` in `isoPiGraph` is empty (no edges). -/
lemma isoPiGraph_neighbours_zero : isoPiGraph.neighbours ⟨0, by simp⟩ = ∅ := by
  ext w
  simp only [ZXGraph.neighbours, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => absurd h (by simp [isoPiGraph]), fun h => absurd h (Finset.notMem_empty w)⟩

/-- The explicit normal form of `localComplement isoPiGraph 0`: because vertex
    `0` is isolated, the edge-complement and neighbour-phase-shift steps are
    no-ops, and local complementation reduces (definitionally) to a single
    `shiftPhase` of vertex `0` by `-π/2`. Working with this *named* graph avoids
    the dependent-`Fin`-index friction of rewriting under `localComplement`. -/
def isoPiLC : ZXGraph 0 0 :=
  ((isoPiGraph.complementEdgesIn (isoPiGraph.neighbours ⟨0, by decide⟩)).shiftPhase
      ⟨0, by decide⟩ (-(Real.pi / 2))).shiftNeighbourPhases ⟨0, by decide⟩ (Real.pi / 2)

/-- `localComplement isoPiGraph 0 = isoPiLC` definitionally (vertex `0` isolated). -/
lemma isoPi_LC_eq (hv : isoPiGraph.isInterior ⟨0, by simp⟩) :
    isoPiGraph.localComplement ⟨0, by simp⟩ hv = isoPiLC := rfl

@[simp] lemma isoPiLC_totalVertices : isoPiLC.totalVertices = 2 := rfl

/-- `isoPiLC` is edgeless (vertex `0` was isolated, so no edges were toggled). -/
lemma isoPiLC_adj (i j : Fin isoPiLC.totalVertices) : isoPiLC.adj i j = false := by
  have hadj : ∀ a c, isoPiGraph.adj a c = false := fun _ _ => rfl
  simp only [isoPiLC, ZXGraph.shiftNeighbourPhases, ZXGraph.shiftPhase,
    ZXGraph.complementEdgesIn, isoPiGraph_neighbours_zero]
  rw [ite_eq_right (fun h => Finset.notMem_empty _ h.1)]
  exact hadj i j

/-- After local complementation, vertex `0` of `isoPiGraph` carries phase `π/2`
    (the original `π` shifted by `-π/2`). -/
lemma isoPiLC_phase_zero : isoPiLC.phase ⟨0, by decide⟩ = Real.pi / 2 := by
  have hph : isoPiGraph.phase ⟨0, by decide⟩ = Real.pi := by simp [isoPiGraph]
  have hadj : ∀ a c, isoPiGraph.adj a c = false := fun _ _ => rfl
  simp only [isoPiLC, ZXGraph.shiftNeighbourPhases, ZXGraph.shiftPhase, ZXGraph.complementEdgesIn,
    isoPiGraph_neighbours_zero, hadj, Function.update_self, hph]
  rw [ite_eq_right]
  · ring
  · intro hc; rw [ite_eq_right (fun h => Finset.notMem_empty _ h.1)] at hc; exact Bool.false_ne_true hc

/-- Vertex `1` of `isoPiLC` keeps phase `0`. -/
lemma isoPiLC_phase_one : isoPiLC.phase ⟨1, by decide⟩ = 0 := by
  have hph : isoPiGraph.phase ⟨1, by decide⟩ = 0 := by
    simp only [isoPiGraph]; rw [ite_eq_right (by decide)]
  have hadj : ∀ a c, isoPiGraph.adj a c = false := fun _ _ => rfl
  simp only [isoPiLC, ZXGraph.shiftNeighbourPhases, ZXGraph.shiftPhase, ZXGraph.complementEdgesIn,
    isoPiGraph_neighbours_zero, hadj]
  rw [ite_eq_right]
  · rw [Function.update_apply, ite_eq_right (by decide), hph]
  · intro hc; rw [ite_eq_right (fun h => Finset.notMem_empty _ h.1)] at hc; exact Bool.false_ne_true hc

/-- `isoPiLC` being edgeless, `assignWeight` is the product of the two vertex weights. -/
lemma isoPiLC_assignWeight (b : Fin isoPiLC.totalVertices → Fin 2) :
    assignWeight isoPiLC b =
      vertexWeight isoPiLC b ⟨0, by simp⟩ * vertexWeight isoPiLC b ⟨1, by simp⟩ := by
  have he : (∏ p : Fin isoPiLC.totalVertices × Fin isoPiLC.totalVertices,
      edgeFactor isoPiLC b p) = 1 := by
    apply Finset.prod_eq_one
    intro p _
    simp only [edgeFactor, isoPiLC_adj, Bool.false_eq_true, and_false, ite_false]
  have hv2 : (∏ x : Fin isoPiLC.totalVertices, vertexWeight isoPiLC b x) =
      vertexWeight isoPiLC b ⟨0, by simp⟩ * vertexWeight isoPiLC b ⟨1, by simp⟩ :=
    Fin.prod_univ_two _
  rw [assignWeight, hv2, he, mul_one]

/-- The `(0,0)` denotation of `isoPiLC` is `2·(1 + i) = 2 + 2i`, real part `2 ≠ 0`. -/
lemma graphDenote_isoPiLC_zero :
    graphDenote isoPiLC ⟨0, by simp⟩ ⟨0, by simp⟩ = 2 + 2 * Complex.I := by
  have hvw0 : ∀ b : Fin isoPiLC.totalVertices → Fin 2,
      vertexWeight isoPiLC b ⟨0, by simp⟩
      = (if b ⟨0, by simp⟩ = 1 then Complex.exp (Complex.I * ↑(Real.pi / 2)) else 1) := by
    intro b
    rw [vertexWeight, dite_eq_left (show (0 : ℕ) ≥ 0 + 0 by simp)]
    simp only [Nat.add_zero, Nat.sub_zero, isoPiLC_phase_zero]
  have hvw1 : ∀ b : Fin isoPiLC.totalVertices → Fin 2,
      vertexWeight isoPiLC b ⟨1, by simp⟩ = 1 := by
    intro b
    rw [vertexWeight, dite_eq_left (show (1 : ℕ) ≥ 0 + 0 by simp)]
    simp only [Nat.add_zero, Nat.sub_zero, isoPiLC_phase_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, ite_self]
  simp only [graphDenote, Matrix.of_apply, compatible, IsEmpty.forall_iff, and_self, ite_true,
    one_mul, isoPiLC_assignWeight, hvw0, hvw1, mul_one]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _
      (fun p : Fin 2 × Fin 2 =>
        (if p.1 = 1 then Complex.exp (Complex.I * ↑(Real.pi / 2)) else 1)) ?_).trans ?_
  · intro x
    simp only [finTwoArrowEquiv_apply, piFinTwoEquiv]
    congr 1
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hpi2 : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
      rw [show (Complex.I * ↑(Real.pi / 2)) = (↑(Real.pi / 2) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    simp only [hpi2]; norm_num; ring

/-- **The `(0,0)` denotation of `isoPiGraph` is the zero scalar.** Vertex `0`
    carries phase `π`, and being isolated its summed-out bit contributes the
    factor `1 + e^{iπ} = 0`. -/
lemma graphDenote_isoPi_zero :
    graphDenote isoPiGraph ⟨0, by simp⟩ ⟨0, by simp⟩ = 0 := by
  have hvw0 : ∀ b : Fin isoPiGraph.totalVertices → Fin 2,
      vertexWeight isoPiGraph b ⟨0, by simp⟩
        = (if b ⟨0, by simp⟩ = 1 then Complex.exp (Complex.I * ↑Real.pi) else 1) := by
    intro b; simp [vertexWeight, isoPiGraph]; rfl
  have hvw1 : ∀ b : Fin isoPiGraph.totalVertices → Fin 2,
      vertexWeight isoPiGraph b ⟨1, by simp⟩ = 1 := by
    intro b; simp [vertexWeight, isoPiGraph]
  simp only [graphDenote, Matrix.of_apply, compatible, IsEmpty.forall_iff, and_self, ite_true,
    one_mul, isoPiGraph_assignWeight, hvw0, hvw1, mul_one]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) _
      (fun p : Fin 2 × Fin 2 =>
        (if p.1 = 1 then Complex.exp (Complex.I * ↑Real.pi) else 1)) ?_).trans ?_
  · intro x; simp [finTwoArrowEquiv_apply, piFinTwoEquiv]; rfl
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [show Complex.I * (↑Real.pi) = (↑Real.pi) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num

/-- **The unconditional `localComplement_preserves` statement is FALSE.**

    With `g := isoPiGraph`, `v := ⟨0,…⟩` (interior, since `m = n = 0`) and
    `2 ≤ isoPiGraph.numInterior`, the conclusion `GraphEquiv (graphDenote (LC g v))
    (graphDenote g)` would force `graphDenote (LC g v) = c • graphDenote g`.
    But `graphDenote g` is the **zero** matrix (`graphDenote_isoPi_zero`) while
    `graphDenote (LC g v)` is `2 + 2i ≠ 0` (`graphDenote_isoPiLC_zero`), so no
    scalar `c` can relate them.

    This is the *isolated-Clifford-phase obstruction*: local complementation
    shifts an isolated interior vertex's phase with nothing to compensate, and
    a phase of `π` makes the original denotation vanish while the shifted `π/2`
    denotation does not. The Duncan et al. theorem holds for a vertex of
    phase `±π/2` (or, more generally, where the toggled neighbourhood carries the
    compensation); it is *not* an unconditional identity for arbitrary interior
    phases. -/
theorem not_localComplement_preserves :
    ¬ (∀ {m n : ℕ} (g : ZXGraph m n) (v : Fin g.totalVertices)
        (hv : g.isInterior v), 2 ≤ g.numInterior →
        GraphEquiv (graphDenote (g.localComplement v hv)) (graphDenote g)) := by
  intro H
  obtain ⟨c, _hc, hEq⟩ :=
    H isoPiGraph ⟨0, by simp⟩ isoPiGraph_isInterior_zero (by decide)
  rw [isoPi_LC_eq isoPiGraph_isInterior_zero] at hEq
  have hcol := congrFun (congrFun hEq ⟨0, by simp⟩) ⟨0, by simp⟩
  rw [graphDenote_isoPiLC_zero] at hcol
  simp only [Matrix.smul_apply, graphDenote_isoPi_zero, smul_eq_mul, mul_zero] at hcol
  -- `2 + 2i = 0` is impossible (real part `2 ≠ 0`).
  have hre : (2 + 2 * Complex.I).re = (0 : ℂ).re := by rw [hcol]
  simp at hre

/-! ## Local complementation soundness (GOAL a2)

This is the Duncan–Kissinger–Perdrix–van de Wetering local-complementation
identity, now stated against the *faithful* `graphDenote` (not the discarding
stub). It is the combinatorial core of graph-theoretic ZX simplification. -/

/-! ### Local-complementation soundness (a2) — corrected target

**Local complementation preserves the faithful denotation up to a global
    scalar** (Duncan et al. 2020, Theorem 1) — the CONDITIONAL form below.

    Unlike `ZXGraph.localComplement_equiv` (which is vacuous in the
    `numInterior ≥ 2` regime because `ZXGraph.toZXDiagram` discards the graph),
    this statement is against the faithful `graphDenote`.

    **This statement, as quantified here, is false.** The universally-quantified
    version (over every interior `v` of every graph with `2 ≤ numInterior`) is
    refuted by `not_localComplement_preserves`: take `isoPiGraph` (two interior vertices,
    no edges, phases `[π, 0]`) and `v := ⟨0,…⟩`. Vertex `0` is *isolated*, so
    `localComplement` only shifts its phase by `-π/2` with no toggled
    neighbourhood to compensate. Then

    * `graphDenote isoPiGraph = 0` (its `(0,0)` entry is `1 + e^{iπ} = 0`,
      `graphDenote_isoPi_zero`), while
    * `graphDenote (localComplement isoPiGraph ⟨0,…⟩) = 2 + 2i ≠ 0`
      (the shifted phase `π/2` gives `1 + e^{iπ/2}`, `graphDenote_isoPiLC_zero`).

    `GraphEquiv A B := ∃ c ≠ 0, A = c • B` then forces `A = c • 0 = 0`,
    contradicting `A ≠ 0`. The underlying denotation is faithful —
    it *sees* the obstruction — so the gap is in the statement, not the
    semantics.

    The Duncan et al. theorem needs an extra hypothesis pinning `v`'s
    phase to `±π/2` (the Clifford case the rule is stated for), or excluding the
    degenerate vanishing scalar (e.g. `graphDenote g ≠ 0`). With such a
    hypothesis the remaining obligation is the local-complementation rewrite:
    the per-summand identity reduces to the single-qubit **Euler decomposition**
    `H = e^{iπ/4}·Z(π/2)·X(π/2)·Z(π/2)` (the `√2`/phase bookkeeping of
    `ZXCalculus.hadamardBox_denote_eq`) together with the **strong
    complementation / bialgebra** rule relating Z-spider copies through Hadamard
    edges (`ZXCalculus.bialgebra'`, `ZXCalculus.pi_copy`), propagated through the
    assignment sum over `N(v)` — a Gaussian-elimination-style reindexing of the
    inner `∑_b` together with the sign-count lemma
    `∑ (x : 𝔽₂^k), (-1)^(xᵀ M x) = ±(√2)^(rank adjustments)`.

    The faithfulness of the underlying denotation is certified independently by
    `graphDenote_twoVertexEdge_zero` / the non-vacuity `example` above.

    No theorem is stated unconditionally here: the unconditional form is FALSE
    (`not_localComplement_preserves`). The well-posed target is the Clifford-case
    statement — hypothesis `g.phase ⟨v⟩ = ±π/2` (the rule's actual domain), under
    which the obligation is the Euler + strong-complementation Gaussian-sum core
    described above. That conditional theorem is `localComplementLC_preserves_clifford`
    below, for the corrected operation `localComplementLC`. -/

/-! ## Clifford-case local-complementation soundness

We now prove the conditional theorem. The denotation operations
(`complementEdgesIn`, `shiftPhase`, `shiftNeighbourPhases`) all update the
`ZXGraph` structure with `numInterior := g.numInterior` *definitionally*, hence
`(g.localComplement v hv).totalVertices` is *definitionally* `g.totalVertices`
and we never need a `Fin.cast`. -/

/-- The interior phase-array index of an interior vertex `v` (`v.val ≥ m + n`):
    `v.val - (m + n)`. This is the index `localComplement` uses for the `-π/2`
    self-phase shift, and the index named in the theorem's `hph` hypothesis. -/
def interiorIndex (g : ZXGraph m n) (v : Fin g.totalVertices) (hv : g.isInterior v) :
    Fin g.numInterior :=
  ⟨v.val - (m + n), by
    have hv' : v.val < g.totalVertices := v.isLt
    have : v.val ≥ m + n := hv
    simp only [ZXGraph.totalVertices] at hv'; omega⟩

/-- **Congruence for `graphDenote`.** `graphDenote` depends on a graph only
    through its `numInterior`, `phase` and `adj` data. We use it for two graphs
    `g`, `g'` whose `numInterior` (hence `totalVertices` and the assignment type
    `Fin _ → Fin 2`) coincide *definitionally* — the situation for the
    structure-update chain produced by `localComplement`, which sets
    `numInterior := g.numInterior`. The hypothesis `hnum : g'.numInterior =
    g.numInterior` is `rfl` at every call site here, so the assignment type is
    literally shared and `b : Fin g.totalVertices → Fin 2` is accepted by
    definitional equality where a `Fin g'.totalVertices → Fin 2` is expected.

    `hadj` and `hphase` express pointwise agreement of the adjacency and the
    interior-phase data (indexed via `interiorIndex`). -/
lemma graphDenote_congr_exp (g g' : ZXGraph m n)
    (hnum : g'.numInterior = g.numInterior)
    (hadj : ∀ i j : Fin g.totalVertices, g.adj i j
      = g'.adj (Fin.cast (by simp only [ZXGraph.totalVertices, hnum]) i)
               (Fin.cast (by simp only [ZXGraph.totalVertices, hnum]) j))
    (hphase : ∀ v : Fin g.totalVertices, ∀ hv : g.isInterior v,
      Complex.exp (Complex.I * (g.phase (interiorIndex g v hv) : ℂ))
        = Complex.exp (Complex.I * (g'.phase (Fin.cast hnum.symm (interiorIndex g v hv)) : ℂ))) :
    graphDenote g = graphDenote g' := by
  -- Expose the underlying fields and identify the two `numInterior`s, after which
  -- the two graphs share the assignment type `Fin (m + n + N') → Fin 2` literally.
  obtain ⟨N, ph, ad, as, ai⟩ := g
  obtain ⟨N', ph', ad', as', ai'⟩ := g'
  simp only at hnum
  subst hnum
  -- `hadj`/`hphase` now relate the two field tuples over the *same* index type;
  -- the `Fin.cast` are casts along `rfl` (identity).
  simp only [interiorIndex, ZXGraph.totalVertices, Fin.cast_eq_self] at hadj hphase
  funext i j
  simp only [graphDenote, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hcompat : compatible ⟨N', ph, ad, as, ai⟩ i j b
      ↔ compatible ⟨N', ph', ad', as', ai'⟩ i j b := by
    simp only [compatible, ZXGraph.totalVertices]
  have hweight : assignWeight ⟨N', ph, ad, as, ai⟩ b = assignWeight ⟨N', ph', ad', as', ai'⟩ b := by
    simp only [assignWeight]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl (fun x _ => ?_)
      simp only [vertexWeight, ZXGraph.totalVertices]
      by_cases hx : x.val ≥ m + n
      · rw [dite_eq_left hx, dite_eq_left hx]
        have := hphase x hx
        rw [this]
      · rw [dite_eq_right hx, dite_eq_right hx]
    · refine Finset.prod_congr rfl (fun p _ => ?_)
      simp only [edgeFactor, hadj]
  rw [hweight]
  by_cases hc : compatible ⟨N', ph, ad, as, ai⟩ i j b
  · rw [ite_eq_left hc, ite_eq_left (hcompat.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcompat.mpr h))]

/-- Two graphs with the same `numInterior`, the same adjacency and equal interior
    phases have the same denotation. The special case of `graphDenote_congr_exp`
    where the phases agree on the nose rather than modulo `2π`. -/
lemma graphDenote_congr_shared (g g' : ZXGraph m n)
    (hnum : g'.numInterior = g.numInterior)
    (hadj : ∀ i j : Fin g.totalVertices, g.adj i j
      = g'.adj (Fin.cast (by simp only [ZXGraph.totalVertices, hnum]) i)
               (Fin.cast (by simp only [ZXGraph.totalVertices, hnum]) j))
    (hphase : ∀ v : Fin g.totalVertices, ∀ hv : g.isInterior v,
      (g.phase (interiorIndex g v hv) : ℝ)
        = g'.phase (Fin.cast hnum.symm (interiorIndex g v hv))) :
    graphDenote g = graphDenote g' :=
  graphDenote_congr_exp g g' hnum hadj (fun v hv => by rw [hphase v hv])

/-! ### The boundary-neighbour hypothesis (finding)

`ZXGraph.localComplement` toggles edges among *all* neighbours of `v`
(`complementEdgesIn (g.neighbours v)` — `neighbours` ranges over every vertex)
but compensates phases via `shiftNeighbourPhases`, which iterates only the
*interior* vertices (`Fin g.numInterior`) and so shifts the `+π/2` phase only on
*interior* neighbours of `v`. A boundary neighbour (an input/output wire, a
phase-`0` spider that cannot absorb a phase) therefore receives an edge toggle
but no compensating phase shift.

This is **not** a routing bug in `localComplement`: in graph-like ZX the local
complementation rule is sound precisely at interior vertices whose neighbours
are themselves interior Z-spiders that can absorb the `+π/2` compensation
(Duncan et al. 2020, §3). A vertex with a boundary neighbour falls outside the
rule's domain. We therefore add the hypothesis that every neighbour of `v` is
interior (`hnb`), matching the rule's actual domain rather than silently
"fixing" either side. -/

/-- All neighbours of `v` are interior vertices. The honest domain restriction
    for local-complementation soundness: a boundary neighbour (a phase-`0` wire)
    cannot absorb the `+π/2` phase-compensation that `localComplement` applies
    only to interior neighbours, so it lies outside the rule. -/
def allNeighboursInterior (g : ZXGraph m n) (v : Fin g.totalVertices) : Prop :=
  ∀ w : Fin g.totalVertices, g.adj v w = true → g.isInterior w

/-! ### Proved ingredients of the 𝔽₂ Gaussian-sum core

The following lemmas are the closed pieces of the local-complementation
reduction. They isolate (i) the Clifford phase value, (ii) the explicit
normal form of `localComplement` in the active (`numInterior ≥ 2`) branch, and
(iii) the two single-vertex `b v`-summation kernels that the full character sum
is assembled from. Only the assembly of these kernels across the *free*
neighbourhood bits — the quadratic 𝔽₂ Gauss sum interacting with the toggled
adjacency — remains as the single documented residual in
`localComplement_entry_uniform_scalar`. -/

/-- The Clifford phase `+π/2` exponentiates to `i`: `e^{i·(π/2)} = i`. This is the
    spider weight carried by the `+π/2` vertex `v` when its bit is `1`. -/
lemma exp_pi_div_two_eq_I :
    Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
  rw [show (Complex.I * ↑(Real.pi / 2)) = (↑(Real.pi / 2) : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- **Explicit normal form of `localComplement` in the active branch.**

    When `2 ≤ g.numInterior` (so the gating `numInterior ≤ 1` branch of
    `localComplement` is not taken), local complementation is the three-step
    structure update: complement the edges inside `N(v)`, shift `v`'s own phase by
    `-π/2`, then shift each interior neighbour's phase by `+π/2`. The self-phase
    index is `interiorIndex g v hv`, matching the theorem's `hph` hypothesis. -/
lemma localComplement_normalForm (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hnum : 2 ≤ g.numInterior) :
    g.localComplement v hv =
      ((g.complementEdgesIn (g.neighbours v)).shiftPhase
        (interiorIndex g v hv) (-(Real.pi / 2))).shiftNeighbourPhases v (Real.pi / 2) := by
  unfold ZXGraph.localComplement
  rw [ite_eq_right (by omega)]
  rfl

/-- **Single-vertex `b v`-kernel, Clifford (`+π/2`) side.**

    Summing the `+π/2` Z-spider weight of `v` (`1` when `b v = 0`, `i = e^{iπ/2}`
    when `b v = 1`) against the common `b v`-dependent factor `P · s^{b v}` over
    `b v ∈ Fin 2` collapses to `P · (1 + i·s)`. Here `s = (-1)^{∑_{w∈N(v)} b_w}`
    is the parity sign produced by the `k = |N(v)|` Hadamard edges incident to
    `v`, and `P = (1/√2)^k` is the boundary-independent edge-magnitude factor.
    This is the `g`-side inner sum. -/
lemma bv_kernel_clifford (s P : ℂ) :
    (∑ bv : Fin 2, (if bv = 1 then Complex.I else 1) * (P * s ^ (bv : ℕ)))
      = P * (1 + Complex.I * s) := by
  rw [Fin.sum_univ_two]; simp; ring

/-- **Single-vertex `b v`-kernel, shifted (`0`) side.**

    After local complementation, `v`'s phase is shifted to `0`, so its spider
    weight is `1` regardless of `b v`. The same `b v`-sum then collapses to
    `P · (1 + s)`. This is the `localComplement`-side inner sum; comparing it
    with `bv_kernel_clifford` over the free `N(v)`-bit assignments (with the
    toggled-edge quadratic sign and the `i^{|x|}` neighbour-phase shift) is
    exactly the residual 𝔽₂ Gauss sum. -/
lemma bv_kernel_zero (s P : ℂ) :
    (∑ bv : Fin 2, (1 : ℂ) * (P * s ^ (bv : ℕ))) = P * (1 + s) := by
  rw [Fin.sum_univ_two]; simp; ring

/-- **Parity collapse of the local-complementation phase-and-toggle factor.**

    For `x ∈ 𝔽₂^k` with weight `s = |x|`, the local-complementation side
    accumulates, on the free neighbourhood bits, the `+π/2` neighbour-phase
    factor `i^{|x|}` and the all-pairs edge-complement sign
    `(-1)^{C(|x|,2)} = (-1)^{|x|(|x|-1)/2}` (complementing *every* pair inside
    `N(v)` toggles exactly the `C(|x|,2)` pairs whose two endpoints both carry a
    `1`). Their product cycles `1, i, 1, i, …` in `s`, collapsing to the pure
    parity factor `(if |x| even then 1 else i)`.

    This is the algebraic lever that turns the toggled-edge quadratic factor plus
    the neighbour phase-shifts into a single parity sign, matching the structure
    of the `g`-side kernel output `(1 + i·s)` from `bv_kernel_clifford`. Proved by
    `s % 4` periodicity: both `i^s` and `(-1)^{s(s-1)/2}` are `4`-periodic in `s`
    and agree with the right-hand side on `s ∈ {0,1,2,3}`. -/
theorem iPow_mul_negOnePow_choose2 (s : ℕ) :
    (Complex.I) ^ s * (-1 : ℂ) ^ (s * (s - 1) / 2) =
      (if Even s then 1 else Complex.I) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    match s with
    | 0 => norm_num
    | 1 => norm_num
    | 2 => norm_num [pow_succ, Complex.I_sq]
    | 3 =>
      have h3 : (3 * (3 - 1) / 2) = 3 := by norm_num
      rw [h3, ite_eq_right (by decide : ¬ Even 3)]; simp [pow_succ]
    | (k+4) =>
      have hk := ih k (by omega)
      have hI : Complex.I ^ (k+4) = Complex.I ^ k := by
        rw [pow_add]; simp [pow_succ]
      have harg : (k+4) * ((k+4) - 1) / 2 = k * (k-1) / 2 + (4*k + 6) := by
        cases k with
        | zero => norm_num
        | succ j =>
          simp only [Nat.add_sub_cancel]
          have key : (j + 5) * (j + 4) = (j + 1) * j + 2*(4*(j+1)+6) := by ring
          rw [show (j+1+4) = j+5 from rfl, show (j+1+4-1) = j+4 by omega, key,
            Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      have hneg : (-1 : ℂ) ^ ((k+4) * ((k+4) - 1) / 2) = (-1:ℂ)^(k*(k-1)/2) := by
        rw [harg, pow_add, pow_add, pow_mul]; norm_num
      have heven : (if Even (k+4) then (1:ℂ) else Complex.I)
          = (if Even k then 1 else Complex.I) := by
        have h4 : Even (k+4) ↔ Even k := by simp [Nat.even_add, parity_simps]
        rw [if_congr h4 rfl rfl]
      rw [hI, hneg, heven]
      exact hk

/-! ### Edge-half infrastructure for `localComplementLC_preserves_clifford` -/

/-- Value of the Hadamard edge factor: `H(a,c) = (1/√2)·(-1)^(a·c)`. -/
lemma hadamardMatrix_apply (a c : Fin 2) :
    hadamardMatrix a c = (↑(1 / Real.sqrt 2) : ℂ) * (-1) ^ (a.val * c.val) := by
  fin_cases a <;> fin_cases c <;>
    simp [hadamardMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Every edge factor is nonzero (`H ≠ 0` and the `else` branch is `1`). -/
lemma edgeFactor_ne_zero (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : edgeFactor g b p ≠ 0 := by
  unfold edgeFactor
  split
  · rw [hadamardMatrix_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ (by norm_num))
  · exact one_ne_zero

/-- Adjacency normal form of `localComplementLC`: `v`-incident pairs are removed,
    `N(v)`-internal pairs are toggled, all others are unchanged. -/
lemma localComplementLC_adj (g : ZXGraph m n) (v i j : Fin g.totalVertices) :
    (g.localComplementLC v).adj i j =
      if i = v ∨ j = v then false
      else if i ∈ g.neighbours v ∧ j ∈ g.neighbours v ∧ i ≠ j then !g.adj i j
      else g.adj i j := by
  rfl

/-! ### Structural facts about `localComplementLC` (for the soundness reduction) -/

/-- `localComplementLC` preserves `numInterior`. -/
@[simp] lemma localComplementLC_numInterior (g : ZXGraph m n) (v : Fin g.totalVertices) :
    (g.localComplementLC v).numInterior = g.numInterior := rfl

/-- `localComplementLC` preserves `totalVertices`. -/
@[simp] lemma localComplementLC_totalVertices (g : ZXGraph m n) (v : Fin g.totalVertices) :
    (g.localComplementLC v).totalVertices = g.totalVertices := rfl

/-- The neighbour set is symmetric in the sense that `w ∈ N(v) ↔ g.adj v w`. -/
lemma mem_neighbours (g : ZXGraph m n) (v w : Fin g.totalVertices) :
    w ∈ g.neighbours v ↔ g.adj v w = true := by
  simp [ZXGraph.neighbours]

/-- `v ∉ N(v)`: there is no self-loop. -/
lemma not_self_mem_neighbours (g : ZXGraph m n) (v : Fin g.totalVertices) :
    v ∉ g.neighbours v := by
  rw [mem_neighbours]; simp [g.adj_irrefl]

/-- **Critical subtlety.** Since `v ∉ N(v)`, complementing the edges inside
    `N(v)` does not touch any `v`-incident edge: `(complementEdgesIn N).adj v w =
    g.adj v w`. -/
lemma complementEdgesIn_adj_v (g : ZXGraph m n) (v w : Fin g.totalVertices) :
    (g.complementEdgesIn (g.neighbours v)).adj v w = g.adj v w := by
  simp only [ZXGraph.complementEdgesIn]
  rw [ite_eq_right]
  rintro ⟨hv, _, _⟩
  exact not_self_mem_neighbours g v hv

/-- The phase of `localComplementLC g v` at interior index `i`: it equals
    `g.phase i`, shifted by `-(π/2)` exactly when `v` is `g`-adjacent to the
    interior vertex with index `i`. -/
lemma localComplementLC_phase (g : ZXGraph m n) (v : Fin g.totalVertices)
    (i : Fin g.numInterior) :
    (g.localComplementLC v).phase i =
      (if g.adj v ⟨m + n + i.val, by have := i.isLt; omega⟩
        then g.phase i + (-(Real.pi / 2)) else g.phase i) := by
  simp only [ZXGraph.localComplementLC, ZXGraph.localComplementShift, ZXGraph.isolateVertex,
    ZXGraph.shiftNeighbourPhases]
  rw [complementEdgesIn_adj_v]
  rfl

/-- Per-vertex spider weight after `localComplementLC`: an interior `g`-neighbour
    `w` of `v` picks up the factor `(-i)^{b w}` (the `-(π/2)` phase shift),
    everything else is unchanged. The `isInterior` guard makes this unconditional;
    under `hnb` it simplifies to `if g.adj v w`. -/
lemma vertexWeight_localComplementLC (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (w : Fin g.totalVertices) :
    vertexWeight (g.localComplementLC v) b w =
      (if g.adj v w = true ∧ g.isInterior w then (-Complex.I) ^ (b w).val else 1)
        * vertexWeight g b w := by
  simp only [vertexWeight, localComplementLC_numInterior]
  by_cases hw : w.val ≥ m + n
  · -- interior vertex
    rw [dite_eq_left hw, dite_eq_left hw]
    have hint : g.isInterior w := hw
    -- the interior index of w
    set wi : Fin g.numInterior := ⟨w.val - (m + n), by
      have := w.isLt; simp only [ZXGraph.totalVertices] at this; omega⟩ with hwi
    have hwival : wi.val = w.val - (m + n) := by rw [hwi]
    rw [localComplementLC_phase]
    have hadjeq : g.adj v ⟨m + n + wi.val, by have := wi.isLt; omega⟩ = g.adj v w := by
      congr 1
      apply Fin.ext
      simp only [hwival]
      omega
    rw [hadjeq]
    by_cases hadj : g.adj v w = true
    · simp only [hadj, hint, and_self, ite_true]
      by_cases hb : b w = 1
      · rw [ite_eq_left hb, ite_eq_left hb]
        have hbv : (b w).val = 1 := by rw [hb]; rfl
        rw [hbv, pow_one]
        rw [Complex.ofReal_add, mul_add, Complex.exp_add]
        rw [show (Complex.I * ↑(-(Real.pi / 2))) = -(Complex.I * ↑(Real.pi / 2)) by
          push_cast; ring]
        rw [Complex.exp_neg, exp_pi_div_two_eq_I]
        rw [mul_comm]
        congr 1
        rw [Complex.inv_def]
        simp [Complex.normSq]
      · rw [ite_eq_right hb, ite_eq_right hb]
        have hbv : (b w).val = 0 := by
          rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
          · rw [h]; rfl
          · exact absurd h hb
        rw [hbv, pow_zero, mul_one]
    · have hadjf : g.adj v w = false := by
        rcases Bool.eq_false_or_eq_true (g.adj v w) with h | h
        · exact absurd h hadj
        · exact h
      simp only [hadjf, Bool.false_eq_true, false_and, ite_false, one_mul]
  · -- boundary vertex
    rw [dite_eq_right hw, dite_eq_right hw]
    have hni : ¬ g.isInterior w := hw
    rw [ite_eq_right (fun h => hni h.2), one_mul]

/-- The number of interior `g`-neighbours of `v` set to `1` under `b`. This is the
    exponent of the `(-i)` factor accumulated by `localComplementLC`'s `-(π/2)`
    neighbour-phase shift. -/
def nbrCount (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℕ :=
  (Finset.univ.filter (fun w => g.adj v w = true ∧ g.isInterior w ∧ b w = 1)).card

/-- The full spider-weight product after `localComplementLC` factors as
    `(-i)^{nbrCount} · (g-side product)`. -/
lemma vertexProd_localComplementLC (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ w, vertexWeight (g.localComplementLC v) b w) =
      (-Complex.I) ^ (nbrCount g v b) * (∏ w, vertexWeight g b w) := by
  rw [show (∏ w, vertexWeight (g.localComplementLC v) b w)
      = ∏ w, ((if g.adj v w = true ∧ g.isInterior w then (-Complex.I) ^ (b w).val else 1)
          * vertexWeight g b w) from
        Finset.prod_congr rfl (fun w _ => vertexWeight_localComplementLC g v b w)]
  rw [Finset.prod_mul_distrib]
  congr 1
  -- the factor product collapses to (-i)^nbrCount
  rw [← Finset.prod_filter]
  rw [Finset.prod_pow_eq_pow_sum]
  rw [nbrCount]
  congr 1
  -- ∑_{w : adj ∧ int} (b w).val = card {w : adj ∧ int ∧ b w = 1}
  rw [Finset.card_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hP : g.adj v w = true ∧ g.isInterior w
  · rw [ite_eq_left hP]
    by_cases hb : b w = 1
    · rw [ite_eq_left ⟨hP.1, hP.2, hb⟩, hb]; rfl
    · have hbv : (b w).val = 0 := by
        rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
        · rw [h]; rfl
        · exact absurd h hb
      rw [hbv]; rw [ite_eq_right (by tauto)]
  · rw [ite_eq_right hP]; rw [ite_eq_right (by tauto)]

/-- `(-1)^k` is self-inverse in `ℂ`. -/
lemma inv_negOnePow (k : ℕ) : ((-1 : ℂ) ^ k)⁻¹ = (-1) ^ k := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow]; simp
  · rw [h.neg_one_pow]; simp

/-- A Hadamard-edge factor is nonzero. -/
lemma hadamard_ne_zero (a c : Fin 2) : hadamardMatrix a c ≠ 0 := by
  rw [hadamardMatrix_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (pow_ne_zero _ (by norm_num))

/-- The reciprocal of a Hadamard-edge factor: `1/H(a,c) = √2·(-1)^(a·c)`. -/
lemma one_div_hadamard (a c : Fin 2) :
    (1 : ℂ) / hadamardMatrix a c = (↑(Real.sqrt 2) : ℂ) * (-1) ^ (a.val * c.val) := by
  rw [hadamardMatrix_apply, one_div, mul_inv, inv_negOnePow]
  congr 1
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div, inv_inv]

/-- The per-pair edge ratio `edgeFactor (LC) / edgeFactor g`, well-defined since
    `edgeFactor g ≠ 0`. -/
def edgeRatio (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  edgeFactor (g.localComplementLC v) b p / edgeFactor g b p

/-- Normal form of the per-pair edge ratio, by case analysis on whether each side
    has an active Hadamard edge on `p` (`c_LC`/`c_g`). When both or neither side is
    active the ratio is `1`; when only `g` is active it is `√2·(-1)^…` (edge deleted);
    when only `LC` is active it is `(1/√2)·(-1)^…` (edge created). -/
lemma edgeRatio_eq (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeRatio g v b p =
      (if p.1.val < p.2.val ∧ (g.localComplementLC v).adj p.1 p.2 = true then
        (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (1 : ℂ)
          else (↑(1 / Real.sqrt 2) : ℂ) * (-1) ^ ((b p.1).val * (b p.2).val))
      else
        (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then
            (↑(Real.sqrt 2) : ℂ) * (-1) ^ ((b p.1).val * (b p.2).val)
          else 1)) := by
  rw [edgeRatio, edgeFactor, edgeFactor]
  by_cases hLC : p.1.val < p.2.val ∧ (g.localComplementLC v).adj p.1 p.2 = true
  · rw [ite_eq_left hLC, ite_eq_left hLC]
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
    · rw [ite_eq_left hg, ite_eq_left hg, div_self (hadamard_ne_zero _ _)]
    · rw [ite_eq_right hg, ite_eq_right hg, div_one, hadamardMatrix_apply]
  · rw [ite_eq_right hLC, ite_eq_right hLC]
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
    · rw [ite_eq_left hg, ite_eq_left hg, one_div_hadamard]
    · rw [ite_eq_right hg, ite_eq_right hg, div_one]

/-- The Hadamard-edge product after `localComplementLC` factors as
    `(∏ edgeRatio) · (g-side product)`. -/
lemma edgeProd_localComplementLC (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (g.localComplementLC v) b p) =
      (∏ p, edgeRatio g v b p) * (∏ p, edgeFactor g b p) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [edgeRatio, div_mul_cancel₀ _ (edgeFactor_ne_zero g b p)]

/-! ### The original `localComplement` is unsound — use `localComplementLC`

The claim `graphDenote (localComplement g v) = c · graphDenote g` is **not provable**:
that operation keeps `v` (its bit still summed) and shifts neighbours by `+π/2`, which
breaks the term-by-term match. Summing out `v` gives the `g`-side factor
`1 + i·(-1)^{cnt}` (`cnt = #{w ∈ N(v) : b_w = 1}`); the kept-`v`/`+π/2` side gives
`(1 + (-1)^{cnt})·i^{cnt}`, which **vanishes on odd `cnt`** while the `g`-side does not —
so no uniform `c` exists (consistent with `not_localComplement_preserves`). The earlier
`localComplement_entry_uniform_scalar` asserted exactly this false uniform scalar and was
deleted. The fix is `ZXGraph.localComplementLC`, matching the
Duncan–Kissinger–Perdrix–van de Wetering `(LC)` rule (isolate `v`; neighbours `−π/2`),
for which `graphDenote` is preserved **up to a nonzero `√2`-power scalar** (the
unit-modulus *phase* part being `1` by `lc_complex_pointwise`; the `√2`-magnitude comes
from the changed Hadamard-edge count) — see `localComplementLC_preserves_clifford` below. -/

/-- **The corrected local-complementation pointwise identity** (the same fact as
    `F2GaussSum.lc_pointwise`, reproved here via the in-file lever to avoid an import).
    For `t = #{w ∈ N(v) : b_w = 1}`,
    `(1 + i·(-1)^t) · (-1)^{C(t,2)} = (1 + i) · (-i)^t`.
    Summing out the `+π/2` vertex `v` gives the left factor on the `g`-side; isolating
    `v` (scalar `1 + i`) and shifting its neighbours by `−π/2` (factor `(-i)^t`), with the
    toggled-edge sign `(-1)^{C(t,2)}`, gives the right side — the unit-modulus *phase*
    factor of the local-complementation identity. (The overall `graphDenote` is preserved
    only up to a nonzero `√2`-power scalar from the changed Hadamard-edge count; this
    lemma is just the phase part.) Proof: the lever `iPow_mul_negOnePow_choose2` rewrites
    `(-1)^{C(t,2)}` as `[Even t ? 1 : i]·(-i)^t` (valid since `i^t·(-i)^t = 1`); the
    bracket absorbs the sign of `(-1)^t`. -/
theorem lc_complex_pointwise (t : ℕ) :
    (1 + Complex.I * (-1 : ℂ) ^ t) * (-1 : ℂ) ^ (t * (t - 1) / 2)
      = (1 + Complex.I) * (-Complex.I) ^ t := by
  have hII : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hinv : Complex.I ^ t * (-Complex.I) ^ t = 1 := by rw [← mul_pow, hII, one_pow]
  have hlever := iPow_mul_negOnePow_choose2 t
  have hsub : (-1 : ℂ) ^ (t * (t - 1) / 2)
      = (if Even t then 1 else Complex.I) * (-Complex.I) ^ t := by
    rw [← hlever]
    have hr : Complex.I ^ t * (-1 : ℂ) ^ (t * (t - 1) / 2) * (-Complex.I) ^ t
        = (-1 : ℂ) ^ (t * (t - 1) / 2) * (Complex.I ^ t * (-Complex.I) ^ t) := by ring
    rw [hr, hinv, mul_one]
  rw [hsub]
  by_cases h : Even t
  · rw [ite_eq_left h, h.neg_one_pow (α := ℂ)]; ring
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_one_pow (α := ℂ)]
    have he : (1 : ℂ) + Complex.I * (-1) = 1 - Complex.I := by ring
    have h2 : (1 - Complex.I) * Complex.I = 1 + Complex.I := by
      rw [sub_mul, one_mul, Complex.I_mul_I]; ring
    rw [he, ← mul_assoc, h2]

/-! ### Assembly helpers for `localComplementLC_preserves_clifford` -/

/-- The whole-assignment weight after `localComplementLC` factors as the spider
    product factor `(-i)^{nbrCount}`, the Hadamard-edge ratio product, and the
    `g`-side weight. -/
lemma assignWeight_localComplementLC (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight (g.localComplementLC v) b =
      (-Complex.I) ^ (nbrCount g v b) * (∏ p, edgeRatio g v b p) * assignWeight g b := by
  have hv := vertexProd_localComplementLC g v b
  have he := edgeProd_localComplementLC g v b
  rw [assignWeight, assignWeight]
  rw [hv]
  rw [show (∏ p : Fin (g.localComplementLC v).totalVertices ×
        Fin (g.localComplementLC v).totalVertices, edgeFactor (g.localComplementLC v) b p)
      = (∏ p, edgeRatio g v b p) * ∏ p, edgeFactor g b p from he]
  ring

/-- The `b`-independent magnitude of the per-pair edge ratio: `√2` on a pair the
    toggle deletes (active in `g`, not in `LC`), `1/√2` on a pair it creates, `1`
    otherwise. -/
def edgeMag (g : ZXGraph m n) (v : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  if p.1.val < p.2.val ∧ (g.localComplementLC v).adj p.1 p.2 = true then
    (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (1 : ℂ)
      else (↑(1 / Real.sqrt 2) : ℂ))
  else
    (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (↑(Real.sqrt 2) : ℂ) else 1)

/-- The per-pair sign exponent of the edge ratio: `(b p.1)·(b p.2)` on a pair the
    toggle changed (active in exactly one of `g`, `LC`), `0` otherwise. -/
def edgeExp (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℕ :=
  if (p.1.val < p.2.val ∧ (g.localComplementLC v).adj p.1 p.2 = true) ↔
      (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) then 0
  else (b p.1).val * (b p.2).val

/-- The per-pair edge ratio is the magnitude times the `(-1)`-sign. -/
lemma edgeRatio_eq_mag_mul (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeRatio g v b p = edgeMag g v p * (-1) ^ (edgeExp g v b p) := by
  rw [edgeRatio_eq, edgeMag, edgeExp]
  by_cases hLC : p.1.val < p.2.val ∧ (g.localComplementLC v).adj p.1 p.2 = true <;>
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
  · rw [ite_eq_left hLC, ite_eq_left hLC, ite_eq_left hg, ite_eq_left hg, ite_eq_left (by tauto)]; ring
  · rw [ite_eq_left hLC, ite_eq_right hg, ite_eq_left hLC, ite_eq_right hg, ite_eq_right (by tauto)]
  · rw [ite_eq_right hLC, ite_eq_left hg, ite_eq_right hLC, ite_eq_left hg, ite_eq_right (by tauto)]
  · rw [ite_eq_right hLC, ite_eq_right hg, ite_eq_right hLC, ite_eq_right hg, ite_eq_left (by tauto)]; ring

/-- The edge-ratio product splits into the `b`-independent magnitude product and
    a single `(-1)` raised to the summed exponents. -/
lemma edgeRatio_prod_split (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p, edgeRatio g v b p) =
      (∏ p, edgeMag g v p) * (-1) ^ (∑ p, edgeExp g v b p) := by
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ (edgeExp g v b) (-1 : ℂ),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ => edgeRatio_eq_mag_mul g v b p)

/-- Explicit form of the per-pair sign exponent: it is `(b p.1)·(b p.2)` exactly
    on the pairs the toggle changed — `v`-incident edges present in `g`, and
    `N(v)`-internal pairs (always changed, since `LC` flips them) — and `0`
    elsewhere. -/
lemma edgeExp_eq (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeExp g v b p =
      (if p.1.val < p.2.val ∧
          ((p.1 = v ∨ p.2 = v) ∧ g.adj p.1 p.2 = true ∨
            (p.1 ∈ g.neighbours v ∧ p.2 ∈ g.neighbours v ∧ p.1 ≠ p.2))
        then (b p.1).val * (b p.2).val else 0) := by
  rw [edgeExp]
  -- `v` is not its own neighbour: used to kill the N-branch when an endpoint is `v`.
  have hvnotN : v ∉ g.neighbours v := not_self_mem_neighbours g v
  by_cases hlt : p.1.val < p.2.val
  · by_cases hv : p.1 = v ∨ p.2 = v
    · -- `v`-incident pair: `LC` side is `false`.
      have hLCfalse : (g.localComplementLC v).adj p.1 p.2 = false := by
        rw [localComplementLC_adj, ite_eq_left hv]
      rw [hLCfalse]
      by_cases hgadj : g.adj p.1 p.2 = true
      · rw [ite_eq_right (by simp [hlt, hgadj]), ite_eq_left ⟨hlt, Or.inl ⟨hv, hgadj⟩⟩]
      · rw [ite_eq_left (by simp_all), ite_eq_right]
        rintro ⟨_, (⟨_, hg⟩ | ⟨h1, h2, _⟩)⟩
        · exact hgadj hg
        · rcases hv with hv | hv
          · exact hvnotN (hv ▸ h1)
          · exact hvnotN (hv ▸ h2)
    · by_cases hN : p.1 ∈ g.neighbours v ∧ p.2 ∈ g.neighbours v ∧ p.1 ≠ p.2
      · -- `N(v)`-internal pair: `LC` flips it, so it always changes.
        have hLCflip : (g.localComplementLC v).adj p.1 p.2 = !g.adj p.1 p.2 := by
          rw [localComplementLC_adj, ite_eq_right hv, ite_eq_left ⟨hN.1, hN.2.1, hN.2.2⟩]
        rw [hLCflip, ite_eq_right, ite_eq_left ⟨hlt, Or.inr hN⟩]
        cases hadj : g.adj p.1 p.2 <;> simp [hlt]
      · -- unchanged pair.
        have hLCsame : (g.localComplementLC v).adj p.1 p.2 = g.adj p.1 p.2 := by
          rw [localComplementLC_adj, ite_eq_right hv, ite_eq_right hN]
        rw [hLCsame, ite_eq_left (by tauto), ite_eq_right]
        rintro ⟨_, (⟨hvv, _⟩ | hNN)⟩
        · exact hv hvv
        · exact hN hNN
  · rw [ite_eq_left (by constructor <;> rintro ⟨h, _⟩ <;> exact absurd h hlt),
      ite_eq_right (fun h => hlt h.1)]

/-- Under `hnb` (all neighbours interior), `nbrCount` counts the `1`-bits among
    the neighbours of `v`. -/
lemma nbrCount_eq_filter (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    nbrCount g v b = ((g.neighbours v).filter (fun w => b w = 1)).card := by
  rw [nbrCount, ZXGraph.neighbours, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro w _
  constructor
  · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, hnb w h1, h3⟩

/-- A `Fin 2`-coordinate product is the `0/1` indicator that both bits are `1`. -/
lemma fin2_mul_val_eq_ite (a c : Fin 2) :
    (a.val * c.val : ℕ) = if a = 1 ∧ c = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases c <;> simp

/-- The number of unordered `1`-pairs inside a finset `S` is `C(S.card, 2)`.
    (Direct port of `F2GaussSum.card_one_pairs`, specialised to a `Finset`.) -/
lemma card_lt_pairs_in {N : ℕ} (S : Finset (Fin N)) :
    ((S.offDiag).filter (fun p => p.1 < p.2)).card = Nat.choose S.card 2 := by
  set L := (S.offDiag).filter (fun p => p.1 < p.2) with hL
  set G := (S.offDiag).filter (fun p => p.2 < p.1) with hG
  have hLG : G.card = L.card := by
    apply Finset.card_bij (fun p _ => Prod.swap p)
    · rintro ⟨a, c⟩ hp
      simp only [hG, hL, Finset.mem_filter, Finset.mem_offDiag] at *
      exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, hp.2⟩
    · rintro ⟨a, c⟩ _ ⟨d, e⟩ _ he
      have h := he
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨a, c⟩ hp
      refine ⟨Prod.swap (a, c), ?_, rfl⟩
      simp only [hG, hL, Finset.mem_filter, Finset.mem_offDiag] at *
      exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, hp.2⟩
  have hunion : S.offDiag = L ∪ G := by
    ext p
    simp only [hL, hG, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag]
    constructor
    · rintro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨⟨h1, h2, hne⟩, h⟩
      · exact Or.inr ⟨⟨h1, h2, hne⟩, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint L G := by
    rw [Finset.disjoint_left]
    intro p hpL hpG
    rw [hL, Finset.mem_filter] at hpL
    rw [hG, Finset.mem_filter] at hpG
    exact absurd hpG.2 (not_lt.mpr (le_of_lt hpL.2))
  have hcard : 2 * L.card = S.card * S.card - S.card := by
    have := Finset.offDiag_card S
    rw [hunion, Finset.card_union_of_disjoint hdisj, hLG] at this
    omega
  rw [Nat.choose_two_right]
  have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
    cases S.card with
    | zero => simp
    | succ k => rw [Nat.succ_sub_one]; ring_nf; omega
  omega

/-- The `N(v)`-internal contribution to the sign exponent: the sum of
    `(b p.1)·(b p.2)` over `<`-ordered pairs inside `N(v)` equals `C(cnt, 2)`. -/
lemma sum_edgeExp_internal (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
        p.1.val < p.2.val ∧ p.1 ∈ g.neighbours v ∧ p.2 ∈ g.neighbours v ∧ p.1 ≠ p.2),
        (b p.1).val * (b p.2).val)
      = Nat.choose (nbrCount g v b) 2 := by
  set S : Finset (Fin g.totalVertices) := (g.neighbours v).filter (fun w => b w = 1) with hS
  have hScard : S.card = nbrCount g v b := (nbrCount_eq_filter g v b hnb).symm
  -- Replace each summand by the `0/1` indicator that both bits are `1`.
  rw [Finset.sum_congr rfl (fun p _ => fin2_mul_val_eq_ite (b p.1) (b p.2))]
  rw [← Finset.sum_filter, Finset.filter_filter]
  rw [← Finset.card_eq_sum_ones]
  -- The doubly-filtered index set is exactly the `<`-ordered pairs of `S.offDiag`.
  rw [show (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
        (p.1.val < p.2.val ∧ p.1 ∈ g.neighbours v ∧ p.2 ∈ g.neighbours v ∧ p.1 ≠ p.2) ∧
          b p.1 = 1 ∧ b p.2 = 1))
      = (S.offDiag).filter (fun p => p.1 < p.2) from ?_]
  · rw [card_lt_pairs_in, hScard]
  · ext p
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag,
      Fin.lt_def]
    constructor
    · rintro ⟨⟨hlt, h1, h2, hne⟩, hb1, hb2⟩
      exact ⟨⟨⟨h1, hb1⟩, ⟨h2, hb2⟩, hne⟩, hlt⟩
    · rintro ⟨⟨⟨h1, hb1⟩, ⟨h2, hb2⟩, hne⟩, hlt⟩
      exact ⟨⟨hlt, h1, h2, hne⟩, hb1, hb2⟩

/-- The `v`-incident contribution to the sign exponent: the sum of `(b p.1)·(b p.2)`
    over `<`-ordered `v`-incident edges present in `g` equals `(b v)·cnt`. -/
lemma sum_edgeExp_vincident (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
        p.1.val < p.2.val ∧ (p.1 = v ∨ p.2 = v) ∧ g.adj p.1 p.2 = true),
        (b p.1).val * (b p.2).val)
      = (b v).val * nbrCount g v b := by
  -- First: `(b v) * cnt = ∑_{w ∈ N} (b v)·(b w)`.
  have hrhs : (b v).val * nbrCount g v b
      = ∑ w ∈ g.neighbours v, (b v).val * (b w).val := by
    rw [← Finset.mul_sum]
    congr 1
    rw [nbrCount_eq_filter g v b hnb, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h <;> rw [h] <;> simp
  rw [hrhs]
  -- Reindex `v`-incident pairs by their non-`v` endpoint `w ∈ N(v)`.
  refine Finset.sum_bij'
      (i := fun p _ => if p.1 = v then p.2 else p.1)
      (j := fun w _ => if v.val < w.val then (v, w) else (w, v))
      ?hi ?hj ?left ?right ?h
  case hi =>
    -- `i` maps into `N(v)`
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hvc, hadj⟩ := hp
    rw [mem_neighbours]
    rcases hvc with hac | hcv
    · simp only [hac, ite_true]; rw [hac] at hadj; exact hadj
    · have hav : a ≠ v := by rintro rfl; rw [hcv] at hlt; exact absurd hlt (lt_irrefl _)
      simp only [ite_eq_right hav]
      rw [hcv] at hadj; rw [g.adj_symm]; exact hadj
  case hj =>
    -- `j` maps into the `v`-incident filter
    intro w hw
    rw [mem_neighbours] at hw
    have hwv : w ≠ v := by rintro rfl; exact absurd hw (by simp [g.adj_irrefl])
    have hne : v.val ≠ w.val := fun h => hwv (Fin.ext h.symm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : v.val < w.val
    · rw [ite_eq_left hlt]
      exact ⟨hlt, Or.inl rfl, hw⟩
    · have hlt' : w.val < v.val := by omega
      rw [ite_eq_right hlt]
      exact ⟨hlt', Or.inr rfl, (g.adj_symm v w) ▸ hw⟩
  case left =>
    -- left inverse: pair → endpoint → pair
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hvc, _⟩ := hp
    rcases hvc with hac | hcv
    · subst a
      simp only [ite_true, ite_eq_left hlt]
    · subst c
      have hav : a ≠ v := by rintro rfl; exact absurd hlt (lt_irrefl _)
      simp only [ite_eq_right hav, ite_eq_right (show ¬ v.val < a.val by omega)]
  case right =>
    -- right inverse: endpoint → pair → endpoint
    intro w hw
    rw [mem_neighbours] at hw
    have hwv : w ≠ v := by rintro rfl; exact absurd hw (by simp [g.adj_irrefl])
    by_cases hlt : v.val < w.val
    · simp only [ite_eq_left hlt, ite_true]
    · simp only [ite_eq_right hlt, ite_eq_right (show ¬ (w = v) from fun h => hwv h)]
  case h =>
    -- the summand matches
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hvc, _⟩ := hp
    rcases hvc with hac | hcv
    · subst a; simp
    · subst c
      have hav : a ≠ v := by rintro rfl; exact absurd hlt (lt_irrefl _)
      simp only [ite_eq_right hav]; ring

/-- **The 𝔽₂ Gauss-sum identity.** The summed sign exponent of the edge ratios
    equals `(b v)·cnt + C(cnt, 2)` — the `v`-incident contribution plus the
    `N(v)`-internal contribution. -/
lemma sum_edgeExp_eq (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (∑ p, edgeExp g v b p)
      = (b v).val * nbrCount g v b + Nat.choose (nbrCount g v b) 2 := by
  -- Rewrite each exponent into its explicit indicator form and drop the `0`s.
  rw [Finset.sum_congr rfl (fun p _ => edgeExp_eq g v b p), ← Finset.sum_filter]
  -- Split the changed-pair filter into `v`-incident ⊔ `N(v)`-internal.
  rw [show (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
        p.1.val < p.2.val ∧
          ((p.1 = v ∨ p.2 = v) ∧ g.adj p.1 p.2 = true ∨
            (p.1 ∈ g.neighbours v ∧ p.2 ∈ g.neighbours v ∧ p.1 ≠ p.2))))
      = (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
            p.1.val < p.2.val ∧ (p.1 = v ∨ p.2 = v) ∧ g.adj p.1 p.2 = true))
        ∪ (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
            p.1.val < p.2.val ∧ p.1 ∈ g.neighbours v ∧ p.2 ∈ g.neighbours v ∧ p.1 ≠ p.2))
      from ?_]
  · rw [Finset.sum_union ?_, sum_edgeExp_vincident g v b hnb,
      sum_edgeExp_internal g v b hnb]
    -- the two index sets are disjoint
    rw [Finset.disjoint_left]
    rintro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨_, hvc, _⟩ := hp1
    obtain ⟨_, hp21, hp22, _⟩ := hp2
    rw [mem_neighbours] at hp21 hp22
    rcases hvc with hv1 | hv2
    · rw [hv1] at hp21; exact absurd hp21 (by simp [g.adj_irrefl])
    · rw [hv2] at hp22; exact absurd hp22 (by simp [g.adj_irrefl])
  · rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro p _
    constructor
    · rintro ⟨hlt, h⟩; rcases h with h | h
      · exact Or.inl ⟨hlt, h⟩
      · exact Or.inr ⟨hlt, h⟩
    · rintro (⟨hlt, h⟩ | ⟨hlt, h⟩)
      · exact ⟨hlt, Or.inl h⟩
      · exact ⟨hlt, Or.inr h⟩

/-- Every per-pair edge magnitude is nonzero. -/
lemma edgeMag_ne_zero (g : ZXGraph m n) (v : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) : edgeMag g v p ≠ 0 := by
  rw [edgeMag]
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  split <;> split <;>
    simp only [ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero, one_ne_zero,
      not_false_eq_true, h2]

/-- The edge-magnitude constant `c = ∏ edgeMag` is nonzero. -/
lemma edgeMag_prod_ne_zero (g : ZXGraph m n) (v : Fin g.totalVertices) :
    (∏ p, edgeMag g v p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => edgeMag_ne_zero g v p)

/-- **The closed form of the edge-ratio product.** It equals the `b`-independent
    magnitude constant `c` times the `(-1)`-sign `(-1)^{(b v)·cnt + C(cnt, 2)}`. -/
lemma edgeRatio_prod_value (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (∏ p, edgeRatio g v b p) =
      (∏ p, edgeMag g v p) *
        (-1) ^ ((b v).val * nbrCount g v b + Nat.choose (nbrCount g v b) 2) := by
  rw [edgeRatio_prod_split, sum_edgeExp_eq g v b hnb]

/-- `vertexWeight` depends only on the bit at that vertex. -/
lemma vertexWeight_congr (g : ZXGraph m n) (b1 b2 : Fin g.totalVertices → Fin 2)
    (w : Fin g.totalVertices) (h : b1 w = b2 w) :
    vertexWeight g b1 w = vertexWeight g b2 w := by simp only [vertexWeight, h]

/-- `edgeFactor` depends only on the bits at the two endpoints. -/
lemma edgeFactor_congr (g : ZXGraph m n) (b1 b2 : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices)
    (h1 : b1 p.1 = b2 p.1) (h2 : b1 p.2 = b2 p.2) :
    edgeFactor g b1 p = edgeFactor g b2 p := by simp only [edgeFactor, h1, h2]

/-- The Clifford `+π/2` vertex weight of `v` is `i` when its bit is `1`. -/
lemma vertexWeight_v_one (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = Real.pi / 2)
    (b : Fin g.totalVertices → Fin 2) :
    vertexWeight g (Function.update b v 1) v = Complex.I := by
  have hge : v.val ≥ m + n := hv
  have hlt : v.val - (m + n) < g.numInterior := by
    have := v.isLt; simp only [ZXGraph.totalVertices] at this; omega
  simp only [vertexWeight, Function.update_self, dite_eq_left hge, ite_true]
  rw [show g.phase ⟨v.val - (m + n), hlt⟩
      = g.phase (interiorIndex g v hv) from rfl, hph, exp_pi_div_two_eq_I]

/-- The vertex weight of `v` is `1` when its bit is `0`. -/
lemma vertexWeight_v_zero (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (b : Fin g.totalVertices → Fin 2) :
    vertexWeight g (Function.update b v 0) v = 1 := by
  have hge : v.val ≥ m + n := hv
  simp only [vertexWeight, Function.update_self, dite_eq_left hge]
  rw [ite_eq_right (by decide)]

/-- The spider-weight product, splitting off the factor at `v`: the remaining
    product over `univ.erase v` is `b v`-independent. -/
lemma vertexProd_split (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (bv : Fin 2) :
    (∏ w, vertexWeight g (Function.update b v bv) w) =
      vertexWeight g (Function.update b v bv) v *
        ∏ w ∈ Finset.univ.erase v, vertexWeight g b w := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  congr 1
  refine Finset.prod_congr rfl (fun w hw => ?_)
  rw [Finset.mem_erase] at hw
  exact vertexWeight_congr g _ _ w (Function.update_of_ne hw.1 _ _)

/-- Toggling `v`'s bit from `0` to `1` multiplies the spider-weight product by
    `i` (the `+π/2` phase). -/
lemma vertexProd_update_ratio (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = Real.pi / 2)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ w, vertexWeight g (Function.update b v 1) w) =
      Complex.I * ∏ w, vertexWeight g (Function.update b v 0) w := by
  rw [vertexProd_split g v b 1, vertexProd_split g v b 0,
    vertexWeight_v_one g v hv hph, vertexWeight_v_zero g v hv]
  ring

/-- The per-pair exponent for the `v`-bit toggle on the edge product: the bit at
    the non-`v` endpoint on `v`-incident active pairs, `0` elsewhere. -/
def edgeUpdExp (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℕ :=
  if p.1.val < p.2.val ∧ (p.1 = v ∨ p.2 = v) ∧ g.adj p.1 p.2 = true then
    (if p.1 = v then (b p.2).val else (b p.1).val) else 0

/-- The per-pair edge-factor ratio for toggling `v`'s bit `0 → 1` is
    `(-1)^{edgeUpdExp}`. -/
lemma edgeFactor_update_ratio_eq (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeFactor g (Function.update b v 1) p =
      (-1) ^ (edgeUpdExp g v b p) * edgeFactor g (Function.update b v 0) p := by
  rw [edgeUpdExp, edgeFactor, edgeFactor]
  by_cases hact : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
  · rw [ite_eq_left hact, ite_eq_left hact]
    by_cases hvinc : p.1 = v ∨ p.2 = v
    · rw [ite_eq_left ⟨hact.1, hvinc, hact.2⟩]
      rcases hvinc with hv1 | hv2
      · -- p.1 = v: factor H(1, b p.2) vs H(0, b p.2)
        rw [ite_eq_left hv1]
        have hne : p.2 ≠ v := by
          rintro rfl; rw [hv1] at hact; exact absurd hact.1 (lt_irrefl _)
        rw [hv1, Function.update_self, Function.update_self,
          Function.update_of_ne hne, Function.update_of_ne hne,
          hadamardMatrix_apply, hadamardMatrix_apply]
        simp only [Fin.val_one, Fin.val_zero, one_mul, zero_mul, pow_zero, mul_one]
        ring
      · -- p.2 = v: factor H(b p.1, 1) vs H(b p.1, 0)
        have hne : p.1 ≠ v := by
          rintro rfl; rw [hv2] at hact; exact absurd hact.1 (lt_irrefl _)
        rw [ite_eq_right hne, hv2, Function.update_self, Function.update_self,
          Function.update_of_ne hne, Function.update_of_ne hne,
          hadamardMatrix_apply, hadamardMatrix_apply]
        simp only [Fin.val_one, Fin.val_zero, mul_one, mul_zero, pow_zero, mul_one]
        ring
    · -- not v-incident: bits at both endpoints unchanged
      rw [ite_eq_right (by tauto), pow_zero, one_mul]
      rw [Function.update_of_ne (by rintro rfl; exact hvinc (Or.inl rfl)),
        Function.update_of_ne (by rintro rfl; exact hvinc (Or.inr rfl)),
        Function.update_of_ne (by rintro rfl; exact hvinc (Or.inl rfl)),
        Function.update_of_ne (by rintro rfl; exact hvinc (Or.inr rfl))]
  · rw [ite_eq_right hact, ite_eq_right hact, ite_eq_right (by tauto), pow_zero, one_mul]

/-- The summed `v`-bit-toggle edge exponent equals `cnt`. -/
lemma sum_edgeUpdExp (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (∑ p, edgeUpdExp g v b p) = nbrCount g v b := by
  simp only [edgeUpdExp]
  rw [← Finset.sum_filter]
  -- bijection with `N(v)`, value `b(other endpoint)`.
  have hrhs : nbrCount g v b = ∑ w ∈ g.neighbours v, (b w).val := by
    rw [nbrCount_eq_filter g v b hnb, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h <;> rw [h] <;> simp
  rw [hrhs]
  refine Finset.sum_bij'
      (i := fun p _ => if p.1 = v then p.2 else p.1)
      (j := fun w _ => if v.val < w.val then (v, w) else (w, v))
      ?hi ?hj ?left ?right ?h
  case hi =>
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hvc, hadj⟩ := hp
    rw [mem_neighbours]
    rcases hvc with hac | hcv
    · simp only [hac, ite_true]; rw [hac] at hadj; exact hadj
    · have hav : a ≠ v := by rintro rfl; rw [hcv] at hlt; exact absurd hlt (lt_irrefl _)
      simp only [ite_eq_right hav]; rw [hcv] at hadj; rw [g.adj_symm]; exact hadj
  case hj =>
    intro w hw
    rw [mem_neighbours] at hw
    have hwv : w ≠ v := by rintro rfl; exact absurd hw (by simp [g.adj_irrefl])
    have hne : v.val ≠ w.val := fun h => hwv (Fin.ext h.symm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : v.val < w.val
    · rw [ite_eq_left hlt]; exact ⟨hlt, Or.inl rfl, hw⟩
    · have hlt' : w.val < v.val := by omega
      rw [ite_eq_right hlt]; exact ⟨hlt', Or.inr rfl, (g.adj_symm v w) ▸ hw⟩
  case left =>
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hvc, _⟩ := hp
    rcases hvc with hac | hcv
    · subst a; simp only [ite_true, ite_eq_left hlt]
    · subst c
      have hav : a ≠ v := by rintro rfl; exact absurd hlt (lt_irrefl _)
      simp only [ite_eq_right hav, ite_eq_right (show ¬ v.val < a.val by omega)]
  case right =>
    intro w hw
    rw [mem_neighbours] at hw
    have hwv : w ≠ v := by rintro rfl; exact absurd hw (by simp [g.adj_irrefl])
    by_cases hlt : v.val < w.val
    · simp only [ite_eq_left hlt, ite_true]
    · simp only [ite_eq_right hlt, ite_eq_right (show ¬ (w = v) from fun h => hwv h)]
  case h =>
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hvc, _⟩ := hp
    rcases hvc with hac | hcv
    · subst a; simp
    · subst c
      have hav : a ≠ v := by rintro rfl; exact absurd hlt (lt_irrefl _)
      simp only [ite_eq_right hav]

/-- Toggling `v`'s bit `0 → 1` multiplies the edge-factor product by `(-1)^cnt`. -/
lemma edgeProd_update_ratio (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (∏ p, edgeFactor g (Function.update b v 1) p) =
      (-1) ^ (nbrCount g v b) * ∏ p, edgeFactor g (Function.update b v 0) p := by
  rw [← sum_edgeUpdExp g v b hnb,
    ← Finset.prod_pow_eq_pow_sum Finset.univ (edgeUpdExp g v b) (-1 : ℂ),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ => edgeFactor_update_ratio_eq g v b p)

/-- **The `b v`-toggle factorisation of `assignWeight g`.** Under the Clifford
    hypothesis, flipping `v`'s bit from `0` to `1` multiplies `assignWeight g` by
    `i·(-1)^cnt`. -/
lemma assignWeight_update_ratio (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = Real.pi / 2)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    assignWeight g (Function.update b v 1) =
      Complex.I * (-1) ^ (nbrCount g v b) * assignWeight g (Function.update b v 0) := by
  rw [assignWeight, assignWeight, vertexProd_update_ratio g v hv hph b,
    edgeProd_update_ratio g v b hnb]
  ring

/-- `nbrCount` is invariant under updating `v`'s own bit (`v ∉ N(v)`). -/
lemma nbrCount_update (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (bv : Fin 2) :
    nbrCount g v (Function.update b v bv) = nbrCount g v b := by
  rw [nbrCount, nbrCount]
  congr 1
  apply Finset.filter_congr
  intro w _
  by_cases hwv : w = v
  · subst hwv; simp [g.adj_irrefl]
  · have : Function.update b v bv w = b w := Function.update_of_ne hwv _ _
    rw [this]

/-- **The `b v`-fiber collapse.** Summing over `v`'s bit, the local-complementation
    scalar `(-i)^cnt·(-1)^{C(cnt,2)}` weighted by the toggle sign `(-1)^{bv·cnt}`
    reproduces the un-weighted `g`-side fiber sum. -/
lemma fiber_collapse (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = Real.pi / 2)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    (-Complex.I) ^ (nbrCount g v b) *
        (-1) ^ (Nat.choose (nbrCount g v b) 2) *
        (∑ bv : Fin 2, (-1) ^ ((bv : ℕ) * nbrCount g v b) *
          assignWeight g (Function.update b v bv))
      = ∑ bv : Fin 2, assignWeight g (Function.update b v bv) := by
  set cnt := nbrCount g v b with hcnt
  set A := assignWeight g (Function.update b v 0) with hA
  have h1 : assignWeight g (Function.update b v 1) = Complex.I * (-1) ^ cnt * A :=
    assignWeight_update_ratio g v hv hph b hnb
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero, h1, ← hA]
  -- LHS = (-i)^cnt·(-1)^{C}·(A + (-1)^cnt·(i·(-1)^cnt·A)),  RHS = A + i·(-1)^cnt·A
  have hsq : ((-1 : ℂ) ^ cnt) * ((-1) ^ cnt) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hlc := lc_complex_pointwise cnt
  -- bring both sides to the kernel form `1 + i·(-1)^cnt`
  have hcsq : ((-1 : ℂ) ^ (cnt * (cnt - 1) / 2)) * ((-1) ^ (cnt * (cnt - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hkernel : (1 + Complex.I * (-1 : ℂ) ^ cnt)
      = (-Complex.I) ^ cnt * (-1 : ℂ) ^ (cnt * (cnt - 1) / 2) * (1 + Complex.I) := by
    have := congrArg (· * (-1 : ℂ) ^ (cnt * (cnt - 1) / 2)) hlc
    rw [mul_assoc, hcsq, mul_one] at this
    rw [this]; ring
  calc (-Complex.I) ^ cnt * (-1) ^ (Nat.choose cnt 2) *
        (A + (-1) ^ cnt * (Complex.I * (-1) ^ cnt * A))
      = (-Complex.I) ^ cnt * (-1) ^ (cnt * (cnt - 1) / 2) * (1 + Complex.I) * A := by
        rw [Nat.choose_two_right]
        have : (-1 : ℂ) ^ cnt * (Complex.I * (-1) ^ cnt * A) = Complex.I * A := by
          rw [show (-1 : ℂ) ^ cnt * (Complex.I * (-1) ^ cnt * A)
            = (((-1 : ℂ) ^ cnt) * ((-1) ^ cnt)) * (Complex.I * A) by ring, hsq, one_mul]
        rw [this]; ring
    _ = (1 + Complex.I * (-1) ^ cnt) * A := by rw [hkernel]
    _ = A + Complex.I * (-1) ^ cnt * A := by ring

/-- `compatible` is identical for `g` and `localComplementLC g v` (same boundary,
    same `m, n, totalVertices`). -/
lemma compatible_localComplementLC (g : ZXGraph m n) (v : Fin g.totalVertices)
    (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) (b : Fin g.totalVertices → Fin 2) :
    compatible (g.localComplementLC v) i j b = compatible g i j b := rfl

/-- `compatible` is invariant under updating the interior vertex `v`'s bit. -/
lemma compatible_update (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (i : Fin (2 ^ n)) (j : Fin (2 ^ m))
    (b : Fin g.totalVertices → Fin 2) (bv : Fin 2) :
    compatible g i j (Function.update b v bv) ↔ compatible g i j b := by
  have hge : v.val ≥ m + n := hv
  have hbd1 : ∀ (k : Fin m) (hk : (k.val : ℕ) < g.totalVertices),
      (⟨k.val, hk⟩ : Fin g.totalVertices) ≠ v := by
    intro k hk h; have := k.isLt; rw [Fin.ext_iff] at h; simp only at h; omega
  have hbd2 : ∀ (k : Fin n) (hk : (m + k.val : ℕ) < g.totalVertices),
      (⟨m + k.val, hk⟩ : Fin g.totalVertices) ≠ v := by
    intro k hk h; have := k.isLt; rw [Fin.ext_iff] at h; simp only at h; omega
  unfold compatible
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (Function.update_of_ne (hbd1 k _) _ _).symm.trans (h1 k),
      fun k => (Function.update_of_ne (hbd2 k _) _ _).symm.trans (h2 k)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (Function.update_of_ne (hbd1 k _) _ _).trans (h1 k),
      fun k => (Function.update_of_ne (hbd2 k _) _ _).trans (h2 k)⟩

/-- Splitting an assignment at `v`: the inverse of `piSplitAt` at `(bv, b')` is the
    `(0, b')` assignment with `v`'s bit updated to `bv`. -/
lemma piSplitAt_symm_update (g : ZXGraph m n) (v : Fin g.totalVertices) (bv : Fin 2)
    (b' : {w // w ≠ v} → Fin 2) :
    (Equiv.piSplitAt v (fun _ => Fin 2)).symm (bv, b')
      = Function.update ((Equiv.piSplitAt v (fun _ => Fin 2)).symm (0, b')) v bv := by
  ext w
  by_cases hwv : w = v
  · subst hwv; simp [Equiv.piSplitAt_symm_apply]
  · rw [Function.update_of_ne hwv]
    simp only [Equiv.piSplitAt_symm_apply, dite_eq_right hwv]

/-- The entry-wise sum identity: each `graphDenote` entry of `localComplementLC g v`
    is `c` times the corresponding entry of `graphDenote g`, with `c = ∏ edgeMag`. -/
lemma graphDenote_localComplementLC_entry (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = Real.pi / 2)
    (hnb : allNeighboursInterior g v) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    graphDenote (g.localComplementLC v) i j
      = (∏ p, edgeMag g v p) * graphDenote g i j := by
  simp only [graphDenote, Matrix.of_apply]
  -- rewrite the `localComplementLC` summand
  have hsummand : ∀ b : Fin g.totalVertices → Fin 2,
      (if compatible (g.localComplementLC v) i j b then (1 : ℂ) else 0) *
          assignWeight (g.localComplementLC v) b
        = (if compatible g i j b then (1 : ℂ) else 0) *
            ((-Complex.I) ^ (nbrCount g v b) *
              ((∏ p, edgeMag g v p) *
                (-1) ^ ((b v).val * nbrCount g v b + Nat.choose (nbrCount g v b) 2)) *
              assignWeight g b) := by
    intro b
    rw [assignWeight_localComplementLC, edgeRatio_prod_value g v b hnb]
    congr 1
  refine Eq.trans (Finset.sum_congr rfl (fun b _ => hsummand b)) ?_
  rw [Finset.mul_sum]
  -- reindex BOTH sums by `v`'s bit
  set e := Equiv.piSplitAt v (fun _ : Fin g.totalVertices => Fin 2) with he
  refine Eq.trans (Equiv.sum_comp e.symm
      (fun b => (if compatible g i j b then (1 : ℂ) else 0) *
        ((-Complex.I) ^ (nbrCount g v b) *
          ((∏ p, edgeMag g v p) *
            (-1) ^ ((b v).val * nbrCount g v b + Nat.choose (nbrCount g v b) 2)) *
          assignWeight g b))).symm ?_
  refine Eq.trans ?_ (Equiv.sum_comp e.symm
      (fun b => (∏ p, edgeMag g v p) *
        ((if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b' _ => ?_)
  -- For fixed off-`v` assignment `b'`, work in the `v`-bit fiber.
  set base := e.symm (0, b') with hbase
  have hbasev : base v = 0 := by rw [hbase, he]; simp [Equiv.piSplitAt_symm_apply]
  -- rewrite each `e.symm (bv, b')` as `update base v bv`
  have hreindex : ∀ bv : Fin 2, e.symm (bv, b') = Function.update base v bv := by
    intro bv; rw [hbase, he]; exact piSplitAt_symm_update g v bv b'
  simp only [hreindex]
  -- `cnt` and `compatible` are `v`-bit-independent.
  have hcnt : ∀ bv : Fin 2, nbrCount g v (Function.update base v bv) = nbrCount g v base :=
    fun bv => nbrCount_update g v base bv
  have hcompat : ∀ bv : Fin 2,
      (if compatible g i j (Function.update base v bv) then (1 : ℂ) else 0)
        = (if compatible g i j base then (1 : ℂ) else 0) := by
    intro bv; by_cases h : compatible g i j base
    · rw [ite_eq_left ((compatible_update g v hv i j base bv).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h ((compatible_update g v hv i j base bv).mp hh)), ite_eq_right h]
  simp only [hcnt, hcompat, Function.update_self]
  -- pull the `b'`-independent factors out and apply `fiber_collapse`.
  rw [show (∑ x : Fin 2, (∏ p, edgeMag g v p) *
        ((if compatible g i j base then (1 : ℂ) else 0) *
          assignWeight g (Function.update base v x)))
      = (if compatible g i j base then (1 : ℂ) else 0) * ((∏ p, edgeMag g v p) *
          ∑ x : Fin 2, assignWeight g (Function.update base v x)) by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_); ring]
  rw [show (∑ x : Fin 2, (if compatible g i j base then (1 : ℂ) else 0) *
        ((-Complex.I) ^ nbrCount g v base *
          ((∏ p, edgeMag g v p) *
            (-1) ^ ((x : ℕ) * nbrCount g v base + Nat.choose (nbrCount g v base) 2)) *
          assignWeight g (Function.update base v x)))
      = (if compatible g i j base then (1 : ℂ) else 0) * (∏ p, edgeMag g v p) *
          ((-Complex.I) ^ nbrCount g v base *
            (-1) ^ Nat.choose (nbrCount g v base) 2 *
            ∑ x : Fin 2, (-1) ^ ((x : ℕ) * nbrCount g v base) *
              assignWeight g (Function.update base v x)) by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [pow_add]; ring]
  rw [fiber_collapse g v hv hph base hnb]
  ring

/-- **Clifford-case local-complementation soundness (GOAL a2) — corrected operation.**

    For the sound operation `localComplementLC` (isolate `v`; neighbours `−π/2`) at an
    interior vertex `v` of Clifford phase `+π/2` whose neighbours are all interior
    (`hnb` — boundary neighbours cannot absorb the `−π/2` shift, so lie outside the
    `(LC)` rule), the faithful `graphDenote` is preserved **up to a nonzero global scalar**
    (`GraphEquiv`):  `graphDenote (localComplementLC g v) = c • graphDenote g`, `c ≠ 0`.
    The scalar is `c = (√2)^{|N(v)| + 2|A| − C(|N(v)|,2)}` (`|A|` = number of present
    `N(v)`-internal Hadamard edges of `g`) — a graph constant from the **changed
    Hadamard-edge count**: isolating `v` deletes its `|N(v)|` incident edges and toggling
    the `N(v)`-internal edges changes their count, and each Hadamard edge carries a
    `1/√2`. The unit-modulus *phase* part of the identity is `1` (`lc_complex_pointwise`),
    but the `√2`-magnitude is not `1` — e.g. for a single interior neighbour, `c = √2`.

    Unlike the deleted `localComplement_entry_uniform_scalar` (false for the unsound
    `localComplement`), this is **true**: the unconditional version remains false
    (`not_localComplement_preserves`), and `hph`+`hnb` cut out exactly the `(LC)`-rule
    domain. Up-to-scalar `GraphEquiv` is the correct ZX notion — the literature `(LC)`
    rule preserves diagrams up to a nonzero scalar, never exactly.

    **Reduction.** Entrywise, the boundary pinning `compatible` is identical for `g` and
    `localComplementLC g v` (same `m, n, totalVertices`, boundary untouched). Re-index each
    `b : Fin totalVertices → Fin 2` by `v`'s bit (`Equiv.piSplitAt v`) and split
    `assignWeight` into the `b v`-dependent part (`v`'s `+π/2` spider weight via
    `exp_pi_div_two_eq_I`, and its `|N(v)|` incident Hadamard edges) and the
    `b v`-independent rest. Summing `b v ∈ Fin 2` gives the `g`-side factor
    `1 + i·(-1)^{cnt}` (`bv_kernel_clifford`); the `localComplementLC` side carries the
    isolated-`v` scalar `1 + i`, the toggled-edge sign `(-1)^{C(cnt,2)}`, the `−π/2`
    neighbour factor `(-i)^{cnt}`, and the `b'`-independent `√2`-power above. The
    unit-modulus parts coincide by `lc_complex_pointwise cnt`, leaving the `b'`-independent
    scalar `c`; so the sums agree up to `c`. The remaining work is the mechanical
    `Finset.prod` split tracking the `√2`-powers. -/
theorem localComplementLC_preserves_clifford
    (g : ZXGraph m n) (v : Fin g.totalVertices) (hv : g.isInterior v)
    (hph : g.phase (interiorIndex g v hv) = Real.pi / 2)
    (hnb : allNeighboursInterior g v) :
    GraphEquiv (graphDenote (g.localComplementLC v)) (graphDenote g) := by
  refine ⟨∏ p, edgeMag g v p, edgeMag_prod_ne_zero g v, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact graphDenote_localComplementLC_entry g v hv hph hnb i j

/-! ## `-π/2` local-complementation soundness by conjugation symmetry

The `-π/2` corrected operation `localComplementLCneg` is sound at an interior
Clifford vertex of phase `-π/2` whenever the `+π/2` operation
`localComplementLC` is sound at phase `+π/2`. The bridge is **complex
conjugation**: negating every interior phase conjugates `graphDenote` (the
Hadamard-edge factors are real, and `exp(I·(-α)) = conj (exp(I·α))`), and
`ZXGraph.negPhases` turns `localComplementLCneg` into `localComplementLC` on the
conjugated graph. So the `-π/2` result is obtained from
`localComplementLC_preserves_clifford` for free, with scalar `conj c`. -/

/-- Negating an interior vertex's phase conjugates its spider weight; boundary
    weights are the real constant `1`, hence self-conjugate. -/
lemma vertexWeight_negPhases (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (w : Fin g.totalVertices) :
    vertexWeight (ZXGraph.negPhases g) b w = (starRingEnd ℂ) (vertexWeight g b w) := by
  simp only [vertexWeight, ZXGraph.negPhases]
  by_cases hw : w.val ≥ m + n
  · rw [dite_eq_left hw, dite_eq_left hw]
    by_cases hb : b w = 1
    · rw [ite_eq_left hb, ite_eq_left hb, Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
      congr 1
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, map_one]
  · rw [dite_eq_right hw, dite_eq_right hw, map_one]

/-- Each Hadamard-edge factor is real (`H(a,c) = ±1/√2`), hence self-conjugate. -/
lemma conj_edgeFactor (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    (starRingEnd ℂ) (edgeFactor g b p) = edgeFactor g b p := by
  unfold edgeFactor
  split
  · rw [hadamardMatrix_apply, map_mul, Complex.conj_ofReal]
    congr 1
    rw [map_pow, map_neg, map_one]
  · exact map_one _

/-- `ZXGraph.negPhases` conjugates the full assignment weight: spider weights conjugate
    (`vertexWeight_negPhases`), edge factors are real (`conj_edgeFactor`), and
    `conj` is a ring hom distributing over the product. -/
lemma assignWeight_negPhases (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2) :
    assignWeight (ZXGraph.negPhases g) b = (starRingEnd ℂ) (assignWeight g b) := by
  simp only [assignWeight, ZXGraph.negPhases_totalVertices, map_mul]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [map_prod]
    exact Finset.prod_congr rfl (fun w _ => vertexWeight_negPhases g b w)
  · rw [map_prod]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    -- `edgeFactor (ZXGraph.negPhases g) b p = edgeFactor g b p` (adjacency unchanged), and
    -- each factor is real.
    have hadj : edgeFactor (ZXGraph.negPhases g) b p = edgeFactor g b p := rfl
    rw [hadj, conj_edgeFactor]

/-- **`ZXGraph.negPhases` conjugates the faithful denotation.** The boundary-pinning
    indicator `compatible` is real (`0/1`) and identical for the two graphs
    (same `m, n, totalVertices`, adjacency unchanged), so `conj` passes through
    the assignment sum, leaving `assignWeight_negPhases` to conjugate each term. -/
lemma graphDenote_negPhases (g : ZXGraph m n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    graphDenote (ZXGraph.negPhases g) i j = (starRingEnd ℂ) (graphDenote g i j) := by
  simp only [graphDenote, Matrix.of_apply, map_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hcompat : compatible (ZXGraph.negPhases g) i j b ↔ compatible g i j b := by
    simp only [compatible, ZXGraph.negPhases_totalVertices]
  rw [assignWeight_negPhases]
  by_cases hc : compatible g i j b
  · rw [ite_eq_left (hcompat.mpr hc), ite_eq_left hc, map_mul, map_one]
  · rw [ite_eq_right (fun h => hc (hcompat.mp h)), ite_eq_right hc, zero_mul, zero_mul, map_zero]

/-- **`-π/2` Clifford-case local-complementation soundness (GOAL a2 mirror).**

    For the `-π/2` corrected operation `localComplementLCneg` at an interior
    vertex `v` of Clifford phase `-π/2` whose neighbours are all interior
    (`hnb`), the faithful `graphDenote` is preserved up to a nonzero global
    scalar (`GraphEquiv`). This is obtained from the `+π/2` theorem
    `localComplementLC_preserves_clifford` by **conjugation symmetry**: on the
    phase-negated graph `ZXGraph.negPhases g`, `v` carries phase `+π/2`, so the `+π/2`
    theorem applies there with some nonzero scalar `c`; pushing `conj` through
    (`graphDenote_negPhases`, `ZXGraph.negPhases_localComplementLCneg`,
    `ZXGraph.negPhases_negPhases`) gives the `-π/2` identity with scalar `conj c`. -/
theorem localComplementLCneg_preserves_clifford
    (g : ZXGraph m n) (v : Fin g.totalVertices) (hv : g.isInterior v)
    (hph : g.phase (interiorIndex g v hv) = -(Real.pi / 2))
    (hnb : allNeighboursInterior g v) :
    GraphEquiv (graphDenote (g.localComplementLCneg v)) (graphDenote g) := by
  -- On `ZXGraph.negPhases g`, vertex `v` carries phase `+π/2` and its neighbours are
  -- still all interior (adjacency unchanged), so the `+π/2` theorem applies.
  have hv' : (ZXGraph.negPhases g).isInterior v := hv
  have hph' : (ZXGraph.negPhases g).phase (interiorIndex (ZXGraph.negPhases g) v hv') = Real.pi / 2 := by
    show -(g.phase (interiorIndex g v hv)) = Real.pi / 2
    rw [hph]; ring
  have hnb' : allNeighboursInterior (ZXGraph.negPhases g) v := by
    intro w hw; exact hnb w hw
  obtain ⟨c, hc, hceq⟩ :=
    localComplementLC_preserves_clifford (ZXGraph.negPhases g) v hv' hph' hnb'
  refine ⟨(starRingEnd ℂ) c, by simpa using hc, ?_⟩
  -- `graphDenote (LCneg g v) = conj (graphDenote (ZXGraph.negPhases (LCneg g v)))`
  --   = conj (graphDenote (LC (ZXGraph.negPhases g) v))  [ZXGraph.negPhases_localComplementLCneg]
  --   = conj (c • graphDenote (ZXGraph.negPhases g))      [the +π/2 theorem `hceq`]
  --   = conj c • conj (graphDenote (ZXGraph.negPhases g))
  --   = conj c • graphDenote g                     [graphDenote_negPhases, conj∘conj=id]
  ext i j
  have step1 : graphDenote (g.localComplementLCneg v) i j
      = (starRingEnd ℂ) (graphDenote (ZXGraph.negPhases (g.localComplementLCneg v)) i j) := by
    rw [graphDenote_negPhases]; simp
  rw [step1, ZXGraph.negPhases_localComplementLCneg, hceq]
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, graphDenote_negPhases,
    Complex.conj_conj]

/-- **Compositional Clifford elimination (option B).** Eliminating two interior
    `+π/2` Clifford vertices in sequence — `u` in `g`, then `v` in `g.localComplementLC u`
    — preserves `graphDenote` up to a single nonzero scalar, via `GraphEquiv.trans` of two
    `localComplementLC_preserves_clifford` applications. (The `±π/2` mixed-sign variants
    follow identically by substituting `localComplementLCneg_preserves_clifford` for either
    step; `v` is taken in its native `(g.localComplementLC u)` index type, so no cast is
    needed. The phase/`hnb` hypotheses on the *intermediate* graph are exactly the
    eliminability conditions there — e.g. an originally-Pauli neighbour of `u` becomes
    `±π/2` after `u`'s `−π/2` shift, which is the pivot regime.) -/
theorem localComplementLC_comp_preserves_clifford
    (g : ZXGraph m n) (u : Fin g.totalVertices) (hu : g.isInterior u)
    (hphu : g.phase (interiorIndex g u hu) = Real.pi / 2)
    (hnbu : allNeighboursInterior g u)
    (v : Fin (g.localComplementLC u).totalVertices)
    (hv : (g.localComplementLC u).isInterior v)
    (hphv : (g.localComplementLC u).phase
      (interiorIndex (g.localComplementLC u) v hv) = Real.pi / 2)
    (hnbv : allNeighboursInterior (g.localComplementLC u) v) :
    GraphEquiv (graphDenote ((g.localComplementLC u).localComplementLC v)) (graphDenote g) :=
  (localComplementLC_preserves_clifford (g.localComplementLC u) v hv hphv hnbv).trans
    (localComplementLC_preserves_clifford g u hu hphu hnbu)

/-! ### Sound-pivot soundness (`pivotLC_preserves`) — bridging infrastructure

The sound pivot `pivotLC g u v` eliminates an adjacent interior **Pauli**
(`phase 0`) pair `u, v`. Both vertices carry phase `0`, so their spider weights
are the constant `1` (`vertexWeight_pivot_uv_one`); summing out each of their
bits over their incident Hadamard-edge stars yields a parity delta. The pivot
rule is the residue of that double-sum: delete the `u,v`-incident edges, toggle
the cross-region pairs among `A = N(u)\N(v)`, `B = N(v)\N(u)`, `C = N(u)∩N(v)`,
and add `π` to each `c ∈ C` (the `(∑_C b)²` diagonal).

The lemmas below are the structural bridge: they relate `pivotLC`'s committed
`adj`/`phase` normal forms to `vertexWeight`/`edgeFactor`, mirroring the a2
edge-half infrastructure (`edgeRatio`/`edgeMag`/`edgeExp`) for the two-vertex,
three-region pivot. -/

/-- `compatible` is identical for `g` and `pivotLC g u v` (same `m, n,
    totalVertices`, boundary untouched). -/
lemma compatible_pivotLC (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) (b : Fin g.totalVertices → Fin 2) :
    compatible (g.pivotLC u v) i j b = compatible g i j b := rfl

/-- A phase-`0` interior vertex has spider weight `1` regardless of its bit. -/
lemma vertexWeight_phase_zero (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = 0)
    (b : Fin g.totalVertices → Fin 2) :
    vertexWeight g b v = 1 := by
  have hge : v.val ≥ m + n := hv
  simp only [vertexWeight, dite_eq_left hge]
  rw [show g.phase ⟨v.val - (m + n), by
        have := v.isLt; simp only [ZXGraph.totalVertices] at this; omega⟩
      = g.phase (interiorIndex g v hv) from rfl, hph]
  simp

/-- Per-vertex spider weight after `pivotLC`: an interior vertex `w ∈ C =
    N(u)∩N(v)` picks up a `(-1)^{b w}` factor (the `+π` phase), everything else
    is unchanged. -/
lemma vertexWeight_pivotLC (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (w : Fin g.totalVertices) :
    vertexWeight (g.pivotLC u v) b w =
      (if g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
        then (-1 : ℂ) ^ (b w).val else 1) * vertexWeight g b w := by
  simp only [vertexWeight, ZXGraph.pivotLC_numInterior]
  by_cases hw : w.val ≥ m + n
  · rw [dite_eq_left hw, dite_eq_left hw]
    have hint : g.isInterior w := hw
    set wi : Fin g.numInterior := ⟨w.val - (m + n), by
      have := w.isLt; simp only [ZXGraph.totalVertices] at this; omega⟩ with hwi
    have hwival : wi.val = w.val - (m + n) := by rw [hwi]
    clear_value wi
    -- The pivot phase condition indexes the same vertex `w`: the indexed `adj`
    -- occurrences equal their value at `w` (proved at the value level to dodge the
    -- dependent-`Fin`-proof rewrite obstruction).
    have hadjeq : ∀ (x : Fin g.totalVertices)
        (hk : m + n + wi.val < g.totalVertices),
        g.adj x (⟨m + n + wi.val, hk⟩ : Fin g.totalVertices) = g.adj x w := by
      intro x hk
      have : (⟨m + n + wi.val, hk⟩ : Fin g.totalVertices) = w := by
        apply Fin.ext; show m + n + wi.val = w.val; rw [hwival]; omega
      rw [this]
    have hphwi : (g.pivotLC u v).phase wi =
        (if g.adj u w = true ∧ g.adj v w = true then g.phase wi + Real.pi else g.phase wi) := by
      rw [ZXGraph.pivotLC_phase g u v wi]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ⟨(hadjeq u _).symm.trans h1.1, (hadjeq v _).symm.trans h1.2⟩ h2
      · exact absurd ⟨(hadjeq u _).trans h2.1, (hadjeq v _).trans h2.2⟩ h1
      · rfl
    rw [hphwi]
    by_cases hb : b w = 1
    · -- `b w = 1`: spider weights are `exp(I·phase)`; the `+π`-on-`C` case gives `-1`.
      rw [ite_eq_left hb, ite_eq_left hb]
      have hbv : (b w).val = 1 := by rw [hb]; rfl
      rw [hbv, pow_one]
      by_cases hC : g.adj u w = true ∧ g.adj v w = true
      · rw [ite_eq_left hC, ite_eq_left ⟨hC.1, hC.2, hint⟩,
          Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
        congr 1
        rw [show (Complex.I * ↑Real.pi) = (↑Real.pi * Complex.I) by ring, Complex.exp_pi_mul_I]
      · rw [ite_eq_right hC, ite_eq_right (fun h => hC ⟨h.1, h.2.1⟩), one_mul]
    · -- `b w = 0`: both spider weights are `1`, prefactor `(-1)^0 = 1`.
      rw [ite_eq_right hb, ite_eq_right hb]
      by_cases hC : g.adj u w = true ∧ g.adj v w = true
      · rw [ite_eq_left ⟨hC.1, hC.2, hint⟩]
        have hbv : (b w).val = 0 := by
          rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
          · rw [h]; rfl
          · exact absurd h hb
        rw [hbv, pow_zero, mul_one]
      · rw [ite_eq_right (fun h => hC ⟨h.1, h.2.1⟩), one_mul]
  · rw [dite_eq_right hw, dite_eq_right hw]
    rw [ite_eq_right (fun h => (show ¬ g.isInterior w from hw) h.2.2), one_mul]

/-- The number of interior `C = N(u)∩N(v)` vertices set to `1` under `b`. This is
    the exponent of the `(-1)` factor accumulated by `pivotLC`'s `+π` phase shift
    on `C`. -/
def cCount (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℕ :=
  (Finset.univ.filter
    (fun w => g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w ∧ b w = 1)).card

/-- The full spider-weight product after `pivotLC` factors as
    `(-1)^{cCount} · (g-side product)`. -/
lemma vertexProd_pivotLC (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ w, vertexWeight (g.pivotLC u v) b w) =
      (-1 : ℂ) ^ (cCount g u v b) * (∏ w, vertexWeight g b w) := by
  rw [show (∏ w, vertexWeight (g.pivotLC u v) b w)
      = ∏ w, ((if g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1) * vertexWeight g b w) from
        Finset.prod_congr rfl (fun w _ => vertexWeight_pivotLC g u v b w)]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum, cCount]
  congr 1
  rw [Finset.card_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  by_cases hP : g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
  · rw [ite_eq_left hP]
    by_cases hb : b w = 1
    · rw [ite_eq_left ⟨hP.1, hP.2.1, hP.2.2, hb⟩, hb]; rfl
    · have hbv : (b w).val = 0 := by
        rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
        · rw [h]; rfl
        · exact absurd h hb
      rw [hbv]; rw [ite_eq_right (by tauto)]
  · rw [ite_eq_right hP]; rw [ite_eq_right (by tauto)]

/-- The per-pair edge ratio `edgeFactor (pivotLC) / edgeFactor g`, well-defined since
    `edgeFactor g ≠ 0`. -/
def pivotEdgeRatio (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  edgeFactor (g.pivotLC u v) b p / edgeFactor g b p

/-- The Hadamard-edge product after `pivotLC` factors as
    `(∏ pivotEdgeRatio) · (g-side product)`. -/
lemma edgeProd_pivotLC (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (g.pivotLC u v) b p) =
      (∏ p, pivotEdgeRatio g u v b p) * (∏ p, edgeFactor g b p) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [pivotEdgeRatio, div_mul_cancel₀ _ (edgeFactor_ne_zero g b p)]

/-- The whole-assignment weight after `pivotLC` factors as the spider-product factor
    `(-1)^{cCount}`, the Hadamard-edge ratio product, and the `g`-side weight. -/
lemma assignWeight_pivotLC (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight (g.pivotLC u v) b =
      (-1 : ℂ) ^ (cCount g u v b) * (∏ p, pivotEdgeRatio g u v b p) * assignWeight g b := by
  rw [assignWeight, assignWeight, vertexProd_pivotLC g u v b]
  rw [show (∏ p : Fin (g.pivotLC u v).totalVertices × Fin (g.pivotLC u v).totalVertices,
        edgeFactor (g.pivotLC u v) b p)
      = (∏ p, pivotEdgeRatio g u v b p) * ∏ p, edgeFactor g b p from
        edgeProd_pivotLC g u v b]
  ring

/-- The `b`-independent magnitude of the pivot per-pair edge ratio: `√2` on a pair
    the pivot deletes (active in `g`, not in `pivotLC`), `1/√2` on a pair it creates,
    `1` otherwise. -/
def pivotEdgeMag (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  if p.1.val < p.2.val ∧ (g.pivotLC u v).adj p.1 p.2 = true then
    (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (1 : ℂ)
      else (↑(1 / Real.sqrt 2) : ℂ))
  else
    (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (↑(Real.sqrt 2) : ℂ) else 1)

/-- The per-pair sign exponent of the pivot edge ratio: `(b p.1)·(b p.2)` on a pair
    the pivot changed (active in exactly one of `g`, `pivotLC`), `0` otherwise. -/
def pivotEdgeExp (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℕ :=
  if (p.1.val < p.2.val ∧ (g.pivotLC u v).adj p.1 p.2 = true) ↔
      (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) then 0
  else (b p.1).val * (b p.2).val

/-- Normal form of the pivot per-pair edge ratio (same case analysis as the a2
    `edgeRatio_eq`, with `pivotLC` in place of `localComplementLC`). -/
lemma pivotEdgeRatio_eq (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    pivotEdgeRatio g u v b p =
      (if p.1.val < p.2.val ∧ (g.pivotLC u v).adj p.1 p.2 = true then
        (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (1 : ℂ)
          else (↑(1 / Real.sqrt 2) : ℂ) * (-1) ^ ((b p.1).val * (b p.2).val))
      else
        (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then
            (↑(Real.sqrt 2) : ℂ) * (-1) ^ ((b p.1).val * (b p.2).val)
          else 1)) := by
  rw [pivotEdgeRatio, edgeFactor, edgeFactor]
  by_cases hLC : p.1.val < p.2.val ∧ (g.pivotLC u v).adj p.1 p.2 = true
  · rw [ite_eq_left hLC, ite_eq_left hLC]
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
    · rw [ite_eq_left hg, ite_eq_left hg, div_self (hadamard_ne_zero _ _)]
    · rw [ite_eq_right hg, ite_eq_right hg, div_one, hadamardMatrix_apply]
  · rw [ite_eq_right hLC, ite_eq_right hLC]
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
    · rw [ite_eq_left hg, ite_eq_left hg, one_div_hadamard]
    · rw [ite_eq_right hg, ite_eq_right hg, div_one]

/-- The pivot per-pair edge ratio is its magnitude times the `(-1)`-sign. -/
lemma pivotEdgeRatio_eq_mag_mul (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    pivotEdgeRatio g u v b p = pivotEdgeMag g u v p * (-1) ^ (pivotEdgeExp g u v b p) := by
  rw [pivotEdgeRatio_eq, pivotEdgeMag, pivotEdgeExp]
  by_cases hLC : p.1.val < p.2.val ∧ (g.pivotLC u v).adj p.1 p.2 = true <;>
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
  · rw [ite_eq_left hLC, ite_eq_left hLC, ite_eq_left hg, ite_eq_left hg, ite_eq_left (by tauto)]; ring
  · rw [ite_eq_left hLC, ite_eq_right hg, ite_eq_left hLC, ite_eq_right hg, ite_eq_right (by tauto)]
  · rw [ite_eq_right hLC, ite_eq_left hg, ite_eq_right hLC, ite_eq_left hg, ite_eq_right (by tauto)]
  · rw [ite_eq_right hLC, ite_eq_right hg, ite_eq_right hLC, ite_eq_right hg, ite_eq_left (by tauto)]; ring

/-- The pivot edge-ratio product splits into the `b`-independent magnitude product and
    a single `(-1)` raised to the summed exponents. -/
lemma pivotEdgeRatio_prod_split (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p, pivotEdgeRatio g u v b p) =
      (∏ p, pivotEdgeMag g u v p) * (-1) ^ (∑ p, pivotEdgeExp g u v b p) := by
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ (pivotEdgeExp g u v b) (-1 : ℂ),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ => pivotEdgeRatio_eq_mag_mul g u v b p)

/-- Every pivot per-pair edge magnitude is nonzero. -/
lemma pivotEdgeMag_ne_zero (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) : pivotEdgeMag g u v p ≠ 0 := by
  rw [pivotEdgeMag]
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  split <;> split <;>
    simp only [ne_eq, Complex.ofReal_eq_zero, one_div, inv_eq_zero, one_ne_zero,
      not_false_eq_true, h2]

/-- The pivot edge-magnitude constant `c = ∏ pivotEdgeMag` is nonzero. -/
lemma pivotEdgeMag_prod_ne_zero (g : ZXGraph m n) (u v : Fin g.totalVertices) :
    (∏ p, pivotEdgeMag g u v p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => pivotEdgeMag_ne_zero g u v p)

/-- `cCount` is invariant under updating `u`'s or `v`'s own bit: neither `u` nor
    `v` lies in `C = N(u)∩N(v)` (no self-loops, `g.adj_irrefl`). -/
lemma cCount_update_self (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (x : Fin g.totalVertices)
    (hx : x = u ∨ x = v) (bx : Fin 2) :
    cCount g u v (Function.update b x bx) = cCount g u v b := by
  rw [cCount, cCount]
  congr 1
  apply Finset.filter_congr
  intro w _
  by_cases hwx : w = x
  · subst hwx
    rcases hx with h | h
    · subst h; simp [g.adj_irrefl]
    · subst h; simp [g.adj_irrefl]
  · have : Function.update b x bx w = b w := Function.update_of_ne hwx bx b
    rw [this]

/-- The `g`-side spider-weight product is **invariant** under toggling a phase-`0`
    interior vertex `v`'s bit (its spider weight is the constant `1`). -/
lemma vertexProd_phase_zero_invariant (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = 0)
    (b : Fin g.totalVertices → Fin 2) (bv : Fin 2) :
    (∏ w, vertexWeight g (Function.update b v bv) w)
      = (∏ w, vertexWeight g (Function.update b v 0) w) := by
  refine Finset.prod_congr rfl (fun w _ => ?_)
  by_cases hwv : w = v
  · rw [hwv, vertexWeight_phase_zero g v hv hph, vertexWeight_phase_zero g v hv hph]
  · rw [vertexWeight_congr g _ _ w
      ((Function.update_of_ne hwv _ _).trans (Function.update_of_ne hwv _ _).symm)]

/-- **The phase-`0` `b v`-toggle factorisation.** Flipping a phase-`0` interior
    vertex `v`'s bit `0 → 1` multiplies `assignWeight g` by the pure sign
    `(-1)^{nbrCount g v b}` (no `i` factor: phase `0`). -/
lemma assignWeight_update_ratio_phase_zero (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (hph : g.phase (interiorIndex g v hv) = 0)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    assignWeight g (Function.update b v 1) =
      (-1) ^ (nbrCount g v b) * assignWeight g (Function.update b v 0) := by
  rw [assignWeight, assignWeight,
    vertexProd_phase_zero_invariant g v hv hph b 1,
    edgeProd_update_ratio g v b hnb]
  ring

/-- Flipping a neighbour `x`'s bit `0 → 1` (with `x ∈ N(u)`, `x` interior)
    increases `nbrCount g u` by exactly `1`. -/
lemma nbrCount_update_neighbour (g : ZXGraph m n) (u x : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (hadj : g.adj u x = true) (hint : g.isInterior x) :
    nbrCount g u (Function.update b x 1)
      = nbrCount g u (Function.update b x 0) + 1 := by
  have hbit : (0 : Fin 2) ≠ 1 := by decide
  rw [nbrCount, nbrCount]
  have hxF0 : x ∉ Finset.univ.filter (fun w =>
      g.adj u w = true ∧ g.isInterior w ∧ (Function.update b x 0) w = 1) := by
    intro h; have h2 := (Finset.mem_filter.mp h).2.2.2
    rw [Function.update_self] at h2; exact hbit h2
  rw [show Finset.univ.filter (fun w =>
        g.adj u w = true ∧ g.isInterior w ∧ (Function.update b x 1) w = 1)
      = insert x (Finset.univ.filter (fun w =>
        g.adj u w = true ∧ g.isInterior w ∧ (Function.update b x 0) w = 1)) from ?_]
  · exact Finset.card_insert_of_notMem hxF0
  · ext w
    constructor
    · intro h
      have h' := (Finset.mem_filter.mp h).2
      by_cases hwx : w = x
      · exact Finset.mem_insert.mpr (Or.inl hwx)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, h'.2.1, ?_⟩)
        have e0 : Function.update b x 0 w = b w := Function.update_of_ne hwx _ _
        have e1 : Function.update b x 1 w = b w := Function.update_of_ne hwx _ _
        rw [e0]; rw [e1] at h'; exact h'.2.2
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hadj, hint, by rw [Function.update_self]⟩
      · have h' := (Finset.mem_filter.mp h).2
        have hwx : w ≠ x := by
          intro he; subst he; have h2 := h'.2.2
          rw [Function.update_self] at h2; exact hbit h2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.1, h'.2.1, ?_⟩
        have e0 : Function.update b x 0 w = b w := Function.update_of_ne hwx _ _
        have e1 : Function.update b x 1 w = b w := Function.update_of_ne hwx _ _
        rw [e1]; rw [e0] at h'; exact h'.2.2

/-- **The two-bit Gauss kernel.** For naturals `p, q`, the four-term joint sum
    `1 + (-1)^p + (-1)^q - (-1)^p·(-1)^q` collapses to `2·(-1)^{p·q}` over `ℂ`
    (the `±1` Gauss-sum value of the coupled two-vertex fiber). -/
lemma pivot_bv_kernel (p q : ℕ) :
    (1 + (-1 : ℂ) ^ p + (-1) ^ q - (-1) ^ p * (-1) ^ q) = 2 * (-1) ^ (p * q) := by
  rcases Nat.even_or_odd p with hp | hp <;> rcases Nat.even_or_odd q with hq | hq
  · rw [hp.neg_one_pow, hq.neg_one_pow, (hp.mul_right q).neg_one_pow]; ring
  · rw [hp.neg_one_pow, hq.neg_one_pow, (hp.mul_right q).neg_one_pow]; ring
  · rw [hp.neg_one_pow, hq.neg_one_pow, (hq.mul_left p).neg_one_pow]; ring
  · rw [hp.neg_one_pow, hq.neg_one_pow, (hp.mul hq).neg_one_pow]; ring

/-- **The g-side `(b u, b v)`-fiber joint sum.** For an adjacent (`hadj`) phase-`0`
    interior pair `u ≠ v` with interior neighbourhoods, summing `assignWeight g`
    over the joint `(b u, b v)`-bit fiber collapses, by the edge-sign deltas of the
    two incident Hadamard stars coupled through the `u-v` edge, to
    `(1 + X + Y - X·Y)·aw(g, b_00)`, where `X = (-1)^{N_u}`, `Y = (-1)^{N_v}` are
    the two neighbour-parity signs at the base assignment `b_00`. -/
lemma gside_joint_fiber (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v)
    (hphu : g.phase (interiorIndex g u hu) = 0)
    (hphv : g.phase (interiorIndex g v hv) = 0)
    (huv : u ≠ v) (hadj : g.adj u v = true)
    (hnbu : allNeighboursInterior g u) (hnbv : allNeighboursInterior g v)
    (b : Fin g.totalVertices → Fin 2) :
    (∑ a : Fin 2, ∑ c : Fin 2,
        assignWeight g (Function.update (Function.update b u a) v c))
      = (1 + (-1) ^ (nbrCount g u (Function.update b v 0))
          + (-1) ^ (nbrCount g v (Function.update b u 0))
          - (-1) ^ (nbrCount g u (Function.update b v 0))
            * (-1) ^ (nbrCount g v (Function.update b u 0)))
        * assignWeight g (Function.update (Function.update b u 0) v 0) := by
  -- abbreviations
  set A := assignWeight g (Function.update (Function.update b u 0) v 0) with hA
  set Nu := nbrCount g u (Function.update b v 0) with hNu
  set Nv := nbrCount g v (Function.update b u 0) with hNv
  -- commute the two updates (u ≠ v)
  have hcomm : ∀ (a c : Fin 2),
      Function.update (Function.update b u a) v c
        = Function.update (Function.update b v c) u a := by
    intro a c; rw [Function.update_comm huv]
  -- update of `u` from 0→1, with `v` fixed at `c`, multiplies by `(-1)^{nbrCount g u (update b v c)}`.
  have hu1 : ∀ c : Fin 2,
      assignWeight g (Function.update (Function.update b v c) u 1)
        = (-1) ^ (nbrCount g u (Function.update b v c))
            * assignWeight g (Function.update (Function.update b v c) u 0) :=
    fun c => assignWeight_update_ratio_phase_zero g u hu hphu (Function.update b v c) hnbu
  -- update of `v` from 0→1, with `u` fixed at 0, multiplies by `(-1)^{nbrCount g v (update b u 0)}`.
  have hv1 :
      assignWeight g (Function.update (Function.update b u 0) v 1)
        = (-1) ^ (nbrCount g v (Function.update b u 0))
            * assignWeight g (Function.update (Function.update b u 0) v 0) :=
    assignWeight_update_ratio_phase_zero g v hv hphv (Function.update b u 0) hnbv
  -- the four fiber values in terms of `A`.
  have e00 : assignWeight g (Function.update (Function.update b u 0) v 0) = A := rfl
  have e01 : assignWeight g (Function.update (Function.update b u 0) v 1)
      = (-1) ^ Nv * A := by rw [hv1]
  have e10 : assignWeight g (Function.update (Function.update b u 1) v 0)
      = (-1) ^ Nu * A := by
    rw [hcomm 1 0, hu1 0, ← hNu, ← hcomm 0 0]
  -- `Nu` at `v=1` is `Nu + 1` (since `v ∈ N(u)`), so `(-1)^{Nu'} = -(-1)^{Nu}`.
  have hincr : nbrCount g u (Function.update b v 1)
      = nbrCount g u (Function.update b v 0) + 1 :=
    nbrCount_update_neighbour g u v b hadj hv
  have e11 : assignWeight g (Function.update (Function.update b u 1) v 1)
      = -((-1) ^ Nu * ((-1) ^ Nv * A)) := by
    rw [hcomm 1 1, hu1 1]
    rw [show nbrCount g u (Function.update b v 1) = Nu + 1 by rw [hincr, hNu]]
    rw [← hcomm 0 1, hv1]
    rw [pow_succ]; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [e00, e01, e10, e11]
  ring

/-- In `pivotLC g u v`, both `u` and `v` are **isolated** (`pivotLC.adj` is
    `false` on any pair touching `u` or `v`) and keep phase `0` (`u, v ∉ C`), so
    the pivot assignment weight depends only on the bits **off** `{u, v}`. -/
lemma assignWeight_pivotLC_indep (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v)
    (hphu : g.phase (interiorIndex g u hu) = 0)
    (hphv : g.phase (interiorIndex g v hv) = 0)
    (b1 b2 : Fin g.totalVertices → Fin 2)
    (hagree : ∀ w, w ≠ u → w ≠ v → b1 w = b2 w) :
    assignWeight (g.pivotLC u v) b1 = assignWeight (g.pivotLC u v) b2 := by
  -- spider-weight of `u`/`v` in the pivot is `1`; of any other vertex `w` it
  -- depends only on `b w` (and `b u`/`b v` don't enter through the `C`-test).
  have hvwu : ∀ (b : Fin g.totalVertices → Fin 2),
      vertexWeight (g.pivotLC u v) b u = 1 := by
    intro b
    rw [vertexWeight_pivotLC, ite_eq_right (fun hh => by
      have := hh.1; rw [g.adj_irrefl] at this; exact Bool.noConfusion this),
      vertexWeight_phase_zero g u hu hphu]; ring
  have hvwv : ∀ (b : Fin g.totalVertices → Fin 2),
      vertexWeight (g.pivotLC u v) b v = 1 := by
    intro b
    rw [vertexWeight_pivotLC, ite_eq_right (fun hh => by
      have := hh.2.1; rw [g.adj_irrefl] at this; exact Bool.noConfusion this),
      vertexWeight_phase_zero g v hv hphv]; ring
  have hvw : (∏ w, vertexWeight (g.pivotLC u v) b1 w)
      = (∏ w, vertexWeight (g.pivotLC u v) b2 w) := by
    refine Finset.prod_congr rfl (fun w _ => ?_)
    by_cases hwu : w = u
    · rw [hwu, hvwu b1, hvwu b2]
    · by_cases hwv : w = v
      · rw [hwv, hvwv b1, hvwv b2]
      · -- `w ∉ {u,v}`: the pivot weight depends on `b w` (and on the `C`-test,
        -- which is `b`-independent), and `b1 w = b2 w`.
        rw [vertexWeight_pivotLC, vertexWeight_pivotLC, hagree w hwu hwv,
          vertexWeight_congr g b1 b2 w (hagree w hwu hwv)]
  have hef : ∀ p : Fin g.totalVertices × Fin g.totalVertices,
      edgeFactor (g.pivotLC u v) b1 p = edgeFactor (g.pivotLC u v) b2 p := by
    intro p
    by_cases hp : p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v
    · -- a `{u,v}`-incident pair is absent in the pivot, so `edgeFactor = 1`.
      have hadj : (g.pivotLC u v).adj p.1 p.2 = false := by
        rw [ZXGraph.pivotLC_adj, ite_eq_left (by tauto)]
      rw [edgeFactor, edgeFactor, ite_eq_right (by rw [hadj]; simp),
        ite_eq_right (by rw [hadj]; simp)]
    · -- `p` avoids `u, v`: both endpoint bits agree.
      have h1u : p.1 ≠ u := fun h => hp (Or.inl h)
      have h2u : p.2 ≠ u := fun h => hp (Or.inr (Or.inl h))
      have h1v : p.1 ≠ v := fun h => hp (Or.inr (Or.inr (Or.inl h)))
      have h2v : p.2 ≠ v := fun h => hp (Or.inr (Or.inr (Or.inr h)))
      exact edgeFactor_congr (g.pivotLC u v) b1 b2 p
        (hagree p.1 h1u h1v) (hagree p.2 h2u h2v)
  rw [assignWeight, assignWeight, hvw]
  congr 1
  exact Finset.prod_congr rfl (fun p _ => hef p)

/-- `nbrCount` is invariant under updating the counted vertex's **own** bit
    (`v ∉ N(v)`). -/
lemma nbrCount_update_self (g : ZXGraph m n) (v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (bv : Fin 2) :
    nbrCount g v (Function.update b v bv) = nbrCount g v b :=
  nbrCount_update g v b bv

/-! ### Sound-pivot soundness (Pauli-pair elimination)

    For the sound pivot `pivotLC g u v` at an adjacent (`hadj`) interior **Pauli**
    pair `u, v` (both phase `0`: `hphu`, `hphv`) whose neighbours are all interior
    (`hnbu`, `hnbv`), the faithful `graphDenote` is preserved **up to a nonzero
    global scalar** (`GraphEquiv`).

    **Derivation.** Both `u, v` have phase `0`, so their spider weights are the
    constant `1` (`vertexWeight_phase_zero`): they contribute only through their
    incident Hadamard edges. Reindexing the assignment sum by `(b u, b v, rest)`
    (two `Equiv.piSplitAt`), the inner `∑_{b u, b v}` over the two phase-`0` bits —
    coupled by the `u-v` Hadamard edge — collapses via two parity deltas. For a
    fixed off-`{u,v}` assignment the surviving cross-terms expand `(∑_{A∪C} b)·
    (∑_{B∪C} b)` into the toggled signs on the `A-B, A-C, B-C` cross pairs (matched
    by `pivotLC_adj`'s region toggling, tracked by `pivotEdgeExp`) plus the
    `(∑_C b)²` diagonal `(-1)^{∑_C b}` (matched by `pivotLC_phase`'s `+π` on `C`,
    tracked by `cCount` through `vertexWeight_pivotLC`). The net scalar is the
    nonzero `√2`-power `∏ pivotEdgeMag` (`pivotEdgeMag_prod_ne_zero`), from the
    deleted `u,v`-incident edges and the toggled region edges (plus the deltas'
    `2`s).

    The infrastructure for this reduction is assembled above:
    `vertexWeight_phase_zero`, `vertexWeight_pivotLC`, `vertexProd_pivotLC`,
    `assignWeight_pivotLC`, the `pivotEdgeRatio`/`pivotEdgeMag`/`pivotEdgeExp`
    split (`pivotEdgeRatio_eq_mag_mul`, `pivotEdgeRatio_prod_split`), and
    `compatible_pivotLC`. The remaining step — the two-vertex joint
    `(b u, b v)`-fiber collapse with the two parity deltas and the
    `∑_p pivotEdgeExp = ` (cross-region pairs) bookkeeping matching the
    region structure — mirrors a2's `graphDenote_localComplementLC_entry` /
    `fiber_collapse` / `sum_edgeExp_eq`, applied twice. -/

/-- The `(b u, b v)`-fiber sum of the **pivot-side** assignment weight is four times
    its (bit-independent) base value. -/
lemma pivot_fiber_sum (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v)
    (hphu : g.phase (interiorIndex g u hu) = 0)
    (hphv : g.phase (interiorIndex g v hv) = 0)
    (b : Fin g.totalVertices → Fin 2) :
    (∑ a : Fin 2, ∑ c : Fin 2,
        assignWeight (g.pivotLC u v) (Function.update (Function.update b u a) v c))
      = 4 * assignWeight (g.pivotLC u v) (Function.update (Function.update b u 0) v 0) := by
  have key : ∀ a c : Fin 2,
      assignWeight (g.pivotLC u v) (Function.update (Function.update b u a) v c)
        = assignWeight (g.pivotLC u v) (Function.update (Function.update b u 0) v 0) := by
    intro a c
    refine assignWeight_pivotLC_indep g u v hu hv hphu hphv _ _ (fun w hwu hwv => ?_)
    have l1 : Function.update (Function.update b u a) v c w = b w := by
      rw [Function.update_of_ne hwv]; exact Function.update_of_ne hwu _ _
    have l2 : Function.update (Function.update b u 0) v 0 w = b w := by
      rw [Function.update_of_ne hwv]; exact Function.update_of_ne hwu _ _
    exact l1.trans l2.symm
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [key 0 0, key 0 1, key 1 0, key 1 1]; ring

/-- The number of `<`-ordered pairs straddling two **disjoint** finsets `X, Y` is the
    product `X.card · Y.card` (each unordered cross pair appears once). -/
lemma card_lt_cross {N : ℕ} (X Y : Finset (Fin N)) (hXY : Disjoint X Y) :
    (Finset.univ.filter (fun p : Fin N × Fin N =>
        p.1.val < p.2.val ∧ ((p.1 ∈ X ∧ p.2 ∈ Y) ∨ (p.1 ∈ Y ∧ p.2 ∈ X)))).card
      = X.card * Y.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij'
    (i := fun p _ => if p.1 ∈ X then (p.1, p.2) else (p.2, p.1))
    (j := fun q _ => if q.1.val < q.2.val then (q.1, q.2) else (q.2, q.1))
    ?hi ?hj ?left ?right
  case hi =>
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hcase⟩ := hp
    simp only [Finset.mem_product]
    rcases hcase with ⟨ha, hc⟩ | ⟨ha, hc⟩
    · rw [ite_eq_left ha]; exact ⟨ha, hc⟩
    · have hax : a ∉ X := fun h => (Finset.disjoint_left.mp hXY h) ha
      rw [ite_eq_right hax]; exact ⟨hc, ha⟩
  case hj =>
    rintro ⟨a, c⟩ hq
    rw [Finset.mem_product] at hq
    obtain ⟨ha, hc⟩ := hq
    have hne : a ≠ c := fun h => (Finset.disjoint_left.mp hXY ha) (h ▸ hc)
    have hvne : a.val ≠ c.val := fun h => hne (Fin.ext h)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hlt : a.val < c.val
    · rw [ite_eq_left hlt]; exact ⟨hlt, Or.inl ⟨ha, hc⟩⟩
    · have hlt' : c.val < a.val := by omega
      rw [ite_eq_right hlt]; exact ⟨hlt', Or.inr ⟨hc, ha⟩⟩
  case left =>
    rintro ⟨a, c⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hcase⟩ := hp
    simp only
    rcases hcase with ⟨ha, _⟩ | ⟨ha, hc⟩
    · rw [ite_eq_left ha, ite_eq_left hlt]
    · have hax : a ∉ X := fun h => (Finset.disjoint_left.mp hXY h) ha
      rw [ite_eq_right hax, ite_eq_right (show ¬ c.val < a.val by omega)]
  case right =>
    rintro ⟨a, c⟩ hq
    rw [Finset.mem_product] at hq
    obtain ⟨ha, hc⟩ := hq
    have hne : a ≠ c := fun h => (Finset.disjoint_left.mp hXY ha) (h ▸ hc)
    have hvne : a.val ≠ c.val := fun h => hne (Fin.ext h)
    simp only
    by_cases hlt : a.val < c.val
    · rw [ite_eq_left hlt, ite_eq_left ha]
    · have hcx : c ∉ X := fun h => (Finset.disjoint_left.mp hXY h) hc
      rw [ite_eq_right hlt, ite_eq_right hcx]

/-- The "cross-region" predicate underlying `pivotLC`'s edge toggling: `i` and `j`
    both lie in `N(u) ∪ N(v)` and lie in *different* regions among
    `A = N(u)\N(v)`, `B = N(v)\N(u)`, `C = N(u)∩N(v)`. -/
def crossRegion (g : ZXGraph m n) (u v i j : Fin g.totalVertices) : Prop :=
  (g.adj u i = true ∨ g.adj v i = true) ∧ (g.adj u j = true ∨ g.adj v j = true)
    ∧ ((g.adj u i ≠ g.adj u j) ∨ (g.adj v i ≠ g.adj v j))

instance (g : ZXGraph m n) (u v i j : Fin g.totalVertices) :
    Decidable (crossRegion g u v i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Explicit indicator form of `pivotEdgeExp`: it is `(b p.1)·(b p.2)` exactly on the
    pairs the pivot toggle changed — a `<`-rep that is either `{u,v}`-incident and
    present in `g`, or a cross-region pair (always toggled) — and `0` elsewhere. -/
lemma pivotEdgeExp_eq (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    pivotEdgeExp g u v b p =
      (if p.1.val < p.2.val ∧
          (((p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v) ∧ g.adj p.1 p.2 = true) ∨
            (¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) ∧ crossRegion g u v p.1 p.2))
        then (b p.1).val * (b p.2).val else 0) := by
  rw [pivotEdgeExp]
  by_cases hlt : p.1.val < p.2.val
  · by_cases huv : p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v
    · -- `{u,v}`-incident: pivot side is `false`.
      have hLCfalse : (g.pivotLC u v).adj p.1 p.2 = false := by
        rw [ZXGraph.pivotLC_adj, ite_eq_left huv]
      rw [hLCfalse]
      by_cases hgadj : g.adj p.1 p.2 = true
      · rw [ite_eq_right (by simp [hlt, hgadj]), ite_eq_left ⟨hlt, Or.inl ⟨by tauto, hgadj⟩⟩]
      · rw [ite_eq_left (by simp_all), ite_eq_right]
        rintro ⟨_, (⟨_, hg⟩ | ⟨hnuv, _⟩)⟩
        · exact hgadj hg
        · exact hnuv huv
    · by_cases hcr : crossRegion g u v p.1 p.2
      · -- cross-region: pivot flips it, so it always changes.
        have hLCflip : (g.pivotLC u v).adj p.1 p.2 = !g.adj p.1 p.2 := by
          rw [ZXGraph.pivotLC_adj, ite_eq_right huv]; exact ite_eq_left hcr
        rw [hLCflip, ite_eq_right, ite_eq_left ⟨hlt, Or.inr ⟨huv, hcr⟩⟩]
        cases hadj : g.adj p.1 p.2 <;> simp [hlt]
      · -- unchanged pair.
        have hLCsame : (g.pivotLC u v).adj p.1 p.2 = g.adj p.1 p.2 := by
          rw [ZXGraph.pivotLC_adj, ite_eq_right huv]; exact ite_eq_right hcr
        rw [hLCsame, ite_eq_left (by tauto), ite_eq_right]
        rintro ⟨_, (⟨hinc, _⟩ | ⟨_, hcr'⟩)⟩
        · exact huv (by tauto)
        · exact hcr hcr'
  · rw [ite_eq_left (by constructor <;> rintro ⟨h, _⟩ <;> exact absurd h hlt),
      ite_eq_right (fun h => hlt h.1)]

/-- **The pivot 𝔽₂ sign identity.** At the base assignment `b` (with `b u = b v = 0`),
    the accumulated pivot sign — `cCount` (the `+π`-on-`C` diagonal) plus the summed
    edge-toggle exponent `∑ pivotEdgeExp` (the `A-B,A-C,B-C` cross pairs) — matches the
    Gauss-kernel exponent `N_u · N_v`, modulo `2`. Concretely, as the `(-1)^…` identity
    consumed by the assembly. -/
lemma pivot_sign_match (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hnbu : allNeighboursInterior g u) (hnbv : allNeighboursInterior g v)
    (b : Fin g.totalVertices → Fin 2) (hbu : b u = 0) (hbv : b v = 0) :
    (-1 : ℂ) ^ (cCount g u v b) * (-1) ^ (∑ p, pivotEdgeExp g u v b p)
      = (-1) ^ (nbrCount g u b * nbrCount g v b) := by
  classical
  -- region `1`-bit finsets
  set A1 := Finset.univ.filter
    (fun w => g.adj u w = true ∧ g.adj v w = false ∧ b w = 1) with hA1
  set B1 := Finset.univ.filter
    (fun w => g.adj u w = false ∧ g.adj v w = true ∧ b w = 1) with hB1
  set C1 := Finset.univ.filter
    (fun w => g.adj u w = true ∧ g.adj v w = true ∧ b w = 1) with hC1
  -- `cCount = |C1|`
  have hcC : cCount g u v b = C1.card := by
    rw [cCount, hC1]; congr 1
    apply Finset.filter_congr; intro w _
    constructor
    · rintro ⟨h1, h2, _, h4⟩; exact ⟨h1, h2, h4⟩
    · rintro ⟨h1, h2, h4⟩; exact ⟨h1, h2, hnbu w h1, h4⟩
  -- `nbrCount g u b = |A1| + |C1|`
  have hnu : nbrCount g u b = A1.card + C1.card := by
    rw [nbrCount, hA1, hC1, ← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h1, _, h3⟩
        by_cases hvw : g.adj v w = true
        · exact Or.inr ⟨h1, hvw, h3⟩
        · exact Or.inl ⟨h1, Bool.not_eq_true _ ▸ hvw, h3⟩
      · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩) <;> exact ⟨h1, hnbu w h1, h3⟩
    · rw [Finset.disjoint_left]; rintro w hwA hwC
      have hA := (Finset.mem_filter.mp hwA).2
      have hC := (Finset.mem_filter.mp hwC).2
      rw [hA.2.1] at hC; exact Bool.noConfusion hC.2.1
  -- `nbrCount g v b = |B1| + |C1|`
  have hnv : nbrCount g v b = B1.card + C1.card := by
    rw [nbrCount, hB1, hC1, ← Finset.card_union_of_disjoint]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨h1, _, h3⟩
        by_cases huw : g.adj u w = true
        · exact Or.inr ⟨huw, h1, h3⟩
        · exact Or.inl ⟨Bool.not_eq_true _ ▸ huw, h1, h3⟩
      · rintro (⟨_, h1, h3⟩ | ⟨_, h1, h3⟩) <;> exact ⟨h1, hnbv w h1, h3⟩
    · rw [Finset.disjoint_left]; rintro w hwB hwC
      have hB := (Finset.mem_filter.mp hwB).2
      have hC := (Finset.mem_filter.mp hwC).2
      rw [hB.1] at hC; exact Bool.noConfusion hC.1
  -- membership facts for the region finsets
  have hmemA : ∀ w, w ∈ A1 ↔ g.adj u w = true ∧ g.adj v w = false ∧ b w = 1 := by
    intro w; rw [hA1, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hmemB : ∀ w, w ∈ B1 ↔ g.adj u w = false ∧ g.adj v w = true ∧ b w = 1 := by
    intro w; rw [hB1, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hmemC : ∀ w, w ∈ C1 ↔ g.adj u w = true ∧ g.adj v w = true ∧ b w = 1 := by
    intro w; rw [hC1, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  -- a `1`-bit vertex incident to `N(u)∪N(v)` lies in exactly one region
  have hclass : ∀ w, b w = 1 → (g.adj u w = true ∨ g.adj v w = true) →
      w ∈ A1 ∨ w ∈ B1 ∨ w ∈ C1 := by
    intro w hbw hadjw
    rcases hadjw with hu' | hv'
    · by_cases hvw : g.adj v w = true
      · exact Or.inr (Or.inr ((hmemC w).mpr ⟨hu', hvw, hbw⟩))
      · exact Or.inl ((hmemA w).mpr ⟨hu', Bool.not_eq_true _ ▸ hvw, hbw⟩)
    · by_cases huw : g.adj u w = true
      · exact Or.inr (Or.inr ((hmemC w).mpr ⟨huw, hv', hbw⟩))
      · exact Or.inr (Or.inl ((hmemB w).mpr ⟨Bool.not_eq_true _ ▸ huw, hv', hbw⟩))
  -- the toggled cross-pair index set
  have hQset : (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
        p.1.val < p.2.val ∧
          (((p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v) ∧ g.adj p.1 p.2 = true) ∨
            (¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) ∧ crossRegion g u v p.1 p.2)) ∧
          b p.1 = 1 ∧ b p.2 = 1))
      = (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
          p.1.val < p.2.val ∧ ((p.1 ∈ A1 ∧ p.2 ∈ B1) ∨ (p.1 ∈ B1 ∧ p.2 ∈ A1))))
        ∪ ((Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
            p.1.val < p.2.val ∧ ((p.1 ∈ A1 ∧ p.2 ∈ C1) ∨ (p.1 ∈ C1 ∧ p.2 ∈ A1))))
          ∪ (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
            p.1.val < p.2.val ∧ ((p.1 ∈ B1 ∧ p.2 ∈ C1) ∨ (p.1 ∈ C1 ∧ p.2 ∈ B1))))) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hlt, hcond, hb1, hb2⟩
      rcases hcond with ⟨hinc, _⟩ | ⟨_, hcr⟩
      · -- incident: a `1`-bit at `u`/`v` is impossible (`b u = b v = 0`)
        exfalso
        rcases hinc with h | h | h | h
        · rw [h, hbu] at hb1; exact absurd hb1 (by decide)
        · rw [h, hbv] at hb1; exact absurd hb1 (by decide)
        · rw [h, hbu] at hb2; exact absurd hb2 (by decide)
        · rw [h, hbv] at hb2; exact absurd hb2 (by decide)
      · obtain ⟨h1, h2, h3⟩ := hcr
        -- classify both endpoints, then `h3` rules out same-region pairs
        have hr1 := hclass p.1 hb1 h1
        have hr2 := hclass p.2 hb2 h2
        -- `h3` : the two endpoints differ in their (adj u, adj v) signature
        rcases hr1 with hA | hB | hC <;> rcases hr2 with hA' | hB' | hC'
        · exfalso
          obtain ⟨ha1, ha2, _⟩ := (hmemA _).mp hA
          obtain ⟨ha1', ha2', _⟩ := (hmemA _).mp hA'
          rw [ha1, ha1', ha2, ha2'] at h3; rcases h3 with h | h <;> exact h rfl
        · exact Or.inl ⟨hlt, Or.inl ⟨hA, hB'⟩⟩
        · exact Or.inr (Or.inl ⟨hlt, Or.inl ⟨hA, hC'⟩⟩)
        · exact Or.inl ⟨hlt, Or.inr ⟨hB, hA'⟩⟩
        · exfalso
          obtain ⟨ha1, ha2, _⟩ := (hmemB _).mp hB
          obtain ⟨ha1', ha2', _⟩ := (hmemB _).mp hB'
          rw [ha1, ha1', ha2, ha2'] at h3; rcases h3 with h | h <;> exact h rfl
        · exact Or.inr (Or.inr ⟨hlt, Or.inl ⟨hB, hC'⟩⟩)
        · exact Or.inr (Or.inl ⟨hlt, Or.inr ⟨hC, hA'⟩⟩)
        · exact Or.inr (Or.inr ⟨hlt, Or.inr ⟨hC, hB'⟩⟩)
        · exfalso
          obtain ⟨ha1, ha2, _⟩ := (hmemC _).mp hC
          obtain ⟨ha1', ha2', _⟩ := (hmemC _).mp hC'
          rw [ha1, ha1', ha2, ha2'] at h3; rcases h3 with h | h <;> exact h rfl
    · -- mpr: from a cross-region pair, rebuild the toggle condition
      intro hcase
      -- normalise to: lt, both bits 1, both incident, signatures differ
      have key : p.1.val < p.2.val ∧ b p.1 = 1 ∧ b p.2 = 1 ∧
          (g.adj u p.1 = true ∨ g.adj v p.1 = true) ∧
          (g.adj u p.2 = true ∨ g.adj v p.2 = true) ∧
          ((g.adj u p.1 ≠ g.adj u p.2) ∨ (g.adj v p.1 ≠ g.adj v p.2)) := by
        rcases hcase with ⟨hlt, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ | ⟨hlt, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
          | ⟨hlt, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
        · obtain ⟨a1,a2,ab⟩ := (hmemA _).mp hx; obtain ⟨b1,b2,bb⟩ := (hmemB _).mp hy
          exact ⟨hlt, ab, bb, Or.inl a1, Or.inr b2, Or.inl (by rw [a1, b1]; decide)⟩
        · obtain ⟨b1,b2,bb⟩ := (hmemB _).mp hx; obtain ⟨a1,a2,ab⟩ := (hmemA _).mp hy
          exact ⟨hlt, bb, ab, Or.inr b2, Or.inl a1, Or.inl (by rw [b1, a1]; decide)⟩
        · obtain ⟨a1,a2,ab⟩ := (hmemA _).mp hx; obtain ⟨c1,c2,cb⟩ := (hmemC _).mp hy
          exact ⟨hlt, ab, cb, Or.inl a1, Or.inl c1, Or.inr (by rw [a2, c2]; decide)⟩
        · obtain ⟨c1,c2,cb⟩ := (hmemC _).mp hx; obtain ⟨a1,a2,ab⟩ := (hmemA _).mp hy
          exact ⟨hlt, cb, ab, Or.inl c1, Or.inl a1, Or.inr (by rw [c2, a2]; decide)⟩
        · obtain ⟨b1,b2,bb⟩ := (hmemB _).mp hx; obtain ⟨c1,c2,cb⟩ := (hmemC _).mp hy
          exact ⟨hlt, bb, cb, Or.inr b2, Or.inl c1, Or.inl (by rw [b1, c1]; decide)⟩
        · obtain ⟨c1,c2,cb⟩ := (hmemC _).mp hx; obtain ⟨b1,b2,bb⟩ := (hmemB _).mp hy
          exact ⟨hlt, cb, bb, Or.inl c1, Or.inr b2, Or.inl (by rw [c1, b1]; decide)⟩
      obtain ⟨hlt, hb1, hb2, hi1, hi2, hi3⟩ := key
      have hninc : ¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) := by
        rintro (h | h | h | h)
        · rw [h, hbu] at hb1; exact absurd hb1 (by decide)
        · rw [h, hbu] at hb2; exact absurd hb2 (by decide)
        · rw [h, hbv] at hb1; exact absurd hb1 (by decide)
        · rw [h, hbv] at hb2; exact absurd hb2 (by decide)
      exact ⟨hlt, Or.inr ⟨hninc, hi1, hi2, hi3⟩, hb1, hb2⟩
  -- `∑ pivotEdgeExp` counts the toggled `1`-`1` cross pairs
  have hexp : (∑ p, pivotEdgeExp g u v b p)
      = A1.card * B1.card + (A1.card * C1.card + B1.card * C1.card) := by
    -- per-term: rewrite to a `0/1` indicator of the toggle-and-both-`1` condition
    have hterm : ∀ p : Fin g.totalVertices × Fin g.totalVertices,
        pivotEdgeExp g u v b p
          = (if (p.1.val < p.2.val ∧
              (((p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v) ∧ g.adj p.1 p.2 = true) ∨
                (¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) ∧ crossRegion g u v p.1 p.2)))
                ∧ (b p.1 = 1 ∧ b p.2 = 1) then 1 else 0) := by
      intro p
      rw [pivotEdgeExp_eq, fin2_mul_val_eq_ite]
      by_cases hc : p.1.val < p.2.val ∧
          (((p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v) ∧ g.adj p.1 p.2 = true) ∨
            (¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) ∧ crossRegion g u v p.1 p.2))
      · rw [ite_eq_left hc]
        by_cases hb : b p.1 = 1 ∧ b p.2 = 1
        · rw [ite_eq_left hb, ite_eq_left ⟨hc, hb⟩]
        · rw [ite_eq_right hb, ite_eq_right (fun h => hb h.2)]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.1)]
    rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.sum_filter,
      ← Finset.card_eq_sum_ones]
    -- general region-disjointness fact
    have hdisjAB : Disjoint A1 B1 := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hmemA] at hw1; rw [hmemB] at hw2
      rw [hw1.1] at hw2; exact Bool.noConfusion hw2.1
    have hdisjAC : Disjoint A1 C1 := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hmemA] at hw1; rw [hmemC] at hw2
      rw [hw1.2.1] at hw2; exact Bool.noConfusion hw2.2.1
    have hdisjBC : Disjoint B1 C1 := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rw [hmemB] at hw1; rw [hmemC] at hw2
      rw [hw1.1] at hw2; exact Bool.noConfusion hw2.1
    -- not-mem helpers
    have hnAB : ∀ s, s ∈ A1 → s ∉ B1 := fun s hs => Finset.disjoint_left.mp hdisjAB hs
    have hnBA : ∀ s, s ∈ B1 → s ∉ A1 := fun s hs => Finset.disjoint_right.mp hdisjAB hs
    have hnAC : ∀ s, s ∈ A1 → s ∉ C1 := fun s hs => Finset.disjoint_left.mp hdisjAC hs
    have hnCA : ∀ s, s ∈ C1 → s ∉ A1 := fun s hs => Finset.disjoint_right.mp hdisjAC hs
    have hnBC : ∀ s, s ∈ B1 → s ∉ C1 := fun s hs => Finset.disjoint_left.mp hdisjBC hs
    have hnCB : ∀ s, s ∈ C1 → s ∉ B1 := fun s hs => Finset.disjoint_right.mp hdisjBC hs
    -- reassociate the indicator condition to match `hQset`
    rw [show (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
          (p.1.val < p.2.val ∧
            (((p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v) ∧ g.adj p.1 p.2 = true) ∨
              (¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) ∧ crossRegion g u v p.1 p.2)))
            ∧ (b p.1 = 1 ∧ b p.2 = 1)))
        = (Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
            p.1.val < p.2.val ∧
              (((p.1 = u ∨ p.1 = v ∨ p.2 = u ∨ p.2 = v) ∧ g.adj p.1 p.2 = true) ∨
                (¬(p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v) ∧ crossRegion g u v p.1 p.2)) ∧
              b p.1 = 1 ∧ b p.2 = 1)) from by
        apply Finset.filter_congr; intro p _; constructor
        · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩]
    rw [hQset, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · refine congr_arg₂ (· + ·) ?_ (congr_arg₂ (· + ·) ?_ ?_)
      · exact card_lt_cross A1 B1 hdisjAB
      · exact card_lt_cross A1 C1 hdisjAC
      · exact card_lt_cross B1 C1 hdisjBC
    · -- AC ⟂ BC : a common pair forces a region clash
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases hp2.2 with ⟨hz, hw⟩ | ⟨hz, hw⟩
      · exact hnAB _ hx hz
      · exact hnCB _ hy hw
      · exact hnAC _ hy hw
      · exact hnAB _ hy hw
    · -- AB ⟂ (AC ∪ BC)
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rw [Finset.mem_union] at hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rcases hp2 with ⟨_, hcase⟩ | ⟨_, hcase⟩ <;> rcases hcase with ⟨hz, hw⟩ | ⟨hz, hw⟩
        · exact hnBC _ hy hw
        · exact hnAC _ hx hz
        · exact hnAB _ hx hz
        · exact hnAC _ hx hz
      · rcases hp2 with ⟨_, hcase⟩ | ⟨_, hcase⟩ <;> rcases hcase with ⟨hz, hw⟩ | ⟨hz, hw⟩
        · exact hnBA _ hx hz
        · exact hnBC _ hx hz
        · exact hnAC _ hy hw
        · exact hnBC _ hx hz
  -- combine: `(-1)^(cCount + ∑) = (-1)^(Nu·Nv)`, since `Nu·Nv - (cCount + ∑) = C1·(C1-1)`
  rw [← pow_add, hcC, hexp, hnu, hnv]
  set a := A1.card; set bb := B1.card; set c := C1.card
  have hdiff : (a + c) * (bb + c) = c + (a * bb + (a * c + bb * c)) + c * (c - 1) := by
    have hc1 : c * (c - 1) = c * c - c := by
      cases c with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one]; ring_nf; omega
    rw [hc1]; ring_nf
    cases c with
    | zero => ring_nf
    | succ k => ring_nf; omega
  rw [hdiff]
  conv_rhs => rw [pow_add, (Nat.even_mul_pred_self c).neg_one_pow, mul_one]

theorem pivotLC_preserves (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v)
    (hadj : g.adj u v = true)
    (hphu : g.phase (interiorIndex g u hu) = 0)
    (hphv : g.phase (interiorIndex g v hv) = 0)
    (hnbu : allNeighboursInterior g u) (hnbv : allNeighboursInterior g v) :
    GraphEquiv (graphDenote (g.pivotLC u v)) (graphDenote g) := by
  have huv : u ≠ v := by rintro rfl; rw [g.adj_irrefl] at hadj; exact Bool.noConfusion hadj
  refine ⟨2 * ∏ p, pivotEdgeMag g u v p,
    mul_ne_zero two_ne_zero (pivotEdgeMag_prod_ne_zero g u v), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  -- the entry identity
  simp only [graphDenote, Matrix.of_apply]
  -- reindex both sums by `u`'s bit, then `v`'s bit (two `Equiv.piSplitAt`)
  rw [Finset.mul_sum]
  set eu := Equiv.piSplitAt u (fun _ : Fin g.totalVertices => Fin 2) with heu
  refine Eq.trans (Equiv.sum_comp eu.symm
      (fun b => (if compatible (g.pivotLC u v) i j b then (1 : ℂ) else 0)
        * assignWeight (g.pivotLC u v) b)).symm ?_
  refine Eq.trans ?_ (Equiv.sum_comp eu.symm
      (fun b => (2 * ∏ p, pivotEdgeMag g u v p) *
        ((if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  -- now reindex the rest `b' : {j // j ≠ u} → Fin 2` by `v`'s bit
  set ev := Equiv.piSplitAt (⟨v, huv.symm⟩ : { j // j ≠ u })
    (fun _ : { j // j ≠ u } => Fin 2) with hev
  have hLre : ∀ a : Fin 2,
      (∑ b', (if compatible (g.pivotLC u v) i j (eu.symm (a, b')) then (1 : ℂ) else 0)
          * assignWeight (g.pivotLC u v) (eu.symm (a, b')))
        = ∑ c : Fin 2, ∑ b'', (if compatible (g.pivotLC u v) i j (eu.symm (a, ev.symm (c, b'')))
            then (1 : ℂ) else 0) * assignWeight (g.pivotLC u v) (eu.symm (a, ev.symm (c, b''))) := by
    intro a
    rw [← Equiv.sum_comp ev.symm
      (fun b' => (if compatible (g.pivotLC u v) i j (eu.symm (a, b')) then (1 : ℂ) else 0)
        * assignWeight (g.pivotLC u v) (eu.symm (a, b'))), Fintype.sum_prod_type]
  have hRre : ∀ a : Fin 2,
      (∑ b', (2 * ∏ p, pivotEdgeMag g u v p) *
          ((if compatible g i j (eu.symm (a, b')) then (1 : ℂ) else 0)
            * assignWeight g (eu.symm (a, b'))))
        = ∑ c : Fin 2, ∑ b'', (2 * ∏ p, pivotEdgeMag g u v p) *
            ((if compatible g i j (eu.symm (a, ev.symm (c, b''))) then (1 : ℂ) else 0)
              * assignWeight g (eu.symm (a, ev.symm (c, b'')))) := by
    intro a
    rw [← Equiv.sum_comp ev.symm
      (fun b' => (2 * ∏ p, pivotEdgeMag g u v p) *
        ((if compatible g i j (eu.symm (a, b')) then (1 : ℂ) else 0)
          * assignWeight g (eu.symm (a, b')))), Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => hLre a), Finset.sum_congr rfl (fun a _ => hRre a)]
  -- reorder `∑ a ∑ c ∑ b''` to `∑ b'' ∑ a ∑ c` on both sides
  have reorder : ∀ (H : Fin 2 → Fin 2 →
        ({ k : { j // j ≠ u } // k ≠ ⟨v, huv.symm⟩ } → Fin 2) → ℂ),
      (∑ a, ∑ c, ∑ b'', H a c b'') = ∑ b'', ∑ a, ∑ c, H a c b'' := by
    intro H
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  rw [reorder (fun a c b'' =>
      (if compatible (g.pivotLC u v) i j (eu.symm (a, ev.symm (c, b''))) then (1 : ℂ) else 0)
        * assignWeight (g.pivotLC u v) (eu.symm (a, ev.symm (c, b'')))),
    reorder (fun a c b'' => (2 * ∏ p, pivotEdgeMag g u v p) *
      ((if compatible g i j (eu.symm (a, ev.symm (c, b''))) then (1 : ℂ) else 0)
        * assignWeight g (eu.symm (a, ev.symm (c, b'')))))]
  refine Finset.sum_congr rfl (fun b'' _ => ?_)
  -- the base off-`{u,v}` assignment
  set base := eu.symm ((0 : Fin 2), ev.symm ((0 : Fin 2), b'')) with hbase
  -- substitution: `eu.symm (a, ev.symm (c, b'')) = update (update base u a) v c`
  -- `eu` pulls out `u`'s bit; on the rest, updating at `v'` corresponds to updating at `v`
  have heu_update : ∀ (a : Fin 2) (w : { j // j ≠ u } → Fin 2),
      eu.symm (a, w) = Function.update (eu.symm ((0 : Fin 2), w)) u a := by
    intro a w; funext k
    by_cases hku : k = u <;>
      simp [heu, Equiv.piSplitAt_symm_apply, hku, Function.update_apply]
  have hev_update : ∀ (c : Fin 2) (w : { k : { j // j ≠ u } // k ≠ ⟨v, huv.symm⟩ } → Fin 2),
      eu.symm ((0 : Fin 2), ev.symm (c, w))
        = Function.update (eu.symm ((0 : Fin 2), ev.symm ((0 : Fin 2), w))) v c := by
    intro c w; funext k
    by_cases hku : k = u
    · simp [heu, hev, Equiv.piSplitAt_symm_apply, hku, huv]
    · by_cases hkv : k = v
      · subst hkv
        have hsv : (⟨k, hku⟩ : { j // j ≠ u }) = ⟨k, huv.symm⟩ := rfl
        simp [heu, hev, Equiv.piSplitAt_symm_apply, hku, hsv]
      · have hsv : (⟨k, hku⟩ : { j // j ≠ u }) ≠ ⟨v, huv.symm⟩ :=
          fun h => hkv (congrArg Subtype.val h)
        simp [heu, hev, Equiv.piSplitAt_symm_apply, hku, hkv, hsv]
  have hsub : ∀ a c : Fin 2, eu.symm (a, ev.symm (c, b''))
      = Function.update (Function.update base u a) v c := by
    intro a c
    rw [heu_update, hev_update, hbase, Function.update_comm huv.symm]
  simp only [hsub]
  -- the base assignment with both `u, v` bits set to `0`
  set b₀ := Function.update (Function.update base u 0) v 0 with hb₀
  have hb₀u : b₀ u = 0 := by rw [hb₀, Function.update_of_ne huv, Function.update_self]
  have hb₀v : b₀ v = 0 := by rw [hb₀, Function.update_self]
  -- compatibility is independent of the `u, v` bits
  have hcompat : ∀ a c : Fin 2,
      compatible g i j (Function.update (Function.update base u a) v c)
        ↔ compatible g i j b₀ := by
    intro a c
    rw [compatible_update g v hv, compatible_update g u hu,
      hb₀, compatible_update g v hv, compatible_update g u hu]
  -- pull `compat` out and apply the two fiber lemmas
  have hcompat_pivot : ∀ a c : Fin 2,
      (if compatible (g.pivotLC u v) i j (Function.update (Function.update base u a) v c)
        then (1 : ℂ) else 0) = (if compatible g i j b₀ then (1 : ℂ) else 0) := by
    intro a c
    show (if compatible g i j (Function.update (Function.update base u a) v c) then (1 : ℂ) else 0)
      = (if compatible g i j b₀ then (1 : ℂ) else 0)
    exact if_congr (hcompat a c) rfl rfl
  have hcompat_g : ∀ a c : Fin 2,
      (if compatible g i j (Function.update (Function.update base u a) v c)
        then (1 : ℂ) else 0) = (if compatible g i j b₀ then (1 : ℂ) else 0) := by
    intro a c; exact if_congr (hcompat a c) rfl rfl
  -- factor the constant `compat` out of both double sums (using the original summands)
  have hLfac : (∑ x, ∑ x_1, (if compatible (g.pivotLC u v) i j
            (Function.update (Function.update base u x) v x_1) then (1 : ℂ) else 0)
          * assignWeight (g.pivotLC u v) (Function.update (Function.update base u x) v x_1))
        = (if compatible g i j b₀ then (1 : ℂ) else 0) *
            ∑ x, ∑ x_1, assignWeight (g.pivotLC u v)
              (Function.update (Function.update base u x) v x_1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hcompat_pivot x c]
  have hRfac : (∑ x, ∑ x_1, (2 * ∏ p, pivotEdgeMag g u v p) *
          ((if compatible g i j (Function.update (Function.update base u x) v x_1)
            then (1 : ℂ) else 0)
            * assignWeight g (Function.update (Function.update base u x) v x_1)))
        = (2 * ∏ p, pivotEdgeMag g u v p) * (if compatible g i j b₀ then (1 : ℂ) else 0) *
            ∑ x, ∑ x_1, assignWeight g (Function.update (Function.update base u x) v x_1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hcompat_g x c]; ring
  refine Eq.trans hLfac (Eq.trans ?_ hRfac.symm)
  -- the pivot-side fiber is `4 · aw(pivotLC, b₀)`
  rw [pivot_fiber_sum g u v hu hv hphu hphv base,
    gside_joint_fiber g u v hu hv hphu hphv huv hadj hnbu hnbv base]
  -- the g-side `(1 + X + Y - X·Y)` kernel is `2 · (-1)^{N_u·N_v}`
  rw [show nbrCount g u (Function.update base v 0)
      = nbrCount g u b₀ from by
        rw [hb₀, Function.update_comm huv, nbrCount_update_self g u (Function.update base v 0) 0],
    show nbrCount g v (Function.update base u 0)
      = nbrCount g v b₀ from by
        rw [hb₀, nbrCount_update_self g v (Function.update base u 0) 0]]
  rw [pivot_bv_kernel (nbrCount g u b₀) (nbrCount g v b₀)]
  -- unfold `b₀` to its literal everywhere so all arguments match
  have hb₀u' := hb₀u; have hb₀v' := hb₀v
  rw [hb₀] at hb₀u' hb₀v' ⊢
  -- expand `aw(pivotLC, ·)` and cancel the signs via `pivot_sign_match`
  simp only [assignWeight_pivotLC, pivotEdgeRatio_prod_split]
  set bL := Function.update (Function.update base u 0) v 0 with hbL
  show (if compatible g i j bL then (1 : ℂ) else 0) *
      (4 * ((-1) ^ cCount g u v bL *
          ((∏ p, pivotEdgeMag g u v p) * (-1) ^ ∑ p, pivotEdgeExp g u v bL p) *
        assignWeight g bL)) =
    ((2 * ∏ p, pivotEdgeMag g u v p) * if compatible g i j bL then (1 : ℂ) else 0) *
      (2 * (-1) ^ (nbrCount g u bL * nbrCount g v bL) * assignWeight g bL)
  rw [show (-1 : ℂ) ^ (cCount g u v bL) * ((∏ p, pivotEdgeMag g u v p)
        * (-1) ^ (∑ p, pivotEdgeExp g u v bL p))
      = (∏ p, pivotEdgeMag g u v p) *
          ((-1 : ℂ) ^ (cCount g u v bL) * (-1) ^ (∑ p, pivotEdgeExp g u v bL p)) from by ring,
    pivot_sign_match g u v hnbu hnbv bL hb₀u' hb₀v']
  ring

/-! ### General Pauli pivot soundness (`pivotLCgen_preserves`)

`pivotLCgen g u v pu pv` extends `pivotLC` to a pair `u, v` whose phases are
arbitrary multiples of `π` (`pu`, `pv` the is-`π` flags). It shares `pivotLC`'s
adjacency — so the **entire edge-side infrastructure** (`pivotEdgeRatio`,
`pivotEdgeMag`, `pivotEdgeExp`, `pivot_sign_match`) carries over verbatim,
`edgeFactor` depending only on `adj`. The only new content is the vertex side:
the two phase-`π` flags add `+π` on `B∪C = N(v)\{u}` (when `pu`) and on
`A∪C = N(u)\{v}` (when `pv`), and the g-side fiber kernel exponent becomes
`(p_u + N_u)(p_v + N_v)` instead of `N_u·N_v`. The extra `p_u·p_v` cross term is a
global `(-1)^{p_u p_v}` scalar folded into the preserved `√2`-power. -/

/-- For a Pauli (`0`/`π`) interior vertex `v`, its own spider weight at bit `1` is
    `exp(i·α) = (if α = π then -1 else 1)`. -/
lemma vertexWeight_v_one_pauli (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (pv : Bool)
    (hph : g.phase (interiorIndex g v hv) = if pv then Real.pi else 0)
    (b : Fin g.totalVertices → Fin 2) :
    vertexWeight g (Function.update b v 1) v = (if pv then (-1 : ℂ) else 1) := by
  have hge : v.val ≥ m + n := hv
  have hlt : v.val - (m + n) < g.numInterior := by
    have := v.isLt; simp only [ZXGraph.totalVertices] at this; omega
  simp only [vertexWeight, Function.update_self, dite_eq_left hge, ite_true]
  rw [show g.phase ⟨v.val - (m + n), hlt⟩ = g.phase (interiorIndex g v hv) from rfl, hph]
  cases pv with
  | false => simp
  | true =>
    simp only [ite_true]
    rw [show (Complex.I * (↑(Real.pi) : ℂ)) = (↑Real.pi * Complex.I) by ring,
      Complex.exp_pi_mul_I]

/-- Toggling a Pauli vertex `v`'s bit `0 → 1` multiplies the spider-weight product
    by `(if α_v = π then -1 else 1)`. -/
lemma vertexProd_update_ratio_pauli (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (pv : Bool)
    (hph : g.phase (interiorIndex g v hv) = if pv then Real.pi else 0)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ w, vertexWeight g (Function.update b v 1) w) =
      (if pv then (-1 : ℂ) else 1) * ∏ w, vertexWeight g (Function.update b v 0) w := by
  rw [vertexProd_split g v b 1, vertexProd_split g v b 0,
    vertexWeight_v_one_pauli g v hv pv hph, vertexWeight_v_zero g v hv]
  ring

/-- **Pauli `b v`-toggle factorisation.** Flipping a Pauli vertex `v`'s bit `0 → 1`
    multiplies `assignWeight g` by `(if α_v = π then -1 else 1)·(-1)^{nbrCount g v b}`. -/
lemma assignWeight_update_ratio_pauli (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) (pv : Bool)
    (hph : g.phase (interiorIndex g v hv) = if pv then Real.pi else 0)
    (b : Fin g.totalVertices → Fin 2) (hnb : allNeighboursInterior g v) :
    assignWeight g (Function.update b v 1) =
      (if pv then (-1 : ℂ) else 1) * (-1) ^ (nbrCount g v b)
        * assignWeight g (Function.update b v 0) := by
  rw [assignWeight, assignWeight, vertexProd_update_ratio_pauli g v hv pv hph b,
    edgeProd_update_ratio g v b hnb]
  ring

/-- Per-vertex spider weight after `pivotLCgen`: `u, v` are zeroed (weight `1`);
    any other interior vertex `w` picks up `(-1)^{b w}` for each region-`π` shift
    it receives (`C`, plus `B∪C` if `pu`, plus `A∪C` if `pv`). -/
lemma vertexWeight_pivotLCgen (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) (b : Fin g.totalVertices → Fin 2) (w : Fin g.totalVertices) :
    vertexWeight (g.pivotLCgen u v pu pv) b w =
      (if w = u ∨ w = v then 1
        else
          ((if g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
              then (-1 : ℂ) ^ (b w).val else 1)
            * (if pu = true ∧ g.adj v w = true ∧ g.isInterior w
              then (-1 : ℂ) ^ (b w).val else 1)
            * (if pv = true ∧ g.adj u w = true ∧ g.isInterior w
              then (-1 : ℂ) ^ (b w).val else 1))
            * vertexWeight g b w) := by
  simp only [vertexWeight, ZXGraph.pivotLCgen_numInterior]
  by_cases hw : w.val ≥ m + n
  · rw [dite_eq_left hw, dite_eq_left hw]
    have hint : g.isInterior w := hw
    set wi : Fin g.numInterior := ⟨w.val - (m + n), by
      have := w.isLt; simp only [ZXGraph.totalVertices] at this; omega⟩ with hwi
    have hwival : wi.val = w.val - (m + n) := by rw [hwi]
    clear_value wi
    have hadjeq : ∀ (x : Fin g.totalVertices)
        (hk : m + n + wi.val < g.totalVertices),
        g.adj x (⟨m + n + wi.val, hk⟩ : Fin g.totalVertices) = g.adj x w := by
      intro x hk
      have : (⟨m + n + wi.val, hk⟩ : Fin g.totalVertices) = w := by
        apply Fin.ext; show m + n + wi.val = w.val; rw [hwival]; omega
      rw [this]
    have hidx : (⟨m + n + wi.val, by
        have := wi.isLt; unfold ZXGraph.totalVertices; omega⟩
        : Fin g.totalVertices) = w := by
      apply Fin.ext; show m + n + wi.val = w.val; rw [hwival]; omega
    have hphwi : (g.pivotLCgen u v pu pv).phase wi =
        (if w = u ∨ w = v then 0
          else g.phase wi
            + (if g.adj u w = true ∧ g.adj v w = true then Real.pi else 0)
            + (if pu = true ∧ g.adj v w = true then Real.pi else 0)
            + (if pv = true ∧ g.adj u w = true then Real.pi else 0)) := by
      rw [ZXGraph.pivotLCgen_phase g u v pu pv wi]
      simp only [hidx]
    rw [hphwi]
    -- discharge `g.isInterior w` in the RHS region tests.
    simp only [eq_true hint, and_true]
    by_cases huv : w = u ∨ w = v
    · -- `w ∈ {u,v}`: the pivot zeroes the phase, so the weight is `1`.
      rw [ite_eq_left huv, ite_eq_left huv]
      by_cases hb : b w = 1
      · rw [ite_eq_left hb, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      · rw [ite_eq_right hb]
    · rw [ite_eq_right huv, ite_eq_right huv]
      by_cases hb : b w = 1
      · rw [ite_eq_left hb, ite_eq_left hb]
        have hbv : (b w).val = 1 := by rw [hb]; rfl
        rw [hbv, pow_one]
        -- expand the three additive `π`-shifts into multiplied signs.
        rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add,
          mul_add, mul_add, mul_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
        have hpi : ∀ P : Prop, [Decidable P] →
            Complex.exp (Complex.I * ↑(if P then Real.pi else 0))
              = (if P then (-1 : ℂ) else 1) := by
          intro P _; split_ifs with hP
          · rw [show (Complex.I * (↑(Real.pi) : ℂ)) = (↑Real.pi * Complex.I) by ring,
              Complex.exp_pi_mul_I]
          · rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        rw [hpi (g.adj u w = true ∧ g.adj v w = true),
          hpi (pu = true ∧ g.adj v w = true),
          hpi (pv = true ∧ g.adj u w = true)]
        ring
      · rw [ite_eq_right hb, ite_eq_right hb]
        have hbv : (b w).val = 0 := by
          rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
          · rw [h]; rfl
          · exact absurd h hb
        rw [hbv]; simp
  · rw [dite_eq_right hw, dite_eq_right hw]
    have hnint : ¬ g.isInterior w := hw
    by_cases huv : w = u ∨ w = v
    · rw [ite_eq_left huv]
    · rw [ite_eq_right huv]
      -- boundary `w`: each region test carries `g.isInterior w`, which is false.
      simp only [hnint, and_false, ite_false, mul_one]

/-- Per-vertex `pivotLCgen` weight in **uniform** product form (no `u, v` special
    case), valid when `b u = b v = 0`: there `u, v` contribute `1` on both sides. -/
lemma vertexWeight_pivotLCgen_uniform (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) (b : Fin g.totalVertices → Fin 2) (hbu : b u = 0) (hbv : b v = 0)
    (w : Fin g.totalVertices) :
    vertexWeight (g.pivotLCgen u v pu pv) b w =
      ((if g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1)
        * (if pu = true ∧ g.adj v w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1)
        * (if pv = true ∧ g.adj u w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1))
        * vertexWeight g b w := by
  rw [vertexWeight_pivotLCgen]
  by_cases huv : w = u ∨ w = v
  · rw [ite_eq_left huv]
    -- at `u`/`v` the bit is `0`, so every `(-1)^{b w}` factor and `vertexWeight g`
    -- collapse to `1`.
    have hbw : b w = 0 := by rcases huv with h | h <;> rw [h] <;> assumption
    have hbwv : (b w).val = 0 := by rw [hbw]; rfl
    have hvw1 : vertexWeight g b w = 1 := by
      simp only [vertexWeight]
      by_cases hge : w.val ≥ m + n
      · rw [dite_eq_left hge, ite_eq_right (by rw [hbw]; decide)]
      · rw [dite_eq_right hge]
    rw [hvw1, hbwv]
    simp
  · rw [ite_eq_right huv]

/-- B∪C-region (resp. A∪C-region) `1`-bit counts coincide with `nbrCount g v`
    (resp. `nbrCount g u`) when `b u = b v = 0`, since `u ∉ N(u)`, `v ∉ N(v)`. -/
lemma vertexProd_pivotLCgen (g : ZXGraph m n) (u v : Fin g.totalVertices) (pu pv : Bool)
    (b : Fin g.totalVertices → Fin 2) (hbu : b u = 0) (hbv : b v = 0) :
    (∏ w, vertexWeight (g.pivotLCgen u v pu pv) b w) =
      (-1 : ℂ) ^ (cCount g u v b)
        * (if pu = true then (-1 : ℂ) ^ (nbrCount g v b) else 1)
        * (if pv = true then (-1 : ℂ) ^ (nbrCount g u b) else 1)
        * (∏ w, vertexWeight g b w) := by
  rw [show (∏ w, vertexWeight (g.pivotLCgen u v pu pv) b w)
      = ∏ w, ((if g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1)
        * (if pu = true ∧ g.adj v w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1)
        * (if pv = true ∧ g.adj u w = true ∧ g.isInterior w
          then (-1 : ℂ) ^ (b w).val else 1))
        * vertexWeight g b w from
      Finset.prod_congr rfl (fun w _ => vertexWeight_pivotLCgen_uniform g u v pu pv b hbu hbv w)]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  -- the three sign products
  have hC : (∏ w, if g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
        then (-1 : ℂ) ^ (b w).val else 1) = (-1) ^ (cCount g u v b) := by
    rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum, cCount, Finset.card_filter]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hP : g.adj u w = true ∧ g.adj v w = true ∧ g.isInterior w
    · rw [ite_eq_left hP]
      by_cases hb : b w = 1
      · rw [ite_eq_left ⟨hP.1, hP.2.1, hP.2.2, hb⟩, hb]; rfl
      · have : (b w).val = 0 := by
          rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
          · rw [h]; rfl
          · exact absurd h hb
        rw [this, ite_eq_right (by tauto)]
    · rw [ite_eq_right hP, ite_eq_right (by tauto)]
  have hregion : ∀ (flag : Bool) (z : Fin g.totalVertices),
      (∏ w, if flag = true ∧ g.adj z w = true ∧ g.isInterior w
        then (-1 : ℂ) ^ (b w).val else 1)
        = (if flag = true then (-1 : ℂ) ^ (nbrCount g z b) else 1) := by
    intro flag z
    by_cases hflag : flag = true
    · rw [ite_eq_left hflag]
      rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum, nbrCount, Finset.card_filter]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hP : g.adj z w = true ∧ g.isInterior w
      · rw [ite_eq_left ⟨hflag, hP.1, hP.2⟩]
        by_cases hb : b w = 1
        · rw [ite_eq_left ⟨hP.1, hP.2, hb⟩, hb]; rfl
        · have : (b w).val = 0 := by
            rcases Fin.exists_fin_two.mp ⟨b w, rfl⟩ with h | h
            · rw [h]; rfl
            · exact absurd h hb
          rw [this, ite_eq_right (by tauto)]
      · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    · rw [ite_eq_right hflag]
      refine Finset.prod_eq_one (fun w _ => ?_)
      rw [ite_eq_right (by tauto)]
  rw [hC, hregion pu v, hregion pv u]

/-- **General-Pauli g-side `(b u, b v)`-fiber joint sum.** For an adjacent
    interior pair `u ≠ v` with Pauli (`0`/`π`) phases (flags `pu`, `pv`) and
    interior neighbourhoods, the joint `(b u, b v)`-fiber sum of `assignWeight g`
    collapses to `(1 + X + Y - X·Y)·aw(g, b_00)` where `X = s_u·(-1)^{N_u}`,
    `Y = s_v·(-1)^{N_v}`, `s = (if α = π then -1 else 1)` are the Pauli signs. -/
lemma gside_joint_fiber_gen (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v) (pu pv : Bool)
    (hphu : g.phase (interiorIndex g u hu) = if pu then Real.pi else 0)
    (hphv : g.phase (interiorIndex g v hv) = if pv then Real.pi else 0)
    (huv : u ≠ v) (hadj : g.adj u v = true)
    (hnbu : allNeighboursInterior g u) (hnbv : allNeighboursInterior g v)
    (b : Fin g.totalVertices → Fin 2) :
    (∑ a : Fin 2, ∑ c : Fin 2,
        assignWeight g (Function.update (Function.update b u a) v c))
      = (1 + (if pu then (-1 : ℂ) else 1) * (-1) ^ (nbrCount g u (Function.update b v 0))
          + (if pv then (-1 : ℂ) else 1) * (-1) ^ (nbrCount g v (Function.update b u 0))
          - (if pu then (-1 : ℂ) else 1) * (-1) ^ (nbrCount g u (Function.update b v 0))
            * ((if pv then (-1 : ℂ) else 1) * (-1) ^ (nbrCount g v (Function.update b u 0))))
        * assignWeight g (Function.update (Function.update b u 0) v 0) := by
  set A := assignWeight g (Function.update (Function.update b u 0) v 0) with hA
  set su : ℂ := if pu then (-1 : ℂ) else 1 with hsu
  set sv : ℂ := if pv then (-1 : ℂ) else 1 with hsv
  set Nu := nbrCount g u (Function.update b v 0) with hNu
  set Nv := nbrCount g v (Function.update b u 0) with hNv
  have hcomm : ∀ (a c : Fin 2),
      Function.update (Function.update b u a) v c
        = Function.update (Function.update b v c) u a := by
    intro a c; rw [Function.update_comm huv]
  have hu1 : ∀ c : Fin 2,
      assignWeight g (Function.update (Function.update b v c) u 1)
        = su * (-1) ^ (nbrCount g u (Function.update b v c))
            * assignWeight g (Function.update (Function.update b v c) u 0) :=
    fun c => assignWeight_update_ratio_pauli g u hu pu hphu (Function.update b v c) hnbu
  have hv1 :
      assignWeight g (Function.update (Function.update b u 0) v 1)
        = sv * (-1) ^ (nbrCount g v (Function.update b u 0))
            * assignWeight g (Function.update (Function.update b u 0) v 0) :=
    assignWeight_update_ratio_pauli g v hv pv hphv (Function.update b u 0) hnbv
  have e00 : assignWeight g (Function.update (Function.update b u 0) v 0) = A := rfl
  have e01 : assignWeight g (Function.update (Function.update b u 0) v 1)
      = sv * (-1) ^ Nv * A := by rw [hv1]
  have e10 : assignWeight g (Function.update (Function.update b u 1) v 0)
      = su * (-1) ^ Nu * A := by
    rw [hcomm 1 0, hu1 0, ← hNu, ← hcomm 0 0]
  have hincr : nbrCount g u (Function.update b v 1)
      = nbrCount g u (Function.update b v 0) + 1 :=
    nbrCount_update_neighbour g u v b hadj hv
  have e11 : assignWeight g (Function.update (Function.update b u 1) v 1)
      = -(su * (-1) ^ Nu * (sv * (-1) ^ Nv * A)) := by
    rw [hcomm 1 1, hu1 1]
    rw [show nbrCount g u (Function.update b v 1) = Nu + 1 by rw [hincr, hNu]]
    rw [← hcomm 0 1, hv1]
    rw [pow_succ]; ring
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [e00, e01, e10, e11]
  ring

/-- The general-Pauli pivot weight is independent of the `u, v` bits (they are
    isolated and phase-zeroed in `pivotLCgen`), so depends only on the bits off
    `{u, v}`. -/
lemma assignWeight_pivotLCgen_indep (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (pu pv : Bool) (b1 b2 : Fin g.totalVertices → Fin 2)
    (hagree : ∀ w, w ≠ u → w ≠ v → b1 w = b2 w) :
    assignWeight (g.pivotLCgen u v pu pv) b1 = assignWeight (g.pivotLCgen u v pu pv) b2 := by
  have hvwu : ∀ (b : Fin g.totalVertices → Fin 2),
      vertexWeight (g.pivotLCgen u v pu pv) b u = 1 := by
    intro b; rw [vertexWeight_pivotLCgen, ite_eq_left (Or.inl rfl)]
  have hvwv : ∀ (b : Fin g.totalVertices → Fin 2),
      vertexWeight (g.pivotLCgen u v pu pv) b v = 1 := by
    intro b; rw [vertexWeight_pivotLCgen, ite_eq_left (Or.inr rfl)]
  have hvw : (∏ w, vertexWeight (g.pivotLCgen u v pu pv) b1 w)
      = (∏ w, vertexWeight (g.pivotLCgen u v pu pv) b2 w) := by
    refine Finset.prod_congr rfl (fun w _ => ?_)
    by_cases hwu : w = u
    · rw [hwu, hvwu b1, hvwu b2]
    · by_cases hwv : w = v
      · rw [hwv, hvwv b1, hvwv b2]
      · rw [vertexWeight_pivotLCgen, vertexWeight_pivotLCgen, hagree w hwu hwv,
          vertexWeight_congr g b1 b2 w (hagree w hwu hwv)]
  have hef : ∀ p : Fin g.totalVertices × Fin g.totalVertices,
      edgeFactor (g.pivotLCgen u v pu pv) b1 p = edgeFactor (g.pivotLCgen u v pu pv) b2 p := by
    intro p
    by_cases hp : p.1 = u ∨ p.2 = u ∨ p.1 = v ∨ p.2 = v
    · have hadj : (g.pivotLCgen u v pu pv).adj p.1 p.2 = false := by
        show (g.pivotLC u v).adj p.1 p.2 = false
        rw [ZXGraph.pivotLC_adj, ite_eq_left (by tauto)]
      rw [edgeFactor, edgeFactor, ite_eq_right (by rw [hadj]; simp),
        ite_eq_right (by rw [hadj]; simp)]
    · have h1u : p.1 ≠ u := fun h => hp (Or.inl h)
      have h2u : p.2 ≠ u := fun h => hp (Or.inr (Or.inl h))
      have h1v : p.1 ≠ v := fun h => hp (Or.inr (Or.inr (Or.inl h)))
      have h2v : p.2 ≠ v := fun h => hp (Or.inr (Or.inr (Or.inr h)))
      exact edgeFactor_congr (g.pivotLCgen u v pu pv) b1 b2 p
        (hagree p.1 h1u h1v) (hagree p.2 h2u h2v)
  rw [assignWeight, assignWeight, hvw]
  congr 1
  exact Finset.prod_congr rfl (fun p _ => hef p)

/-- The `(b u, b v)`-fiber sum of the **pivotLCgen-side** weight is four times its
    (bit-independent) base value. -/
lemma pivot_fiber_sum_gen (g : ZXGraph m n) (u v : Fin g.totalVertices) (pu pv : Bool)
    (b : Fin g.totalVertices → Fin 2) :
    (∑ a : Fin 2, ∑ c : Fin 2,
        assignWeight (g.pivotLCgen u v pu pv) (Function.update (Function.update b u a) v c))
      = 4 * assignWeight (g.pivotLCgen u v pu pv)
          (Function.update (Function.update b u 0) v 0) := by
  have key : ∀ a c : Fin 2,
      assignWeight (g.pivotLCgen u v pu pv) (Function.update (Function.update b u a) v c)
        = assignWeight (g.pivotLCgen u v pu pv) (Function.update (Function.update b u 0) v 0) := by
    intro a c
    refine assignWeight_pivotLCgen_indep g u v pu pv _ _ (fun w hwu hwv => ?_)
    have l1 : Function.update (Function.update b u a) v c w = b w := by
      rw [Function.update_of_ne hwv]; exact Function.update_of_ne hwu _ _
    have l2 : Function.update (Function.update b u 0) v 0 w = b w := by
      rw [Function.update_of_ne hwv]; exact Function.update_of_ne hwu _ _
    exact l1.trans l2.symm
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [key 0 0, key 0 1, key 1 0, key 1 1]; ring

/-- The whole-assignment weight after `pivotLCgen`, **at a base with `b u = b v = 0`**,
    factors as the region-sign product, the (shared-with-`pivotLC`) edge-ratio
    product, and the `g`-side weight. -/
lemma assignWeight_pivotLCgen (g : ZXGraph m n) (u v : Fin g.totalVertices) (pu pv : Bool)
    (b : Fin g.totalVertices → Fin 2) (hbu : b u = 0) (hbv : b v = 0) :
    assignWeight (g.pivotLCgen u v pu pv) b =
      (-1 : ℂ) ^ (cCount g u v b)
        * (if pu = true then (-1 : ℂ) ^ (nbrCount g v b) else 1)
        * (if pv = true then (-1 : ℂ) ^ (nbrCount g u b) else 1)
        * (∏ p, pivotEdgeRatio g u v b p) * assignWeight g b := by
  rw [assignWeight, assignWeight, vertexProd_pivotLCgen g u v pu pv b hbu hbv]
  rw [show (∏ p : Fin (g.pivotLCgen u v pu pv).totalVertices ×
          Fin (g.pivotLCgen u v pu pv).totalVertices, edgeFactor (g.pivotLCgen u v pu pv) b p)
      = (∏ p, pivotEdgeRatio g u v b p) * ∏ p, edgeFactor g b p from ?_]
  · ring
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [pivotEdgeRatio, div_mul_cancel₀ _ (edgeFactor_ne_zero g b p)]
    rfl

/-- **General-Pauli two-bit Gauss kernel.** With Pauli signs `su = (if pu then -1
    else 1)` (likewise `sv`), the four-term joint sum collapses to a global
    `(-1)^{p_u p_v}` scalar times `2·(-1)^{N_u N_v + p_u N_v + p_v N_u}` — i.e. the
    `p_u p_v` cross term factors out as a constant. -/
lemma pivot_bv_kernel_pauli (pu pv : Bool) (Nu Nv : ℕ) :
    let su : ℂ := if pu then (-1 : ℂ) else 1
    let sv : ℂ := if pv then (-1 : ℂ) else 1
    (1 + su * (-1) ^ Nu + sv * (-1) ^ Nv - su * (-1) ^ Nu * (sv * (-1) ^ Nv))
      = 2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1)
          * ((-1) ^ (Nu * Nv)
            * (if pu = true then (-1 : ℂ) ^ Nv else 1)
            * (if pv = true then (-1 : ℂ) ^ Nu else 1)) := by
  intro su sv
  -- `su·(-1)^Nu = (-1)^{Nu + qu}` with `qu = (if pu then 1 else 0)`.
  have hsu : su * (-1) ^ Nu = (-1 : ℂ) ^ (Nu + (if pu then 1 else 0)) := by
    cases pu with
    | false => simp [su]
    | true => simp only [su, ite_true]; rw [pow_add]; ring
  have hsv : sv * (-1) ^ Nv = (-1 : ℂ) ^ (Nv + (if pv then 1 else 0)) := by
    cases pv with
    | false => simp [sv]
    | true => simp only [sv, ite_true]; rw [pow_add]; ring
  rw [hsu, hsv, pivot_bv_kernel (Nu + (if pu then 1 else 0)) (Nv + (if pv then 1 else 0))]
  -- expand the exponent product and split the `(-1)`-powers
  rw [show (Nu + (if pu then 1 else 0)) * (Nv + (if pv then 1 else 0))
      = Nu * Nv + (if pu then 1 else 0) * Nv + ((if pv then 1 else 0) * Nu
          + (if pu then 1 else 0) * (if pv then 1 else 0)) by ring]
  rw [pow_add, pow_add, pow_add]
  cases pu <;> cases pv <;> simp

theorem pivotLCgen_preserves (g : ZXGraph m n) (u v : Fin g.totalVertices)
    (hu : g.isInterior u) (hv : g.isInterior v) (pu pv : Bool)
    (hadj : g.adj u v = true)
    (hphu : g.phase (interiorIndex g u hu) = if pu then Real.pi else 0)
    (hphv : g.phase (interiorIndex g v hv) = if pv then Real.pi else 0)
    (hnbu : allNeighboursInterior g u) (hnbv : allNeighboursInterior g v) :
    GraphEquiv (graphDenote (g.pivotLCgen u v pu pv)) (graphDenote g) := by
  have huv : u ≠ v := by rintro rfl; rw [g.adj_irrefl] at hadj; exact Bool.noConfusion hadj
  refine ⟨2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p,
    mul_ne_zero (mul_ne_zero two_ne_zero (by cases pu <;> cases pv <;> simp))
      (pivotEdgeMag_prod_ne_zero g u v), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  simp only [graphDenote, Matrix.of_apply]
  rw [Finset.mul_sum]
  set eu := Equiv.piSplitAt u (fun _ : Fin g.totalVertices => Fin 2) with heu
  refine Eq.trans (Equiv.sum_comp eu.symm
      (fun b => (if compatible (g.pivotLCgen u v pu pv) i j b then (1 : ℂ) else 0)
        * assignWeight (g.pivotLCgen u v pu pv) b)).symm ?_
  refine Eq.trans ?_ (Equiv.sum_comp eu.symm
      (fun b => (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
        ((if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b)))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  set ev := Equiv.piSplitAt (⟨v, huv.symm⟩ : { j // j ≠ u })
    (fun _ : { j // j ≠ u } => Fin 2) with hev
  have hLre : ∀ a : Fin 2,
      (∑ b', (if compatible (g.pivotLCgen u v pu pv) i j (eu.symm (a, b')) then (1 : ℂ) else 0)
          * assignWeight (g.pivotLCgen u v pu pv) (eu.symm (a, b')))
        = ∑ c : Fin 2, ∑ b'',
            (if compatible (g.pivotLCgen u v pu pv) i j (eu.symm (a, ev.symm (c, b'')))
              then (1 : ℂ) else 0)
            * assignWeight (g.pivotLCgen u v pu pv) (eu.symm (a, ev.symm (c, b''))) := by
    intro a
    rw [← Equiv.sum_comp ev.symm
      (fun b' => (if compatible (g.pivotLCgen u v pu pv) i j (eu.symm (a, b')) then (1 : ℂ) else 0)
        * assignWeight (g.pivotLCgen u v pu pv) (eu.symm (a, b'))), Fintype.sum_prod_type]
  have hRre : ∀ a : Fin 2,
      (∑ b', (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
          ((if compatible g i j (eu.symm (a, b')) then (1 : ℂ) else 0)
            * assignWeight g (eu.symm (a, b'))))
        = ∑ c : Fin 2, ∑ b'',
            (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
            ((if compatible g i j (eu.symm (a, ev.symm (c, b''))) then (1 : ℂ) else 0)
              * assignWeight g (eu.symm (a, ev.symm (c, b'')))) := by
    intro a
    rw [← Equiv.sum_comp ev.symm
      (fun b' => (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
        ((if compatible g i j (eu.symm (a, b')) then (1 : ℂ) else 0)
          * assignWeight g (eu.symm (a, b')))), Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (fun a _ => hLre a), Finset.sum_congr rfl (fun a _ => hRre a)]
  have reorder : ∀ (H : Fin 2 → Fin 2 →
        ({ k : { j // j ≠ u } // k ≠ ⟨v, huv.symm⟩ } → Fin 2) → ℂ),
      (∑ a, ∑ c, ∑ b'', H a c b'') = ∑ b'', ∑ a, ∑ c, H a c b'' := by
    intro H
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm]
  rw [reorder (fun a c b'' =>
      (if compatible (g.pivotLCgen u v pu pv) i j (eu.symm (a, ev.symm (c, b'')))
        then (1 : ℂ) else 0)
        * assignWeight (g.pivotLCgen u v pu pv) (eu.symm (a, ev.symm (c, b'')))),
    reorder (fun a c b'' =>
      (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
      ((if compatible g i j (eu.symm (a, ev.symm (c, b''))) then (1 : ℂ) else 0)
        * assignWeight g (eu.symm (a, ev.symm (c, b'')))))]
  refine Finset.sum_congr rfl (fun b'' _ => ?_)
  set base := eu.symm ((0 : Fin 2), ev.symm ((0 : Fin 2), b'')) with hbase
  have heu_update : ∀ (a : Fin 2) (w : { j // j ≠ u } → Fin 2),
      eu.symm (a, w) = Function.update (eu.symm ((0 : Fin 2), w)) u a := by
    intro a w; funext k
    by_cases hku : k = u <;>
      simp [heu, Equiv.piSplitAt_symm_apply, hku, Function.update_apply]
  have hev_update : ∀ (c : Fin 2) (w : { k : { j // j ≠ u } // k ≠ ⟨v, huv.symm⟩ } → Fin 2),
      eu.symm ((0 : Fin 2), ev.symm (c, w))
        = Function.update (eu.symm ((0 : Fin 2), ev.symm ((0 : Fin 2), w))) v c := by
    intro c w; funext k
    by_cases hku : k = u
    · simp [heu, hev, Equiv.piSplitAt_symm_apply, hku, huv]
    · by_cases hkv : k = v
      · subst hkv
        have hsv : (⟨k, hku⟩ : { j // j ≠ u }) = ⟨k, huv.symm⟩ := rfl
        simp [heu, hev, Equiv.piSplitAt_symm_apply, hku, hsv]
      · have hsv : (⟨k, hku⟩ : { j // j ≠ u }) ≠ ⟨v, huv.symm⟩ :=
          fun h => hkv (congrArg Subtype.val h)
        simp [heu, hev, Equiv.piSplitAt_symm_apply, hku, hkv, hsv]
  have hsub : ∀ a c : Fin 2, eu.symm (a, ev.symm (c, b''))
      = Function.update (Function.update base u a) v c := by
    intro a c
    rw [heu_update, hev_update, hbase, Function.update_comm huv.symm]
  simp only [hsub]
  set b₀ := Function.update (Function.update base u 0) v 0 with hb₀
  have hb₀u : b₀ u = 0 := by rw [hb₀, Function.update_of_ne huv, Function.update_self]
  have hb₀v : b₀ v = 0 := by rw [hb₀, Function.update_self]
  have hcompat : ∀ a c : Fin 2,
      compatible g i j (Function.update (Function.update base u a) v c)
        ↔ compatible g i j b₀ := by
    intro a c
    rw [compatible_update g v hv, compatible_update g u hu,
      hb₀, compatible_update g v hv, compatible_update g u hu]
  have hcompat_pivot : ∀ a c : Fin 2,
      (if compatible (g.pivotLCgen u v pu pv) i j (Function.update (Function.update base u a) v c)
        then (1 : ℂ) else 0) = (if compatible g i j b₀ then (1 : ℂ) else 0) := by
    intro a c
    show (if compatible g i j (Function.update (Function.update base u a) v c) then (1 : ℂ) else 0)
      = (if compatible g i j b₀ then (1 : ℂ) else 0)
    exact if_congr (hcompat a c) rfl rfl
  have hcompat_g : ∀ a c : Fin 2,
      (if compatible g i j (Function.update (Function.update base u a) v c)
        then (1 : ℂ) else 0) = (if compatible g i j b₀ then (1 : ℂ) else 0) := by
    intro a c; exact if_congr (hcompat a c) rfl rfl
  have hLfac : (∑ x, ∑ x_1, (if compatible (g.pivotLCgen u v pu pv) i j
            (Function.update (Function.update base u x) v x_1) then (1 : ℂ) else 0)
          * assignWeight (g.pivotLCgen u v pu pv)
              (Function.update (Function.update base u x) v x_1))
        = (if compatible g i j b₀ then (1 : ℂ) else 0) *
            ∑ x, ∑ x_1, assignWeight (g.pivotLCgen u v pu pv)
              (Function.update (Function.update base u x) v x_1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hcompat_pivot x c]
  have hRfac : (∑ x, ∑ x_1,
          (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
          ((if compatible g i j (Function.update (Function.update base u x) v x_1)
            then (1 : ℂ) else 0)
            * assignWeight g (Function.update (Function.update base u x) v x_1)))
        = (2 * (if pu = true ∧ pv = true then (-1 : ℂ) else 1) * ∏ p, pivotEdgeMag g u v p) *
            (if compatible g i j b₀ then (1 : ℂ) else 0) *
            ∑ x, ∑ x_1, assignWeight g (Function.update (Function.update base u x) v x_1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [hcompat_g x c]; ring
  refine Eq.trans hLfac (Eq.trans ?_ hRfac.symm)
  rw [pivot_fiber_sum_gen g u v pu pv base,
    gside_joint_fiber_gen g u v hu hv pu pv hphu hphv huv hadj hnbu hnbv base]
  rw [show nbrCount g u (Function.update base v 0)
      = nbrCount g u b₀ from by
        rw [hb₀, Function.update_comm huv,
          nbrCount_update_self g u (Function.update base v 0) 0],
    show nbrCount g v (Function.update base u 0)
      = nbrCount g v b₀ from by
        rw [hb₀, nbrCount_update_self g v (Function.update base u 0) 0]]
  rw [pivot_bv_kernel_pauli pu pv (nbrCount g u b₀) (nbrCount g v b₀)]
  have hb₀u' := hb₀u; have hb₀v' := hb₀v
  rw [hb₀] at hb₀u' hb₀v' ⊢
  set bL := Function.update (Function.update base u 0) v 0 with hbL
  rw [show assignWeight (g.pivotLCgen u v pu pv) (Function.update (Function.update base u 0) v 0)
      = assignWeight (g.pivotLCgen u v pu pv) bL from rfl,
    assignWeight_pivotLCgen g u v pu pv bL hb₀u' hb₀v', pivotEdgeRatio_prod_split]
  -- assemble: cancel `cCount + ∑ edgeExp` via `pivot_sign_match`
  rw [show (-1 : ℂ) ^ (cCount g u v bL)
        * (if pu = true then (-1 : ℂ) ^ nbrCount g v bL else 1)
        * (if pv = true then (-1 : ℂ) ^ nbrCount g u bL else 1)
        * ((∏ p, pivotEdgeMag g u v p) * (-1) ^ (∑ p, pivotEdgeExp g u v bL p))
      = (∏ p, pivotEdgeMag g u v p)
          * (((-1 : ℂ) ^ (cCount g u v bL) * (-1) ^ (∑ p, pivotEdgeExp g u v bL p))
            * (if pu = true then (-1 : ℂ) ^ nbrCount g v bL else 1)
            * (if pv = true then (-1 : ℂ) ^ nbrCount g u bL else 1)) from by ring,
    pivot_sign_match g u v hnbu hnbv bL hb₀u' hb₀v']
  -- reduce the `(if pu∧pv …)` and per-flag `if`s to concrete signs, then `ring`.
  cases pu <;> cases pv <;>
    simp only [reduceCtorEq, reduceIte, and_self, and_true, true_and] <;>
    ring

end CatCrypt.Quantum.ZXGraph
