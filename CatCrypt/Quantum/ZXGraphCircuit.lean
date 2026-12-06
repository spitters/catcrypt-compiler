/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphBoundary
public import CatCrypt.Quantum.QCircuit
public import CatCrypt.Quantum.GateUnitarity

/-!
# From a circuit to a graph-like ZX graph

`ZXGraph.toZXDiagram` is the only map between the graph and tree
representations, and it points the wrong way, so the denotational soundness
results over `ZXGraph` — local complementation, the pivot, the boundary
extension — apply to graphs nobody can build from a circuit. This module builds
the arrow that closes that gap.

## The construction

A circuit is folded left to right over a `Builder`, which carries the graph as
natural-number-indexed adjacency together with a *frontier*: the interior vertex
currently carrying each wire. Every output boundary vertex is joined by exactly
one Hadamard edge to its frontier vertex (`outClean`), so each gate is a local
edit at the output boundary.

Indices follow `graphDenote`: inputs occupy `[0, n)`, outputs `[n, 2n)`, interior
vertices `[2n, 2n + numI)`. `graphDenote` pins input vertex `k` to the `k`-th bit
of the column index, little-endian, while `QCircuit.embedGate1` places qubit `q`
at bit `n - 1 - q`; `inVtx` and `outVtx` carry that reversal, so the
faithfulness statement needs no bit-reversal permutation.

Every edge of a `ZXGraph` is a Hadamard edge and `H * H = 1`, so parity is the
design constraint: a Z-rotation is a phased vertex followed by a phase-`0` one,
an X-rotation is the mirror, and a Hadamard is a single phase-`0` vertex.

## Main definitions

* `inVtx`, `outVtx` — the boundary index of a qubit's input and output.
* `Builder` — the fold state: adjacency, phases, and the frontier.
* `Builder.seed` — the empty circuit's graph, one interior vertex per wire.
* `Builder.append`, `Builder.appendCross` — the one- and two-wire blocks.
* `Builder.circuitToGraph` — the translation, and `circuitToGraph_numInterior`
  its vertex count.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

/-! ## Boundary indices -/

/-- The input boundary vertex carrying qubit `q`. `graphDenote` reads input `k`
    as the `k`-th bit of the column index and `embedGate1` puts qubit `q` at bit
    `n - 1 - q`, so the two conventions differ by this reversal. -/
def inVtx (q : Fin n) : ℕ := n - 1 - q.val

/-- The output boundary vertex carrying qubit `q`. -/
def outVtx (q : Fin n) : ℕ := n + (n - 1 - q.val)

lemma inVtx_lt (q : Fin n) : inVtx q < n := by
  have := q.isLt; unfold inVtx; omega

lemma outVtx_lt (q : Fin n) : outVtx q < 2 * n := by
  have := q.isLt; unfold outVtx; omega

lemma n_le_outVtx (q : Fin n) : n ≤ outVtx q := by
  unfold outVtx; omega

lemma inVtx_ne_outVtx (q r : Fin n) : inVtx q ≠ outVtx r := by
  have h1 := inVtx_lt q
  have h2 := n_le_outVtx r
  omega

lemma inVtx_injective : Function.Injective (inVtx (n := n)) := by
  intro q r h
  have hq := q.isLt
  have hr := r.isLt
  refine Fin.ext ?_
  unfold inVtx at h
  omega

lemma outVtx_injective : Function.Injective (outVtx (n := n)) := by
  intro q r h
  have hq := q.isLt
  have hr := r.isLt
  refine Fin.ext ?_
  unfold outVtx at h
  omega

/-! ## The fold state -/

/-- The state of the fold from a circuit to a graph: `numI` interior vertices at
    indices `[2n, 2n + numI)`, a phase for each, a symmetric irreflexive
    adjacency on natural-number indices, and a frontier assigning to each wire
    the interior vertex that currently carries it.

    `outClean` is the invariant that makes each step provable locally: an output
    boundary vertex is adjacent to its frontier vertex and to nothing else. -/
structure Builder (n : ℕ) where
  /-- Interior vertices allocated so far. -/
  numI : ℕ
  /-- The interior vertex carrying each wire. -/
  frontier : Fin n → ℕ
  /-- The phase of each interior vertex, junk outside `[2n, 2n + numI)`. -/
  phase : ℕ → ℝ
  /-- Adjacency at natural-number indices. -/
  adj : ℕ → ℕ → Bool
  adj_symm : ∀ a b, adj a b = adj b a
  adj_irrefl : ∀ a, adj a a = false
  /-- No edge leaves the vertex range. -/
  adj_bounded : ∀ a b, adj a b = true → a < 2 * n + numI ∧ b < 2 * n + numI
  /-- The frontier is interior. -/
  frontier_interior : ∀ q, 2 * n ≤ frontier q ∧ frontier q < 2 * n + numI
  /-- Distinct wires have distinct frontier vertices. -/
  frontier_inj : Function.Injective frontier
  /-- Each output boundary vertex is adjacent to its frontier vertex alone. -/
  outClean : ∀ (q : Fin n) (a : ℕ), adj (outVtx q) a = true ↔ a = frontier q

namespace Builder

/-- The graph of the empty circuit: one interior vertex per wire, joined to that
    wire's input and output. Without it the input would be joined to the output
    by a single Hadamard edge and the empty circuit would denote `H^{⊗n}`. -/
def seedAdj (n : ℕ) (a b : ℕ) : Bool :=
  decide (∃ q : Fin n,
    (a = inVtx q ∧ b = 2 * n + q.val) ∨ (a = 2 * n + q.val ∧ b = inVtx q) ∨
      (a = outVtx q ∧ b = 2 * n + q.val) ∨ (a = 2 * n + q.val ∧ b = outVtx q))

lemma seedAdj_symm (n a b : ℕ) : seedAdj n a b = seedAdj n b a := by
  unfold seedAdj
  simp only [decide_eq_decide]
  constructor <;> rintro ⟨q, h⟩ <;> exact ⟨q, by tauto⟩

lemma seedAdj_irrefl (n a : ℕ) : seedAdj n a a = false := by
  unfold seedAdj
  simp only [decide_eq_false_iff_not]
  rintro ⟨q, h | h | h | h⟩ <;>
    · have h1 := inVtx_lt q
      have h2 := n_le_outVtx q
      have h3 := outVtx_lt q
      omega


lemma seedAdj_bounded (n a b : ℕ) (h : seedAdj n a b = true) :
    a < 2 * n + n ∧ b < 2 * n + n := by
  unfold seedAdj at h
  rw [decide_eq_true_eq] at h
  obtain ⟨q, hq⟩ := h
  have h1 := inVtx_lt q
  have h2 := outVtx_lt q
  have h3 := q.isLt
  rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

lemma seedAdj_out (n : ℕ) (q : Fin n) (a : ℕ) :
    seedAdj n (outVtx q) a = true ↔ a = 2 * n + q.val := by
  unfold seedAdj
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h4 := r.isLt
    have h5 := q.isLt
    unfold inVtx outVtx at hr
    rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  · intro h
    exact ⟨q, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩

/-- The graph of the empty circuit. -/
def seed (n : ℕ) : Builder n where
  numI := n
  frontier := fun q => 2 * n + q.val
  phase := fun _ => 0
  adj := seedAdj n
  adj_symm := seedAdj_symm n
  adj_irrefl := seedAdj_irrefl n
  adj_bounded := seedAdj_bounded n
  frontier_interior := fun q => ⟨by omega, by have := q.isLt; omega⟩
  frontier_inj := by
    intro q r h
    have hq := q.isLt
    have hr := r.isLt
    have h : 2 * n + q.val = 2 * n + r.val := h
    exact Fin.ext (by omega)
  outClean := seedAdj_out n

/-! ## Appending a spider to one wire -/

/-- The unordered pair `{a, b}` equals `{x, y}`. -/
def pairEq (a b x y : ℕ) : Bool := (a == x && b == y) || (a == y && b == x)

@[simp] lemma pairEq_comm (a b x y : ℕ) : pairEq a b x y = pairEq b a x y := by
  unfold pairEq
  cases h1 : a == x <;> cases h2 : a == y <;> cases h3 : b == x <;> cases h4 : b == y <;> rfl

lemma pairEq_true {a b x y : ℕ} (h : pairEq a b x y = true) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  unfold pairEq at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  exact h

lemma pairEq_self_false {a x y : ℕ} (hxy : x ≠ y) : pairEq a a x y = false := by
  unfold pairEq
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  by_cases h : a = x
  · exact ⟨Or.inr (by rw [h]; exact hxy), Or.inl (by rw [h]; exact hxy)⟩
  · exact ⟨Or.inl h, Or.inr h⟩

lemma frontier_ne_fresh (B : Builder n) (q : Fin n) :
    B.frontier q ≠ 2 * n + B.numI := by
  have := (B.frontier_interior q).2; omega

lemma outVtx_ne_frontier (B : Builder n) (q r : Fin n) :
    outVtx q ≠ B.frontier r := by
  have h1 := outVtx_lt q
  have h2 := (B.frontier_interior r).1
  omega

lemma outVtx_ne_fresh (B : Builder n) (q : Fin n) :
    outVtx q ≠ 2 * n + B.numI := by
  have := outVtx_lt q; omega

/-- Adjacency after appending a fresh vertex `w = 2n + numI` to wire `q`: the
    edge from the output to the old frontier is replaced by the path
    `frontier — w — output`. -/
def appendAdj (B : Builder n) (q : Fin n) (a b : ℕ) : Bool :=
  if pairEq a b (outVtx q) (B.frontier q) then false
  else if pairEq a b (B.frontier q) (2 * n + B.numI) ||
      pairEq a b (2 * n + B.numI) (outVtx q) then true
  else B.adj a b

lemma appendAdj_symm (B : Builder n) (q : Fin n) (a b : ℕ) :
    appendAdj B q a b = appendAdj B q b a := by
  unfold appendAdj
  rw [pairEq_comm a b, pairEq_comm a b, pairEq_comm a b, B.adj_symm]

lemma appendAdj_irrefl (B : Builder n) (q : Fin n) (a : ℕ) :
    appendAdj B q a a = false := by
  unfold appendAdj
  rw [pairEq_self_false (outVtx_ne_frontier B q q),
    pairEq_self_false (frontier_ne_fresh B q),
    pairEq_self_false (fun h => outVtx_ne_fresh B q h.symm)]
  simpa using B.adj_irrefl a

lemma pairEq_iff (a b x y : ℕ) :
    pairEq a b x y = true ↔ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  unfold pairEq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-- Append a fresh vertex of phase `α` to wire `q`, moving the frontier onto
    it. -/
def append (B : Builder n) (q : Fin n) (α : ℝ) : Builder n where
  numI := B.numI + 1
  frontier := Function.update B.frontier q (2 * n + B.numI)
  phase := fun a => if a = 2 * n + B.numI then α else B.phase a
  adj := appendAdj B q
  adj_symm := appendAdj_symm B q
  adj_irrefl := appendAdj_irrefl B q
  adj_bounded := by
    intro a b hab
    unfold appendAdj at hab
    split_ifs at hab with h1 h2
    · have ho := outVtx_lt q
      have hf := (B.frontier_interior q).2
      rw [Bool.or_eq_true, pairEq_iff, pairEq_iff] at h2
      rcases h2 with (⟨ha, hb⟩ | ⟨ha, hb⟩) | (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> omega
    · have := B.adj_bounded a b hab; omega
  frontier_interior := by
    intro r
    by_cases h : r = q
    · subst h; rw [Function.update_self]; omega
    · rw [Function.update_of_ne h]
      have := B.frontier_interior r
      omega
  frontier_inj := by
    intro r₁ r₂ h
    by_cases h1 : r₁ = q <;> by_cases h2 : r₂ = q
    · rw [h1, h2]
    · rw [h1, Function.update_self, Function.update_of_ne h2] at h
      have := (B.frontier_interior r₂).2
      omega
    · rw [h2, Function.update_self, Function.update_of_ne h1] at h
      have := (B.frontier_interior r₁).2
      omega
    · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
      exact B.frontier_inj h
  outClean := by
    intro r a
    have hof : outVtx r ≠ B.frontier q := outVtx_ne_frontier B r q
    have hofq : outVtx q ≠ B.frontier q := outVtx_ne_frontier B q q
    have hff : B.frontier q ≠ 2 * n + B.numI := frontier_ne_fresh B q
    have hofresh : outVtx r ≠ 2 * n + B.numI := outVtx_ne_fresh B r
    unfold appendAdj
    by_cases h : r = q
    · subst h
      rw [Function.update_self]
      by_cases ha : a = B.frontier r
      · rw [ite_eq_left (by rw [pairEq_iff]; exact Or.inl ⟨rfl, ha⟩)]
        simp only [Bool.false_eq_true, false_iff]
        rw [ha]; exact hff
      · rw [ite_eq_right (by
          rw [pairEq_iff]
          rintro (⟨_, hb⟩ | ⟨hb, _⟩)
          · exact ha hb
          · exact hofq hb)]
        by_cases hw : a = 2 * n + B.numI
        · rw [ite_eq_left (by
            rw [Bool.or_eq_true, pairEq_iff, pairEq_iff]
            exact Or.inr (Or.inr ⟨rfl, hw⟩))]
          simp [hw]
        · rw [ite_eq_right (by
            rw [Bool.or_eq_true, pairEq_iff, pairEq_iff]
            rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | (⟨hb, _⟩ | ⟨_, hb⟩))
            · exact hofq hb
            · exact hofresh hb
            · exact hofresh hb
            · exact hw hb)]
          rw [B.outClean r a]
          exact ⟨fun hc => absurd hc ha, fun hc => absurd hc hw⟩
    · rw [Function.update_of_ne h]
      rw [ite_eq_right (by
        rw [pairEq_iff]
        rintro (⟨hb, _⟩ | ⟨hb, _⟩)
        · exact h (outVtx_injective hb)
        · exact hof hb)]
      rw [ite_eq_right (by
        rw [Bool.or_eq_true, pairEq_iff, pairEq_iff]
        rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | (⟨hb, _⟩ | ⟨hb, _⟩))
        · exact hof hb
        · exact hofresh hb
        · exact hofresh hb
        · exact h (outVtx_injective hb))]
      exact B.outClean r a

/-! ## Joining two interior vertices

An edge between two interior vertices leaves every output boundary vertex's
neighbourhood alone, so `outClean` survives it untouched. The two-wire block is
therefore two `append`s followed by one such edge, and needs no case analysis of
its own. -/

/-- Adjacency with the edge `{u, v}` added. -/
def addEdgeAdj (B : Builder n) (u v : ℕ) (a b : ℕ) : Bool :=
  pairEq a b u v || B.adj a b

/-- Add an edge between two distinct interior vertices. -/
def addEdge (B : Builder n) (u v : ℕ) (huv : u ≠ v)
    (hu : 2 * n ≤ u ∧ u < 2 * n + B.numI) (hv : 2 * n ≤ v ∧ v < 2 * n + B.numI) :
    Builder n where
  numI := B.numI
  frontier := B.frontier
  phase := B.phase
  adj := addEdgeAdj B u v
  adj_symm := by
    intro a b
    unfold addEdgeAdj
    rw [pairEq_comm a b, B.adj_symm]
  adj_irrefl := by
    intro a
    unfold addEdgeAdj
    rw [pairEq_self_false huv, B.adj_irrefl]
    rfl
  adj_bounded := by
    intro a b hab
    unfold addEdgeAdj at hab
    rw [Bool.or_eq_true] at hab
    rcases hab with hp | hp
    · rw [pairEq_iff] at hp
      rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    · exact B.adj_bounded a b hp
  frontier_interior := B.frontier_interior
  frontier_inj := B.frontier_inj
  outClean := by
    intro r a
    have hor := outVtx_lt r
    unfold addEdgeAdj
    rw [Bool.or_eq_true, pairEq_iff,
      show ((outVtx r = u ∧ a = v) ∨ (outVtx r = v ∧ a = u)) = False from
        propext ⟨by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega, False.elim⟩,
      false_or]
    exact B.outClean r a

/-! ## The two-wire block -/

@[simp] lemma append_numI (B : Builder n) (q : Fin n) (α : ℝ) :
    (B.append q α).numI = B.numI + 1 := rfl

/-- Append a fresh phase-`0` vertex to each of `c` and `t` and join the two: two
    `append`s and the edge between the vertices they created. -/
def appendCross (B : Builder n) (c t : Fin n) (_hct : c ≠ t) : Builder n :=
  ((B.append c 0).append t 0).addEdge (2 * n + B.numI) (2 * n + B.numI + 1)
    (by omega)
    (by rw [append_numI, append_numI]; exact ⟨by omega, by omega⟩)
    (by rw [append_numI, append_numI]; exact ⟨by omega, by omega⟩)

@[simp] lemma appendCross_numI (B : Builder n) (c t : Fin n) (hct : c ≠ t) :
    (B.appendCross c t hct).numI = B.numI + 2 := rfl

/-- The graph a `Builder` describes. -/
def toGraph (B : Builder n) : ZXGraph n n where
  numInterior := B.numI
  phase := fun i => B.phase (2 * n + i.val)
  adj := fun i j => B.adj i.val j.val
  adj_symm := fun i j => B.adj_symm i.val j.val
  adj_irrefl := fun i => B.adj_irrefl i.val

@[simp] lemma toGraph_numInterior (B : Builder n) :
    (toGraph B).numInterior = B.numI := rfl

@[simp] lemma toGraph_totalVertices (B : Builder n) :
    (toGraph B).totalVertices = 2 * n + B.numI := by
  simp only [ZXGraph.totalVertices, toGraph_numInterior]; omega

@[simp] lemma toGraph_adj (B : Builder n) (i j : Fin (toGraph B).totalVertices) :
    (toGraph B).adj i j = B.adj i.val j.val := rfl


/-! ## The per-gate blocks

Every edge is a Hadamard edge, so a single appended spider is `H · Z(α)`: a
Hadamard is one phase-`0` vertex, a Z-rotation is a phased vertex followed by a
phase-`0` one, and an X-rotation is the mirror. `CNOT` places its two parity
vertices asymmetrically — one on the target before the cross, one on the control
after — which is `CNOT = H_t · CZ · H_t`; placing them symmetrically would give
`CZ · H_t` and is the trap. A degenerate two-qubit gate embeds as the identity
and emits nothing. -/

open CatCrypt.Quantum.QCircuit in
/-- The block a gate contributes to the fold. -/
def gateBlock : Gate n → Builder n → Builder n
  | .H q, B => B.append q 0
  | .Z q, B => (B.append q Real.pi).append q 0
  | .S q, B => (B.append q (Real.pi / 2)).append q 0
  | .T q, B => (B.append q (Real.pi / 4)).append q 0
  | .Tdg q, B => (B.append q (-(Real.pi / 4))).append q 0
  | .Rz q θ, B => (B.append q θ).append q 0
  | .RzQ q a, B => (B.append q (PiLin.toReal a)).append q 0
  | .X q, B => (B.append q 0).append q Real.pi
  | .Y q, B => (B.append q Real.pi).append q Real.pi
  | .CZ c t, B => if h : c = t then B else ((B.appendCross c t h).append c 0).append t 0
  | .CNOT c t, B => if h : c = t then B else ((B.append t 0).appendCross c t h).append c 0

open CatCrypt.Quantum.QCircuit in
/-- Fold a circuit into the builder, head gate first. -/
def buildCircuit : Circuit n → Builder n → Builder n
  | .empty, B => B
  | .gate g c, B => buildCircuit c (gateBlock g B)
  | .seq c₁ c₂, B => buildCircuit c₂ (buildCircuit c₁ B)

open CatCrypt.Quantum.QCircuit in
/-- **The graph of a circuit.** -/
def circuitToGraph (c : Circuit n) : ZXGraph n n := (buildCircuit c (seed n)).toGraph

/-! ## How many vertices the translation uses -/

open CatCrypt.Quantum.QCircuit in
/-- Interior vertices a gate's block adds. -/
def gateCost : Gate n → ℕ
  | .H _ => 1
  | .X _ => 2
  | .Y _ => 2
  | .Z _ => 2
  | .S _ => 2
  | .T _ => 2
  | .Tdg _ => 2
  | .Rz _ _ => 2
  | .RzQ _ _ => 2
  | .CNOT c t => if c = t then 0 else 4
  | .CZ c t => if c = t then 0 else 4

open CatCrypt.Quantum.QCircuit in
/-- Interior vertices a circuit's translation adds. -/
def circuitCost : Circuit n → ℕ
  | .empty => 0
  | .gate g c => gateCost g + circuitCost c
  | .seq c₁ c₂ => circuitCost c₁ + circuitCost c₂

open CatCrypt.Quantum.QCircuit in
@[simp] lemma gateBlock_numI (g : Gate n) (B : Builder n) :
    (gateBlock g B).numI = B.numI + gateCost g := by
  cases g with
  | CNOT c t =>
    show (if h : c = t then B else ((B.append t 0).appendCross c t h).append c 0).numI
      = B.numI + (if c = t then 0 else 4)
    split_ifs with h
    · omega
    · simp only [append_numI, appendCross_numI]
  | CZ c t =>
    show (if h : c = t then B else ((B.appendCross c t h).append c 0).append t 0).numI
      = B.numI + (if c = t then 0 else 4)
    split_ifs with h
    · omega
    · simp only [append_numI, appendCross_numI]
  | _ => simp only [gateBlock, gateCost, append_numI]

open CatCrypt.Quantum.QCircuit in
@[simp] lemma buildCircuit_numI (c : Circuit n) (B : Builder n) :
    (buildCircuit c B).numI = B.numI + circuitCost c := by
  induction c generalizing B with
  | empty => simp [buildCircuit, circuitCost]
  | gate g c ih => rw [buildCircuit, ih, gateBlock_numI, circuitCost]; omega
  | seq c₁ c₂ ih₁ ih₂ => rw [buildCircuit, ih₂, ih₁, circuitCost]; omega

open CatCrypt.Quantum.QCircuit in
/-- The translation of a circuit has `n` seed vertices plus its cost. -/
@[simp] lemma circuitToGraph_numInterior (c : Circuit n) :
    (circuitToGraph c).numInterior = n + circuitCost c := by
  rw [circuitToGraph, toGraph_numInterior, buildCircuit_numI]
  rfl


/-! ## The seed's denotation

The seed carries no phase, so its vertex product is `1` and its whole weight is
the product of its Hadamard edges: one from each input to its seed vertex and one
from each seed vertex to its output. Summing a seed vertex's bit out contracts
those two into `H * H = 1` on that wire, which is why the empty circuit denotes
the identity. -/

@[simp] lemma seed_phase (n : ℕ) (a : ℕ) : (seed n).phase a = 0 := rfl

@[simp] lemma toGraph_seed_phase (n : ℕ) (i : Fin (toGraph (seed n)).numInterior) :
    (toGraph (seed n)).phase i = 0 := rfl

/-- Every vertex of the seed weighs `1`: the interior ones carry phase `0` and
    the boundary ones carry none. -/
lemma vertexWeight_seed (n : ℕ)
    (b : Fin (toGraph (seed n)).totalVertices → Fin 2)
    (v : Fin (toGraph (seed n)).totalVertices) :
    vertexWeight (toGraph (seed n)) b v = 1 := by
  unfold vertexWeight
  split_ifs with h1 h2
  · simp only [toGraph_seed_phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  · rfl
  · rfl

/-- Hence the seed's assignment weight is its edge product alone. -/
lemma assignWeight_seed (n : ℕ)
    (b : Fin (toGraph (seed n)).totalVertices → Fin 2) :
    assignWeight (toGraph (seed n)) b =
      ∏ p : Fin (toGraph (seed n)).totalVertices × Fin (toGraph (seed n)).totalVertices,
        edgeFactor (toGraph (seed n)) b p := by
  rw [assignWeight,
    Finset.prod_congr rfl (fun v _ => vertexWeight_seed n b v), Finset.prod_const_one,
    one_mul]


/-- The edge product is a product over the ordered adjacent pairs alone. This is
    the form every step lemma works in: the factors that are `1` are dropped
    before any graph-specific reasoning starts. -/
lemma prod_edgeFactor_eq_filter {m k : ℕ} (g : ZXGraph m k)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin g.totalVertices × Fin g.totalVertices =>
          p.1.val < p.2.val ∧ g.adj p.1 p.2 = true),
        hadamardMatrix (b p.1) (b p.2) := by
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun p _ => by
    unfold edgeFactor
    rfl

/-- Oriented form of the seed's adjacency: the edges with `a < b` are exactly
    one from each input and one from each output to that wire's seed vertex. -/
lemma seedAdj_lt_iff (n a b : ℕ) :
    (a < b ∧ seedAdj n a b = true) ↔
      ∃ q : Fin n, b = 2 * n + q.val ∧ (a = inVtx q ∨ a = outVtx q) := by
  unfold seedAdj
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, q, hq⟩
    have h1 := inVtx_lt q
    have h2 := n_le_outVtx q
    have h3 := outVtx_lt q
    refine ⟨q, ?_, ?_⟩ <;>
      rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  · rintro ⟨q, hb, ha | ha⟩
    · have h1 := inVtx_lt q
      exact ⟨by omega, q, Or.inl ⟨ha, hb⟩⟩
    · have h3 := outVtx_lt q
      exact ⟨by omega, q, Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))⟩

@[simp] lemma seed_numI (n : ℕ) : (seed n).numI = n := rfl

/-- The input vertex of wire `q` in the seed graph. -/
def seedIn (n : ℕ) (q : Fin n) : Fin (toGraph (seed n)).totalVertices :=
  ⟨inVtx q, by
    have := inVtx_lt q
    simp only [toGraph_totalVertices, seed_numI]
    omega⟩

/-- The output vertex of wire `q` in the seed graph. -/
def seedOut (n : ℕ) (q : Fin n) : Fin (toGraph (seed n)).totalVertices :=
  ⟨outVtx q, by
    have := outVtx_lt q
    simp only [toGraph_totalVertices, seed_numI]
    omega⟩

/-- The seed vertex of wire `q`, the interior vertex between its input and its
    output. -/
def seedMid (n : ℕ) (q : Fin n) : Fin (toGraph (seed n)).totalVertices :=
  ⟨2 * n + q.val, by
    have := q.isLt
    simp only [toGraph_totalVertices, seed_numI]
    omega⟩

/-- The seed's oriented edges, indexed by a wire and a side. -/
def seedEdge (n : ℕ) (x : Fin n × Fin 2) :
    Fin (toGraph (seed n)).totalVertices × Fin (toGraph (seed n)).totalVertices :=
  (if x.2 = 0 then seedIn n x.1 else seedOut n x.1, seedMid n x.1)

lemma seedEdge_mem (n : ℕ) (x : Fin n × Fin 2) :
    (seedEdge n x).1.val < (seedEdge n x).2.val ∧
      (toGraph (seed n)).adj (seedEdge n x).1 (seedEdge n x).2 = true := by
  have h1 := inVtx_lt x.1
  have h2 := outVtx_lt x.1
  have h3 := n_le_outVtx x.1
  refine ⟨?_, ?_⟩
  · unfold seedEdge seedIn seedOut seedMid
    split_ifs <;> simp <;> omega
  · rw [toGraph_adj]
    show seedAdj n _ _ = true
    rw [← decide_eq_true_eq (p := _ < _)] at *
    unfold seedEdge seedIn seedOut seedMid
    split_ifs <;>
      · rw [seedAdj]
        rw [decide_eq_true_eq]
        exact ⟨x.1, by tauto⟩

lemma seedEdge_injective (n : ℕ) : Function.Injective (seedEdge n) := by
  rintro ⟨q, s⟩ ⟨r, t⟩ h
  have hmid : (2 : ℕ) * n + q.val = 2 * n + r.val := congrArg (fun p => p.2.val) h
  have hqr : q = r := Fin.ext (by omega)
  subst hqr
  refine Prod.ext rfl ?_
  have hfst : ((if s = 0 then seedIn n q else seedOut n q) : Fin _).val =
      ((if t = 0 then seedIn n q else seedOut n q) : Fin _).val :=
    congrArg (fun p => p.1.val) h
  have h1 := inVtx_lt q
  have h3 := n_le_outVtx q
  fin_cases s <;> fin_cases t <;> simp_all [seedIn, seedOut] <;> omega

lemma seedEdge_surjective (n : ℕ)
    (p : Fin (toGraph (seed n)).totalVertices × Fin (toGraph (seed n)).totalVertices)
    (hp : p.1.val < p.2.val ∧ (toGraph (seed n)).adj p.1 p.2 = true) :
    ∃ x : Fin n × Fin 2, seedEdge n x = p := by
  obtain ⟨q, hb, ha⟩ := (seedAdj_lt_iff n p.1.val p.2.val).1 ⟨hp.1, hp.2⟩
  rcases ha with ha | ha
  · refine ⟨(q, 0), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp [seedEdge, seedIn, ha]
    · simp only [seedEdge, seedMid, hb]
  · refine ⟨(q, 1), Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · simp [seedEdge, seedOut, ha]
    · simp only [seedEdge, seedMid, hb]

/-- The seed's edge product, wire by wire. Each wire contributes the Hadamard
    factor from its input to its seed vertex and the one from its output to that
    same vertex; summing the seed vertex's bit out contracts the two. -/
lemma prod_edgeFactor_seed (n : ℕ)
    (b : Fin (toGraph (seed n)).totalVertices → Fin 2) :
    (∏ p : Fin (toGraph (seed n)).totalVertices × Fin (toGraph (seed n)).totalVertices,
        edgeFactor (toGraph (seed n)) b p) =
      ∏ q : Fin n, (hadamardMatrix (b (seedIn n q)) (b (seedMid n q)) *
        hadamardMatrix (b (seedOut n q)) (b (seedMid n q))) := by
  rw [prod_edgeFactor_eq_filter]
  have key :
      (∏ x : Fin n × Fin 2, hadamardMatrix (b (seedEdge n x).1) (b (seedEdge n x).2)) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin (toGraph (seed n)).totalVertices ×
            Fin (toGraph (seed n)).totalVertices =>
            p.1.val < p.2.val ∧ (toGraph (seed n)).adj p.1 p.2 = true),
          hadamardMatrix (b p.1) (b p.2) :=
    Finset.prod_nbij (seedEdge n)
      (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, seedEdge_mem n x⟩)
      (fun x _ y _ h => seedEdge_injective n h)
      (fun p hp => by
        obtain ⟨x, hx⟩ := seedEdge_surjective n p (Finset.mem_filter.1 hp).2
        exact ⟨x, Finset.mem_coe.2 (Finset.mem_univ _), hx⟩)
      (fun _ _ => rfl)
  rw [← key, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun q _ => by rw [Fin.prod_univ_two]; rfl

/-! ## The empty circuit denotes the identity -/

/-- Summing a seed vertex's bit contracts the two Hadamard edges meeting it. -/
lemma sum_hadamard_mul_hadamard (a b : Fin 2) :
    (∑ x : Fin 2, hadamardMatrix a x * hadamardMatrix b x) = if a = b then 1 else 0 := by
  have h : (∑ x : Fin 2, hadamardMatrix a x * hadamardMatrix b x)
      = (hadamardMatrix * hadamardMatrix) a b := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [hadamardMatrix_symm b x]
  rw [h, hadamardMatrix_sq, Matrix.one_apply]

/-- The assignment pinning the seed's inputs to the bits of `j`, its outputs to
    the bits of `i`, and its seed vertices to `c`. -/
def seedAssign (n i j : ℕ) (c : Fin n → Fin 2) :
    Fin (toGraph (seed n)).totalVertices → Fin 2 := fun v =>
  if v.val < n then bitOf j v.val
  else if h2 : v.val < 2 * n then bitOf i (v.val - n)
  else c ⟨v.val - 2 * n, by
    have hv := v.isLt
    simp only [toGraph_totalVertices, seed_numI] at hv
    omega⟩

@[simp] lemma seedAssign_in (n i j : ℕ) (c : Fin n → Fin 2) (q : Fin n) :
    seedAssign n i j c (seedIn n q) = bitOf j (inVtx q) := by
  have h := inVtx_lt q
  unfold seedAssign
  rw [ite_eq_left (show (seedIn n q).val < n from h)]
  rfl

@[simp] lemma seedAssign_out (n i j : ℕ) (c : Fin n → Fin 2) (q : Fin n) :
    seedAssign n i j c (seedOut n q) = bitOf i (inVtx q) := by
  have h1 := n_le_outVtx q
  have h2 := outVtx_lt q
  have h3 : outVtx q - n = inVtx q := by unfold outVtx inVtx; omega
  simp only [seedAssign, seedOut, ite_eq_right (by omega : ¬ outVtx q < n),
    dite_eq_left (show outVtx q < 2 * n from h2), h3]

@[simp] lemma seedAssign_mid (n i j : ℕ) (c : Fin n → Fin 2) (q : Fin n) :
    seedAssign n i j c (seedMid n q) = c q := by
  have hq := q.isLt
  unfold seedAssign
  rw [ite_eq_right (by show ¬ 2 * n + q.val < n; omega : ¬ (seedMid n q).val < n),
    dite_eq_right (by show ¬ 2 * n + q.val < 2 * n; omega : ¬ (seedMid n q).val < 2 * n)]
  exact congrArg c (Fin.ext (by show 2 * n + q.val - 2 * n = q.val; omega))

lemma compatible_seedAssign (n : ℕ) (i j : Fin (2 ^ n)) (c : Fin n → Fin 2) :
    compatible (toGraph (seed n)) i j (seedAssign n i.val j.val c) := by
  constructor
  · intro k
    have hk := k.isLt
    simp only [seedAssign, ite_eq_left hk]
  · intro k
    have hk := k.isLt
    simp only [seedAssign, ite_eq_right (by omega : ¬ n + k.val < n),
      dite_eq_left (by omega : n + k.val < 2 * n)]
    congr 1
    omega

lemma seedAssign_of_compatible (n : ℕ) (i j : Fin (2 ^ n))
    (b : Fin (toGraph (seed n)).totalVertices → Fin 2)
    (hb : compatible (toGraph (seed n)) i j b) :
    seedAssign n i.val j.val (fun q => b (seedMid n q)) = b := by
  funext v
  have hv := v.isLt
  simp only [toGraph_totalVertices, seed_numI] at hv
  by_cases h1 : v.val < n
  · rw [seedAssign, ite_eq_left h1, ← hb.1 ⟨v.val, h1⟩]
  · by_cases h2 : v.val < 2 * n
    · rw [seedAssign, ite_eq_right h1, dite_eq_left h2, ← hb.2 ⟨v.val - n, by omega⟩]
      exact congrArg b (Fin.ext (by simp; omega))
    · rw [seedAssign, ite_eq_right h1, dite_eq_right h2]
      exact congrArg b (Fin.ext (by simp [seedMid]; omega))

/-- **The empty circuit denotes the identity.** Each wire's seed vertex carries
    two Hadamard edges, one to its input and one to its output; summing its bit
    contracts them to `H · H = 1`. -/
theorem graphDenote_seed (n : ℕ) : graphDenote (toGraph (seed n)) = 1 := by
  ext i j
  have hfactor : ∀ c : Fin n → Fin 2,
      assignWeight (toGraph (seed n)) (seedAssign n i.val j.val c) =
        ∏ q : Fin n, (hadamardMatrix (bitOf j.val (inVtx q)) (c q) *
          hadamardMatrix (bitOf i.val (inVtx q)) (c q)) := by
    intro c
    rw [assignWeight_seed, prod_edgeFactor_seed]
    exact Finset.prod_congr rfl fun q _ => by
      rw [seedAssign_in, seedAssign_out, seedAssign_mid]
  have hpin : (∑ b : Fin (toGraph (seed n)).totalVertices → Fin 2,
        (if compatible (toGraph (seed n)) i j b then (1 : ℂ) else 0) *
          assignWeight (toGraph (seed n)) b) =
      ∑ c : Fin n → Fin 2, assignWeight (toGraph (seed n)) (seedAssign n i.val j.val c) := by
    rw [show (∑ b : Fin (toGraph (seed n)).totalVertices → Fin 2,
          (if compatible (toGraph (seed n)) i j b then (1 : ℂ) else 0) *
            assignWeight (toGraph (seed n)) b) =
        ∑ b ∈ Finset.univ.filter (fun b => compatible (toGraph (seed n)) i j b),
          assignWeight (toGraph (seed n)) b from by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp]
    exact (Finset.sum_nbij' (seedAssign n i.val j.val) (fun b q => b (seedMid n q))
      (fun c _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, compatible_seedAssign n i j c⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c _ => funext fun q => seedAssign_mid n i.val j.val c q)
      (fun b hb => seedAssign_of_compatible n i j b (Finset.mem_filter.1 hb).2)
      (fun _ _ => rfl)).symm
  rw [graphDenote, Matrix.of_apply, hpin]
  simp only [hfactor]
  rw [show (∑ c : Fin n → Fin 2, ∏ q : Fin n,
        (hadamardMatrix (bitOf j.val (inVtx q)) (c q) *
          hadamardMatrix (bitOf i.val (inVtx q)) (c q))) =
      ∏ q : Fin n, ∑ x : Fin 2,
        (hadamardMatrix (bitOf j.val (inVtx q)) x *
          hadamardMatrix (bitOf i.val (inVtx q)) x) from by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]]
  simp only [sum_hadamard_mul_hadamard, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [ite_eq_right hij]
    have hne : ∃ q : Fin n, ¬ bitOf j.val (inVtx q) = bitOf i.val (inVtx q) := by
      by_contra hcon
      push Not at hcon
      refine hij (Fin.ext (eq_of_bitOf_eq i.isLt j.isLt fun k hk => ?_))
      have hq := hcon ⟨n - 1 - k, by omega⟩
      rw [show inVtx (⟨n - 1 - k, by omega⟩ : Fin n) = k from by unfold inVtx; simp; omega] at hq
      exact hq.symm
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right hq)

open CatCrypt.Quantum.QCircuit in
/-- The base case of faithfulness: the empty circuit's graph denotes the
    identity, which `circuitUnitaryN` also assigns to it. -/
theorem graphDenote_circuitToGraph_empty (n : ℕ) :
    graphDenote (circuitToGraph (n := n) Circuit.empty) = 1 :=
  graphDenote_seed n

/-! ## The edge product at natural-number indices

A step lemma compares two builders whose vertex counts differ, so their
`Fin`-indexed assignments have different types. Moving the edge product to ℕ
indices puts both in one index type, the same reason the adjacency itself is
ℕ-indexed. -/

/-- A vertex assignment as a function on ℕ, junk outside the vertex range. -/
def natAssign (B : Builder n) (b : Fin (toGraph B).totalVertices → Fin 2) : ℕ → Fin 2 :=
  fun a => if h : a < (toGraph B).totalVertices then b ⟨a, h⟩ else 0

@[simp] lemma natAssign_apply (B : Builder n)
    (b : Fin (toGraph B).totalVertices → Fin 2) (v : Fin (toGraph B).totalVertices) :
    natAssign B b v.val = b v := by
  rw [natAssign, dite_eq_left v.isLt]

/-- The builder's oriented edges, at ℕ indices. -/
def edgeSet (B : Builder n) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * n + B.numI) ×ˢ Finset.range (2 * n + B.numI)).filter
    fun p => p.1 < p.2 ∧ B.adj p.1 p.2 = true

/-- The range conditions are implied by adjacency, so membership is adjacency
    with an orientation. -/
@[simp] lemma mem_edgeSet (B : Builder n) (p : ℕ × ℕ) :
    p ∈ edgeSet B ↔ p.1 < p.2 ∧ B.adj p.1 p.2 = true := by
  rw [edgeSet, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_product.2 ?_, h⟩⟩
  obtain ⟨h1, h2⟩ := B.adj_bounded p.1 p.2 h.2
  exact ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2⟩

/-- The edge product at ℕ indices. -/
def edgeProd (B : Builder n) (b : ℕ → Fin 2) : ℂ :=
  ∏ p ∈ edgeSet B, hadamardMatrix (b p.1) (b p.2)

lemma prod_edgeFactor_eq_edgeProd (B : Builder n)
    (b : Fin (toGraph B).totalVertices → Fin 2) :
    (∏ p : Fin (toGraph B).totalVertices × Fin (toGraph B).totalVertices,
        edgeFactor (toGraph B) b p) = edgeProd B (natAssign B b) := by
  have hV : (toGraph B).totalVertices = 2 * n + B.numI := toGraph_totalVertices B
  rw [prod_edgeFactor_eq_filter, edgeProd, edgeSet]
  refine Finset.prod_nbij (fun p => (p.1.val, p.2.val)) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    obtain ⟨-, hlt, hadj⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, hlt, hadj⟩ <;>
      · rw [Finset.mem_range, ← hV]
        exact Fin.isLt _
  · rintro ⟨u₁, v₁⟩ - ⟨u₂, v₂⟩ - h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  · rintro ⟨a, c⟩ hp
    obtain ⟨hmem, hlt, hadj⟩ := Finset.mem_filter.1 hp
    obtain ⟨ha, hc⟩ := Finset.mem_product.1 hmem
    rw [Finset.mem_range, ← hV] at ha hc
    exact ⟨(⟨a, ha⟩, ⟨c, hc⟩), Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hlt, hadj⟩), rfl⟩
  · rintro ⟨u, v⟩ -
    rw [natAssign_apply, natAssign_apply]

lemma outVtx_lt_frontier (B : Builder n) (q r : Fin n) : outVtx q < B.frontier r := by
  have h1 := outVtx_lt q
  have h2 := (B.frontier_interior r).1
  omega

/-- The output's one edge, oriented. -/
lemma out_frontier_mem_edgeSet (B : Builder n) (q : Fin n) :
    (outVtx q, B.frontier q) ∈ edgeSet B :=
  (mem_edgeSet B _).2 ⟨outVtx_lt_frontier B q q, (B.outClean q (B.frontier q)).2 rfl⟩

/-- Appending to wire `q` replaces the output's single edge by a path through
    the fresh vertex. Every other edge is untouched, which is what lets a step
    lemma factor the two products against a shared remainder. -/
lemma edgeSet_append (B : Builder n) (q : Fin n) (α : ℝ) :
    edgeSet (B.append q α) =
      insert (B.frontier q, 2 * n + B.numI)
        (insert (outVtx q, 2 * n + B.numI)
          ((edgeSet B).erase (outVtx q, B.frontier q))) := by
  have hof : outVtx q < B.frontier q := outVtx_lt_frontier B q q
  have hfw : B.frontier q < 2 * n + B.numI := (B.frontier_interior q).2
  have how : outVtx q < 2 * n + B.numI := by omega
  have hadjE : ∀ a c : ℕ, (B.append q α).adj a c = appendAdj B q a c := fun _ _ => rfl
  ext p
  obtain ⟨a, c⟩ := p
  simp only [mem_edgeSet, Finset.mem_insert, Finset.mem_erase, Prod.mk.injEq]
  constructor
  · rintro ⟨hlt, hadj⟩
    rw [hadjE] at hadj
    unfold appendAdj at hadj
    split_ifs at hadj with h1 h2
    · rw [Bool.or_eq_true, pairEq_iff, pairEq_iff] at h2
      rcases h2 with (⟨ha, hc⟩ | ⟨ha, hc⟩) | (⟨ha, hc⟩ | ⟨ha, hc⟩)
      · exact Or.inl ⟨ha, hc⟩
      · omega
      · omega
      · exact Or.inr (Or.inl ⟨ha, hc⟩)
    · refine Or.inr (Or.inr ⟨?_, hlt, hadj⟩)
      rintro ⟨rfl, rfl⟩
      exact h1 ((pairEq_iff _ _ _ _).2 (Or.inl ⟨rfl, rfl⟩))
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hne, hlt, hadj⟩
    · refine ⟨hfw, ?_⟩
      rw [hadjE]
      unfold appendAdj
      split_ifs with k1 k2
      · exfalso; rw [pairEq_iff] at k1; omega
      · rfl
      · refine absurd ?_ k2
        rw [Bool.or_eq_true, pairEq_iff]
        exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · refine ⟨how, ?_⟩
      rw [hadjE]
      unfold appendAdj
      split_ifs with k1 k2
      · exfalso; rw [pairEq_iff] at k1; omega
      · rfl
      · refine absurd ?_ k2
        rw [Bool.or_eq_true, pairEq_iff, pairEq_iff]
        exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · obtain ⟨hab, hcb⟩ := B.adj_bounded a c hadj
      have hne' : ¬(a = outVtx q ∧ c = B.frontier q) := fun hh => hne (Prod.ext hh.1 hh.2)
      refine ⟨hlt, ?_⟩
      rw [hadjE]
      unfold appendAdj
      split_ifs with k1 k2
      · exfalso
        rw [pairEq_iff] at k1
        rcases k1 with hh | hh
        · exact hne' hh
        · omega
      · exfalso
        rw [Bool.or_eq_true, pairEq_iff, pairEq_iff] at k2
        omega
      · exact hadj


/-- No edge of `B` touches the vertex the next `append` will allocate. -/
lemma not_mem_edgeSet_fresh (B : Builder n) (a : ℕ) :
    (a, 2 * n + B.numI) ∉ edgeSet B := by
  rw [mem_edgeSet]
  rintro ⟨-, hadj⟩
  exact absurd (B.adj_bounded a _ hadj).2 (by omega)

/-- The output's edge split off from the rest of the product. -/
lemma edgeProd_eq_out_mul (B : Builder n) (q : Fin n) (b : ℕ → Fin 2) :
    edgeProd B b = hadamardMatrix (b (outVtx q)) (b (B.frontier q)) *
      ∏ p ∈ (edgeSet B).erase (outVtx q, B.frontier q), hadamardMatrix (b p.1) (b p.2) :=
  (Finset.mul_prod_erase _ _ (out_frontier_mem_edgeSet B q)).symm

/-- The same remainder, against the path the append put in its place. -/
lemma edgeProd_append (B : Builder n) (q : Fin n) (α : ℝ) (b : ℕ → Fin 2) :
    edgeProd (B.append q α) b =
      hadamardMatrix (b (B.frontier q)) (b (2 * n + B.numI)) *
        (hadamardMatrix (b (outVtx q)) (b (2 * n + B.numI)) *
          ∏ p ∈ (edgeSet B).erase (outVtx q, B.frontier q),
            hadamardMatrix (b p.1) (b p.2)) := by
  have hof : outVtx q < B.frontier q := outVtx_lt_frontier B q q
  have h2 : (outVtx q, 2 * n + B.numI) ∉ (edgeSet B).erase (outVtx q, B.frontier q) :=
    fun hm => not_mem_edgeSet_fresh B (outVtx q) (Finset.mem_of_mem_erase hm)
  have h1 : (B.frontier q, 2 * n + B.numI) ∉
      insert (outVtx q, 2 * n + B.numI) ((edgeSet B).erase (outVtx q, B.frontier q)) := by
    rw [Finset.mem_insert]
    rintro (hm | hm)
    · exact absurd (congrArg Prod.fst hm) (by omega)
    · exact not_mem_edgeSet_fresh B (B.frontier q) (Finset.mem_of_mem_erase hm)
  rw [edgeProd, edgeSet_append, Finset.prod_insert h1, Finset.prod_insert h2]

/-- The spider weight at a ℕ index: a phase-`α` vertex weighs `exp(iα)` when its
    bit is set. -/
def spiderWeight (B : Builder n) (b : ℕ → Fin 2) (a : ℕ) : ℂ :=
  if b a = 1 then Complex.exp (Complex.I * (B.phase a : ℂ)) else 1

/-- The spider weights at ℕ indices. Boundary vertices carry no phase, so only
    the interior range contributes. -/
def vertexProd (B : Builder n) (b : ℕ → Fin 2) : ℂ :=
  ∏ a ∈ Finset.Ico (2 * n) (2 * n + B.numI), spiderWeight B b a

lemma vertexWeight_eq_spiderWeight (B : Builder n)
    (b : Fin (toGraph B).totalVertices → Fin 2) (v : Fin (toGraph B).totalVertices) :
    vertexWeight (toGraph B) b v =
      if 2 * n ≤ v.val then spiderWeight B (natAssign B b) v.val else 1 := by
  unfold vertexWeight spiderWeight
  rw [natAssign_apply]
  by_cases h : n + n ≤ v.val
  · rw [dite_eq_left h, ite_eq_left (show 2 * n ≤ v.val by omega)]
    by_cases hb : b v = 1
    · rw [ite_eq_left hb, ite_eq_left hb]
      have hidx : 2 * n + (v.val - (n + n)) = v.val := by omega
      show Complex.exp (Complex.I * ((B.phase (2 * n + (v.val - (n + n)))) : ℂ)) = _
      rw [hidx]
    · rw [ite_eq_right hb, ite_eq_right hb]
  · rw [dite_eq_right h, ite_eq_right (show ¬ 2 * n ≤ v.val by omega)]

lemma prod_vertexWeight_eq_vertexProd (B : Builder n)
    (b : Fin (toGraph B).totalVertices → Fin 2) :
    (∏ v, vertexWeight (toGraph B) b v) = vertexProd B (natAssign B b) := by
  rw [Finset.prod_congr rfl (fun v (_ : v ∈ Finset.univ) => vertexWeight_eq_spiderWeight B b v),
    Fin.prod_univ_eq_prod_range
      (fun a => if 2 * n ≤ a then spiderWeight B (natAssign B b) a else 1)
      (toGraph B).totalVertices,
    ← Finset.prod_filter, vertexProd]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext a
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, toGraph_totalVertices]
  omega

/-- Appending contributes one spider weight and leaves the rest alone. -/
lemma vertexProd_append (B : Builder n) (q : Fin n) (α : ℝ) (b : ℕ → Fin 2) :
    vertexProd (B.append q α) b =
      (if b (2 * n + B.numI) = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1) *
        vertexProd B b := by
  have hfresh : (B.append q α).phase (2 * n + B.numI) = α := by
    show (if 2 * n + B.numI = 2 * n + B.numI then α else B.phase (2 * n + B.numI)) = α
    rw [ite_eq_left rfl]
  have hphase : ∀ a : ℕ, a < 2 * n + B.numI → (B.append q α).phase a = B.phase a := by
    intro a ha
    show (if a = 2 * n + B.numI then α else B.phase a) = B.phase a
    rw [ite_eq_right (by omega)]
  rw [vertexProd, vertexProd,
    show 2 * n + (B.append q α).numI = (2 * n + B.numI) + 1 from rfl,
    Finset.prod_Ico_succ_top (by omega : 2 * n ≤ 2 * n + B.numI), mul_comm]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun a ha => ?_)
  · rw [spiderWeight, hfresh]
  · rw [Finset.mem_Ico] at ha
    rw [spiderWeight, spiderWeight, hphase a ha.2]


/-- The weight of an assignment, at ℕ indices. -/
def natWeight (B : Builder n) (b : ℕ → Fin 2) : ℂ := vertexProd B b * edgeProd B b

lemma assignWeight_eq_natWeight (B : Builder n)
    (b : Fin (toGraph B).totalVertices → Fin 2) :
    assignWeight (toGraph B) b = natWeight B (natAssign B b) := by
  rw [assignWeight, prod_vertexWeight_eq_vertexProd, prod_edgeFactor_eq_edgeProd, natWeight]

/-- What the append leaves untouched: every spider weight of `B` and every edge
    but the output's. -/
def appendRest (B : Builder n) (q : Fin n) (b : ℕ → Fin 2) : ℂ :=
  vertexProd B b *
    ∏ p ∈ (edgeSet B).erase (outVtx q, B.frontier q), hadamardMatrix (b p.1) (b p.2)

/-- Against that remainder the original carries the output's single edge. -/
lemma natWeight_eq_appendRest (B : Builder n) (q : Fin n) (b : ℕ → Fin 2) :
    natWeight B b =
      hadamardMatrix (b (outVtx q)) (b (B.frontier q)) * appendRest B q b := by
  rw [natWeight, edgeProd_eq_out_mul B q, appendRest]
  ring

/-- and the append carries the path that replaced it, with the fresh spider's
    phase. -/
lemma natWeight_append (B : Builder n) (q : Fin n) (α : ℝ) (b : ℕ → Fin 2) :
    natWeight (B.append q α) b =
      (if b (2 * n + B.numI) = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1) *
        (hadamardMatrix (b (B.frontier q)) (b (2 * n + B.numI)) *
          hadamardMatrix (b (outVtx q)) (b (2 * n + B.numI))) *
        appendRest B q b := by
  rw [natWeight, vertexProd_append, edgeProd_append, appendRest]
  ring

/-- The remainder does not see the output's bit. This is where `outClean` earns
    its place: the output has one edge, and that edge is the one removed, so no
    surviving factor mentions it. -/
lemma appendRest_congr (B : Builder n) (q : Fin n) (b b' : ℕ → Fin 2)
    (h : ∀ a : ℕ, a ≠ outVtx q → b a = b' a) :
    appendRest B q b = appendRest B q b' := by
  have hout := outVtx_lt q
  have hf := (B.frontier_interior q).1
  rw [appendRest, appendRest, vertexProd, vertexProd]
  refine congrArg₂ _ (Finset.prod_congr rfl fun a ha => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · rw [Finset.mem_Ico] at ha
    rw [spiderWeight, spiderWeight, h a (by omega)]
  · rw [Finset.mem_erase, mem_edgeSet] at hp
    obtain ⟨hne, hlt, hadj⟩ := hp
    have h1 : p.1 ≠ outVtx q := by
      intro he
      exact hne (Prod.ext he ((B.outClean q p.2).1 (he ▸ hadj)))
    have h2 : p.2 ≠ outVtx q := by
      intro he
      have hsym : B.adj p.2 p.1 = true := by rw [B.adj_symm]; exact hadj
      have hfr : p.1 = B.frontier q := (B.outClean q p.1).1 (he ▸ hsym)
      omega
    rw [h p.1 h1, h p.2 h2]

/-! ## Splitting an assignment across the append

The appended graph has one vertex more, so its assignments are those of the
original together with the fresh vertex's bit. -/

/-- The fresh vertex, as an index of the appended graph. -/
def freshIdx (B : Builder n) (q : Fin n) (α : ℝ) :
    Fin (toGraph (B.append q α)).totalVertices :=
  ⟨2 * n + B.numI, by
    simp only [toGraph_totalVertices, append_numI]
    omega⟩

/-- An assignment of the appended graph from one of the original and a bit. -/
def appendAssign (B : Builder n) (q : Fin n) (α : ℝ)
    (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2) :
    Fin (toGraph (B.append q α)).totalVertices → Fin 2 := fun v =>
  if h : v.val < (toGraph B).totalVertices then b ⟨v.val, h⟩ else x

/-- and its restriction back. -/
def restrictAssign (B : Builder n) (q : Fin n) (α : ℝ)
    (b' : Fin (toGraph (B.append q α)).totalVertices → Fin 2) :
    Fin (toGraph B).totalVertices → Fin 2 := fun v =>
  b' ⟨v.val, by
    have hv := v.isLt
    simp only [toGraph_totalVertices, append_numI] at hv ⊢
    omega⟩

@[simp] lemma appendAssign_of_lt (B : Builder n) (q : Fin n) (α : ℝ)
    (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2)
    (v : Fin (toGraph (B.append q α)).totalVertices)
    (hv : v.val < (toGraph B).totalVertices) :
    appendAssign B q α b x v = b ⟨v.val, hv⟩ := by
  rw [appendAssign, dite_eq_left hv]

@[simp] lemma appendAssign_fresh (B : Builder n) (q : Fin n) (α : ℝ)
    (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2) :
    appendAssign B q α b x (freshIdx B q α) = x := by
  rw [appendAssign, dite_eq_right]
  show ¬ 2 * n + B.numI < (toGraph B).totalVertices
  simp only [toGraph_totalVertices]
  omega

/-- The assignments of the appended graph are those of the original paired with
    the fresh vertex's bit. -/
def appendAssignEquiv (B : Builder n) (q : Fin n) (α : ℝ) :
    ((Fin (toGraph B).totalVertices → Fin 2) × Fin 2) ≃
      (Fin (toGraph (B.append q α)).totalVertices → Fin 2) where
  toFun p := appendAssign B q α p.1 p.2
  invFun b' := (restrictAssign B q α b', b' (freshIdx B q α))
  left_inv p := by
    refine Prod.ext (funext fun v => ?_) (appendAssign_fresh B q α p.1 p.2)
    show appendAssign B q α p.1 p.2 ⟨v.val, _⟩ = p.1 v
    rw [appendAssign_of_lt B q α p.1 p.2 _ v.isLt]
  right_inv b' := by
    funext v
    show appendAssign B q α (restrictAssign B q α b') (b' (freshIdx B q α)) v = b' v
    by_cases h : v.val < (toGraph B).totalVertices
    · rw [appendAssign_of_lt _ _ _ _ _ v h]
      show b' ⟨v.val, _⟩ = b' v
      exact congrArg b' (Fin.ext rfl)
    · rw [appendAssign, dite_eq_right h]
      refine congrArg b' (Fin.ext ?_)
      have hv := v.isLt
      simp only [toGraph_totalVertices, append_numI] at hv h ⊢
      show 2 * n + B.numI = v.val
      omega

/-- The append does not touch the boundary, so it does not change what an
    assignment must carry there. -/
lemma compatible_appendAssign (B : Builder n) (q : Fin n) (α : ℝ) (i j : Fin (2 ^ n))
    (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2) :
    compatible (toGraph (B.append q α)) i j (appendAssign B q α b x) ↔
      compatible (toGraph B) i j b := by
  have hb : ∀ (a : ℕ) (ha : a < (toGraph B).totalVertices)
      (ha' : a < (toGraph (B.append q α)).totalVertices),
      appendAssign B q α b x ⟨a, ha'⟩ = b ⟨a, ha⟩ := by
    intro a ha ha'
    rw [appendAssign_of_lt B q α b x ⟨a, ha'⟩ ha]
  have hlt : ∀ k : Fin n, (k : ℕ) < (toGraph B).totalVertices := by
    intro k
    have := k.isLt
    simp only [toGraph_totalVertices]
    omega
  have hlt' : ∀ k : Fin n, n + (k : ℕ) < (toGraph B).totalVertices := by
    intro k
    have := k.isLt
    simp only [toGraph_totalVertices]
    omega
  constructor
  · exact fun hc => ⟨fun k => (hb k.val (hlt k) _).symm.trans (hc.1 k),
      fun k => (hb (n + k.val) (hlt' k) _).symm.trans (hc.2 k)⟩
  · exact fun hc => ⟨fun k => (hb k.val (hlt k) _).trans (hc.1 k),
      fun k => (hb (n + k.val) (hlt' k) _).trans (hc.2 k)⟩

@[simp] lemma natAssign_appendAssign (B : Builder n) (q : Fin n) (α : ℝ)
    (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2) (a : ℕ)
    (ha : a < (toGraph B).totalVertices) :
    natAssign (B.append q α) (appendAssign B q α b x) a = natAssign B b a := by
  have ha' : a < (toGraph (B.append q α)).totalVertices := by
    simp only [toGraph_totalVertices, append_numI] at ha ⊢
    omega
  rw [natAssign, dite_eq_left ha', natAssign, dite_eq_left ha,
    appendAssign_of_lt B q α b x ⟨a, ha'⟩ ha]

@[simp] lemma natAssign_appendAssign_fresh (B : Builder n) (q : Fin n) (α : ℝ)
    (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2) :
    natAssign (B.append q α) (appendAssign B q α b x) (2 * n + B.numI) = x := by
  have ha' : 2 * n + B.numI < (toGraph (B.append q α)).totalVertices := by
    simp only [toGraph_totalVertices, append_numI]
    omega
  rw [natAssign, dite_eq_left ha']
  exact appendAssign_fresh B q α b x

/-- The remainder reads only the original graph's vertices, so an assignment of
    the appended graph enters it through its restriction. -/
lemma appendRest_congr_lt (B : Builder n) (q : Fin n) (b b' : ℕ → Fin 2)
    (h : ∀ a : ℕ, a < 2 * n + B.numI → b a = b' a) :
    appendRest B q b = appendRest B q b' := by
  rw [appendRest, appendRest, vertexProd, vertexProd]
  refine congrArg₂ _ (Finset.prod_congr rfl fun a ha => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · rw [Finset.mem_Ico] at ha
    rw [spiderWeight, spiderWeight, h a ha.2]
  · rw [Finset.mem_erase, mem_edgeSet] at hp
    obtain ⟨-, -, hadj⟩ := hp
    obtain ⟨h1, h2⟩ := B.adj_bounded p.1 p.2 hadj
    rw [h p.1 h1, h p.2 h2]

/-- **One step of the fold, resummed.** The fresh vertex's bit is summed on the
    inside, against a remainder that only the original graph's vertices see. -/
theorem graphDenote_append_apply (B : Builder n) (q : Fin n) (α : ℝ)
    (i j : Fin (2 ^ n)) :
    graphDenote (toGraph (B.append q α)) i j =
      ∑ b : Fin (toGraph B).totalVertices → Fin 2,
        (if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
          ∑ x : Fin 2,
            (if x = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1) *
              (hadamardMatrix (natAssign B b (B.frontier q)) x *
                hadamardMatrix (natAssign B b (outVtx q)) x) *
              appendRest B q (natAssign B b) := by
  have hV : (toGraph B).totalVertices = 2 * n + B.numI := toGraph_totalVertices B
  have hfB : B.frontier q < (toGraph B).totalVertices := by
    have := (B.frontier_interior q).2; omega
  have hoB : outVtx q < (toGraph B).totalVertices := by
    have := outVtx_lt q; omega
  rw [graphDenote, Matrix.of_apply, ← Equiv.sum_comp (appendAssignEquiv B q α),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show (if compatible (toGraph (B.append q α)) i j (appendAssign B q α b x) then (1 : ℂ) else 0) *
      assignWeight (toGraph (B.append q α)) (appendAssign B q α b x) = _
  rw [assignWeight_eq_natWeight, natWeight_append,
    appendRest_congr_lt B q (natAssign (B.append q α) (appendAssign B q α b x))
      (natAssign B b) (fun a ha => natAssign_appendAssign B q α b x a (by omega)),
    natAssign_appendAssign_fresh,
    natAssign_appendAssign B q α b x (B.frontier q) hfB,
    natAssign_appendAssign B q α b x (outVtx q) hoB]
  simp only [compatible_appendAssign]


/-! ## `embedGate1` in bit coordinates

`embedGate1` states its off-position condition as a quotient and a remainder.
The step lemma needs it as a statement about bits, since that is how
`graphDenote` pins the boundary. -/

lemma div_mod_eq_iff_testBit (k r c : ℕ) :
    (r / 2 ^ (k + 1) = c / 2 ^ (k + 1) ∧ r % 2 ^ k = c % 2 ^ k) ↔
      ∀ l : ℕ, l ≠ k → r.testBit l = c.testBit l := by
  constructor
  · rintro ⟨hdiv, hmod⟩ l hl
    rcases lt_or_gt_of_ne hl with h | h
    · have := congrArg (fun m => Nat.testBit m l) hmod
      simpa [Nat.testBit_mod_two_pow, h] using this
    · have := congrArg (fun m => Nat.testBit m (l - (k + 1))) hdiv
      simp only [Nat.testBit_div_two_pow] at this
      rwa [show l - (k + 1) + (k + 1) = l by omega] at this
  · intro h
    constructor
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      exact h _ (by omega)
    · refine Nat.eq_of_testBit_eq fun i => ?_
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hi : i < k
      · rw [h i (by omega)]
      · simp [hi]

lemma bitOf_eq_iff_testBit_eq (r c l : ℕ) :
    bitOf r l = bitOf c l ↔ r.testBit l = c.testBit l := by
  rw [bitOf_eq_testBit, bitOf_eq_testBit]
  cases r.testBit l <;> cases c.testBit l <;> simp

/-- The embedded gate reads the bit at position `inVtx q` and requires every
    other bit to agree. -/
lemma embedGate1_apply_bitOf (n : ℕ) (q : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ)
    (r c : Fin (2 ^ n)) :
    CatCrypt.Quantum.QCircuit.embedGate1 n q G r c =
      if ∀ l : Fin n, l.val ≠ inVtx q → bitOf r.val l.val = bitOf c.val l.val then
        G (bitOf r.val (inVtx q)) (bitOf c.val (inVtx q)) else 0 := by
  have hgate : ∀ m : ℕ, (⟨m / 2 ^ (n - 1 - q.val) % 2,
      Nat.mod_lt _ (by omega)⟩ : Fin 2) = bitOf m (inVtx q) := by
    intro m
    rw [bitOf, inVtx]
    by_cases h : m / 2 ^ (n - 1 - q.val) % 2 = 1
    · rw [ite_eq_left h]
      exact Fin.ext h
    · rw [ite_eq_right h]
      refine Fin.ext ?_
      show m / 2 ^ (n - 1 - q.val) % 2 = 0
      have := Nat.mod_lt (m / 2 ^ (n - 1 - q.val)) (show 0 < 2 by omega)
      omega
  have hhigh : ∀ (m : ℕ), m < 2 ^ n → ∀ l : ℕ, n ≤ l → m.testBit l = false := by
    intro m hm l hl
    exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) hl))
  rw [CatCrypt.Quantum.QCircuit.embedGate1, Matrix.of_apply]
  simp only [hgate]
  refine if_congr ?_ rfl rfl
  rw [div_mod_eq_iff_testBit (n - 1 - q.val) r.val c.val]
  constructor
  · intro h l hl
    exact (bitOf_eq_iff_testBit_eq _ _ _).2 (h l.val (by rw [inVtx] at hl; exact hl))
  · intro h l hl
    by_cases hln : l < n
    · exact (bitOf_eq_iff_testBit_eq _ _ _).1 (h ⟨l, hln⟩ (by rw [inVtx]; exact hl))
    · rw [hhigh r.val r.isLt l (by omega), hhigh c.val c.isLt l (by omega)]


/-- The column an embedded gate reaches from row `i` differs from `i` in one bit
    only, so a product against it is a two-term sum. -/
lemma embedGate1_mul_apply (n : ℕ) (q : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (i j : Fin (2 ^ n)) :
    (CatCrypt.Quantum.QCircuit.embedGate1 n q M * D) i j =
      ∑ x : Fin 2, M (bitOf i.val (inVtx q)) x *
        D (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j := by
  set k : Fin n := ⟨inVtx q, inVtx_lt q⟩ with hk
  have hbits : ∀ x : Fin 2, ∀ l : Fin n, l.val ≠ inVtx q →
      bitOf i.val l.val = bitOf (setBit n i k x).val l.val := fun x l hl =>
    (bitOf_setBit_of_ne n i k x l.isLt hl).symm
  have hgate : ∀ x : Fin 2,
      CatCrypt.Quantum.QCircuit.embedGate1 n q M i (setBit n i k x) =
        M (bitOf i.val (inVtx q)) x := by
    intro x
    rw [embedGate1_apply_bitOf, ite_eq_left (hbits x)]
    exact congrArg _ (bitOf_setBit_self n i k x)
  have hinj : ∀ x ∈ (Finset.univ : Finset (Fin 2)), ∀ y ∈ (Finset.univ : Finset (Fin 2)),
      setBit n i k x = setBit n i k y → x = y := by
    intro x _ y _ h
    rw [← bitOf_setBit_self n i k x, ← bitOf_setBit_self n i k y, h]
  rw [Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ
      (Finset.image (fun x : Fin 2 => setBit n i k x) Finset.univ)) ?_,
    Finset.sum_image hinj]
  · exact Finset.sum_congr rfl fun x _ => by rw [hgate x]
  · intro c _ hc
    rw [embedGate1_apply_bitOf, ite_eq_right, zero_mul]
    intro hall
    refine hc (Finset.mem_image.2 ⟨bitOf c.val (inVtx q), Finset.mem_univ _, ?_⟩)
    refine Fin.ext (eq_of_bitOf_eq (setBit n i k _).isLt c.isLt fun l hl => ?_)
    by_cases hlk : l = inVtx q
    · subst hlk
      exact bitOf_setBit_self n i k _
    · rw [bitOf_setBit_of_ne n i k _ hl hlk]
      exact hall ⟨l, hl⟩ hlk


/-! ## Reading the boundary pinning at a vertex -/

lemma compatible_input (B : Builder n) (i j : Fin (2 ^ n))
    (b : Fin (toGraph B).totalVertices → Fin 2) (h : compatible (toGraph B) i j b)
    (v : Fin (toGraph B).totalVertices) (hv : v.val < n) :
    b v = bitOf j.val v.val := by
  rw [← h.1 ⟨v.val, hv⟩]

lemma compatible_output (B : Builder n) (i j : Fin (2 ^ n))
    (b : Fin (toGraph B).totalVertices → Fin 2) (h : compatible (toGraph B) i j b)
    (v : Fin (toGraph B).totalVertices) (hv1 : n ≤ v.val) (hv2 : v.val < 2 * n) :
    b v = bitOf i.val (v.val - n) := by
  rw [← h.2 ⟨v.val - n, by omega⟩]
  exact congrArg b (Fin.ext (by simp; omega))

lemma compatible_of (B : Builder n) (i j : Fin (2 ^ n))
    (b : Fin (toGraph B).totalVertices → Fin 2)
    (hin : ∀ v : Fin (toGraph B).totalVertices, v.val < n → b v = bitOf j.val v.val)
    (hout : ∀ v : Fin (toGraph B).totalVertices, n ≤ v.val → v.val < 2 * n →
      b v = bitOf i.val (v.val - n)) :
    compatible (toGraph B) i j b := by
  have hV : (toGraph B).totalVertices = 2 * n + B.numI := toGraph_totalVertices B
  refine ⟨fun k => hin _ k.isLt, fun k => ?_⟩
  have hk := k.isLt
  have := hout ⟨n + k.val, by omega⟩ (by simp) (by simp; omega)
  rw [this]
  exact congrArg _ (by simp)

/-! ## Moving the output's bit into the row index -/

lemma natAssign_update_ne (B : Builder n)
    (b : Fin (toGraph B).totalVertices → Fin 2) (o : Fin (toGraph B).totalVertices)
    (v : Fin 2) (a : ℕ) (ha : a ≠ o.val) :
    natAssign B (Function.update b o v) a = natAssign B b a := by
  rw [natAssign, natAssign]
  split_ifs with h
  · exact Function.update_of_ne (fun hc => ha (congrArg Fin.val hc)) _ _
  · rfl

/-- The output vertex of wire `q`, as an index of the graph. -/
def outIdx (B : Builder n) (q : Fin n) : Fin (toGraph B).totalVertices :=
  ⟨outVtx q, by
    have := outVtx_lt q
    simp only [toGraph_totalVertices]
    omega⟩

@[simp] lemma outIdx_val (B : Builder n) (q : Fin n) : (outIdx B q).val = outVtx q := rfl

/-- The output's bit belongs in the row index. Pinning it to `x` and reading the
    edge that carries it is the same as evaluating the denotation at the row
    index whose bit at that wire is `x` — the remainder does not read the
    output, so nothing else moves. -/
lemma graphDenote_setBit_out (B : Builder n) (q : Fin n) (i j : Fin (2 ^ n)) (x : Fin 2) :
    graphDenote (toGraph B) (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j =
      ∑ b : Fin (toGraph B).totalVertices → Fin 2,
        (if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
          (hadamardMatrix x (natAssign B b (B.frontier q)) *
            appendRest B q (natAssign B b)) := by
  have hin : inVtx q < n := inVtx_lt q
  have ho1 : n ≤ outVtx q := n_le_outVtx q
  have ho2 : outVtx q < 2 * n := outVtx_lt q
  have hsub : outVtx q - n = inVtx q := by unfold outVtx inVtx; omega
  have hfr : 2 * n ≤ B.frontier q := (B.frontier_interior q).1
  have hfilter : ∀ (i₀ : Fin (2 ^ n))
      (F : (Fin (toGraph B).totalVertices → Fin 2) → ℂ),
      (∑ b, (if compatible (toGraph B) i₀ j b then (1 : ℂ) else 0) * F b) =
        ∑ b ∈ Finset.univ.filter (fun b => compatible (toGraph B) i₀ j b), F b := by
    intro i₀ F
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hpin : ∀ (i₀ : Fin (2 ^ n)) (b : Fin (toGraph B).totalVertices → Fin 2),
      compatible (toGraph B) i₀ j b → b (outIdx B q) = bitOf i₀.val (inVtx q) := by
    intro i₀ b hb
    rw [compatible_output B i₀ j b hb (outIdx B q) (by simpa using ho1) (by simpa using ho2),
      outIdx_val, hsub]
  have hmem : ∀ (i₀ : Fin (2 ^ n)) (v : Fin 2) (b : Fin (toGraph B).totalVertices → Fin 2),
      compatible (toGraph B) i₀ j b →
      compatible (toGraph B) (setBit n i₀ ⟨inVtx q, hin⟩ v) j
        (Function.update b (outIdx B q) v) := by
    intro i₀ v b hb
    refine compatible_of B _ j _ (fun w hw => ?_) (fun w hw1 hw2 => ?_)
    · have hwo : w ≠ outIdx B q := by
        intro hc
        have := congrArg Fin.val hc
        rw [outIdx_val] at this
        omega
      rw [Function.update_of_ne hwo, compatible_input B i₀ j b hb w hw]
    · by_cases hwo : w = outIdx B q
      · subst hwo
        rw [Function.update_self, outIdx_val, hsub]
        exact (bitOf_setBit_self n i₀ ⟨inVtx q, hin⟩ v).symm
      · have hwv : w.val ≠ outVtx q := by
          intro hc
          exact hwo (Fin.ext (by rw [outIdx_val]; exact hc))
        have hne : w.val - n ≠ inVtx q := by
          rw [← hsub]
          omega
        rw [Function.update_of_ne hwo, compatible_output B i₀ j b hb w hw1 hw2,
          bitOf_setBit_of_ne n i₀ ⟨inVtx q, hin⟩ v (show w.val - n < n by omega) hne]
  have hback : ∀ (i₀ : Fin (2 ^ n)) (v : Fin 2),
      setBit n (setBit n i₀ ⟨inVtx q, hin⟩ v) ⟨inVtx q, hin⟩ (bitOf i₀.val (inVtx q)) = i₀ := by
    intro i₀ v
    have hval : bitOf i₀.val (inVtx q) = (bitsEquiv n i₀) ⟨inVtx q, hin⟩ := rfl
    rw [setBit, bitsEquiv_setBit, Function.update_idem, hval, Function.update_eq_self]
    exact (bitsEquiv n).symm_apply_apply i₀
  rw [graphDenote, Matrix.of_apply, hfilter, hfilter]
  refine (Finset.sum_nbij' (fun b => Function.update b (outIdx B q) x)
    (fun b => Function.update b (outIdx B q) (bitOf i.val (inVtx q)))
    (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hmem i x b (Finset.mem_filter.1 hb).2⟩)
    (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)).symm
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hc := hmem (setBit n i ⟨inVtx q, hin⟩ x) (bitOf i.val (inVtx q)) b
      (Finset.mem_filter.1 hb).2
    rwa [hback i x] at hc
  · rw [Function.update_idem, ← hpin i b (Finset.mem_filter.1 hb).2,
      Function.update_eq_self]
  · have hx : b (outIdx B q) = x := by
      rw [hpin (setBit n i ⟨inVtx q, hin⟩ x) b (Finset.mem_filter.1 hb).2]
      exact bitOf_setBit_self n i ⟨inVtx q, hin⟩ x
    rw [Function.update_idem, ← hx, Function.update_eq_self]
  · have hfresh : natAssign B (Function.update b (outIdx B q) x) (outVtx q) = x := by
      rw [show outVtx q = (outIdx B q).val from rfl, natAssign_apply, Function.update_self]
    rw [assignWeight_eq_natWeight, natWeight_eq_appendRest B q,
      appendRest_congr B q (natAssign B (Function.update b (outIdx B q) x)) (natAssign B b)
        (fun a ha => natAssign_update_ne B b (outIdx B q) x a (by rwa [outIdx_val])),
      natAssign_update_ne B b (outIdx B q) x (B.frontier q) (by rw [outIdx_val]; omega),
      hfresh]


/-! ## The append step as a matrix identity -/

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- **Appending a spider to wire `q` applies `H · Z(α)` to that wire.** Every
    edge is a Hadamard edge, so one appended vertex of phase `α` is the gate
    `hadamard * rzGate α`, exactly and with no scalar. -/
theorem graphDenote_append (B : Builder n) (q : Fin n) (α : ℝ) :
    graphDenote (toGraph (B.append q α)) =
      embedGate1 n q (hadamard * QCircuit.rzGate α) * graphDenote (toGraph B) := by
  have hsub : outVtx q - n = inVtx q := by unfold outVtx inVtx; omega
  have hM : ∀ a x : Fin 2, (hadamard * QCircuit.rzGate α) a x =
      hadamardMatrix a x * (if x = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1) := by
    intro a x
    have hH : hadamard = hadamardMatrix := rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two, hH]
    fin_cases x <;> simp [QCircuit.rzGate]
  ext i j
  have hout : ∀ b : Fin (toGraph B).totalVertices → Fin 2, compatible (toGraph B) i j b →
      natAssign B b (outVtx q) = bitOf i.val (inVtx q) := by
    intro b hb
    have ho1 : n ≤ outVtx q := n_le_outVtx q
    have ho2 : outVtx q < 2 * n := outVtx_lt q
    rw [show outVtx q = (outIdx B q).val from rfl, natAssign_apply,
      compatible_output B i j b hb (outIdx B q) (by simpa using ho1) (by simpa using ho2),
      outIdx_val, hsub]
  have key : ∀ (b : Fin (toGraph B).totalVertices → Fin 2) (x : Fin 2),
      (if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
        ((if x = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1) *
          (hadamardMatrix (natAssign B b (B.frontier q)) x *
            hadamardMatrix (natAssign B b (outVtx q)) x) *
          appendRest B q (natAssign B b)) =
        (hadamard * QCircuit.rzGate α) (bitOf i.val (inVtx q)) x *
          ((if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
            (hadamardMatrix x (natAssign B b (B.frontier q)) *
              appendRest B q (natAssign B b))) := by
    intro b x
    by_cases hc : compatible (toGraph B) i j b
    · rw [ite_eq_left hc, one_mul, one_mul, hM, hout b hc,
        hadamardMatrix_symm x (natAssign B b (B.frontier q))]
      ring
    · rw [ite_eq_right hc]
      ring
  rw [graphDenote_append_apply, embedGate1_mul_apply]
  simp only [graphDenote_setBit_out, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => key b x

/-! ## Adding one edge

`addEdge` changes neither the vertex count nor any phase, so its whole effect on
the weight is the one Hadamard factor it inserts. -/

lemma edgeSet_addEdge (B : Builder n) (u v : ℕ) (huv : u ≠ v)
    (hu : 2 * n ≤ u ∧ u < 2 * n + B.numI) (hv : 2 * n ≤ v ∧ v < 2 * n + B.numI)
    (hlt : u < v) :
    edgeSet (B.addEdge u v huv hu hv) = insert (u, v) (edgeSet B) := by
  ext p
  obtain ⟨a, c⟩ := p
  simp only [mem_edgeSet, Finset.mem_insert, Prod.mk.injEq]
  have hadjE : (B.addEdge u v huv hu hv).adj a c = addEdgeAdj B u v a c := rfl
  rw [hadjE, addEdgeAdj, Bool.or_eq_true, pairEq_iff]
  constructor
  · rintro ⟨hac, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hb⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · omega
    · exact Or.inr ⟨hac, hb⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hac, hb⟩)
    · exact ⟨hlt, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨hac, Or.inr hb⟩

lemma edgeProd_addEdge (B : Builder n) (u v : ℕ) (huv : u ≠ v)
    (hu : 2 * n ≤ u ∧ u < 2 * n + B.numI) (hv : 2 * n ≤ v ∧ v < 2 * n + B.numI)
    (hlt : u < v) (hnew : B.adj u v = false) (b : ℕ → Fin 2) :
    edgeProd (B.addEdge u v huv hu hv) b = hadamardMatrix (b u) (b v) * edgeProd B b := by
  have hmem : (u, v) ∉ edgeSet B := by
    rw [mem_edgeSet]
    rintro ⟨-, hb⟩
    rw [hnew] at hb
    exact Bool.false_ne_true hb
  rw [edgeProd, edgeSet_addEdge B u v huv hu hv hlt, Finset.prod_insert hmem, edgeProd]

@[simp] lemma vertexProd_addEdge (B : Builder n) (u v : ℕ) (huv : u ≠ v)
    (hu : 2 * n ≤ u ∧ u < 2 * n + B.numI) (hv : 2 * n ≤ v ∧ v < 2 * n + B.numI)
    (b : ℕ → Fin 2) :
    vertexProd (B.addEdge u v huv hu hv) b = vertexProd B b := rfl

lemma natWeight_addEdge (B : Builder n) (u v : ℕ) (huv : u ≠ v)
    (hu : 2 * n ≤ u ∧ u < 2 * n + B.numI) (hv : 2 * n ≤ v ∧ v < 2 * n + B.numI)
    (hlt : u < v) (hnew : B.adj u v = false) (b : ℕ → Fin 2) :
    natWeight (B.addEdge u v huv hu hv) b = hadamardMatrix (b u) (b v) * natWeight B b := by
  rw [natWeight, natWeight, vertexProd_addEdge, edgeProd_addEdge B u v huv hu hv hlt hnew]
  ring

/-- Adding an edge multiplies each assignment's weight by that edge's Hadamard
    factor and changes nothing else, the vertex count included. -/
lemma graphDenote_addEdge_apply (B : Builder n) (u v : ℕ) (huv : u ≠ v)
    (hu : 2 * n ≤ u ∧ u < 2 * n + B.numI) (hv : 2 * n ≤ v ∧ v < 2 * n + B.numI)
    (hlt : u < v) (hnew : B.adj u v = false) (i j : Fin (2 ^ n)) :
    graphDenote (toGraph (B.addEdge u v huv hu hv)) i j =
      ∑ b : Fin (toGraph B).totalVertices → Fin 2,
        (if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
          (hadamardMatrix (natAssign B b u) (natAssign B b v) *
            natWeight B (natAssign B b)) := by
  rw [graphDenote, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [assignWeight_eq_natWeight, natWeight_addEdge B u v huv hu hv hlt hnew]
  rfl


/-! ## The one-wire gate blocks

A single appended vertex is `H · Z(α)`, so a Z-rotation needs a phase-`α` vertex
followed by a phase-`0` one and an X-rotation is the mirror. -/

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
lemma hadamard_mul_self : hadamard * hadamard = 1 := hadamardMatrix_sq

open CatCrypt.Quantum.QCircuit in
@[simp] lemma rzGate_zero : QCircuit.rzGate 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [QCircuit.rzGate]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- Two appended vertices compose their gates. -/
lemma graphDenote_append_two (B : Builder n) (q : Fin n) (θ₁ θ₂ : ℝ) :
    graphDenote (toGraph ((B.append q θ₁).append q θ₂)) =
      embedGate1 n q ((hadamard * QCircuit.rzGate θ₂) * (hadamard * QCircuit.rzGate θ₁)) *
        graphDenote (toGraph B) := by
  rw [graphDenote_append, graphDenote_append, ← Matrix.mul_assoc,
    CatCrypt.Quantum.GateUnitarity.embedGate1_mul]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- A phased vertex followed by a phase-`0` one is the Z-rotation. -/
lemma graphDenote_append_rz (B : Builder n) (q : Fin n) (θ : ℝ) :
    graphDenote (toGraph ((B.append q θ).append q 0)) =
      embedGate1 n q (QCircuit.rzGate θ) * graphDenote (toGraph B) := by
  rw [graphDenote_append_two, rzGate_zero, mul_one, ← Matrix.mul_assoc, hadamard_mul_self,
    one_mul]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- A phase-`0` vertex followed by a phased one is the X-rotation. -/
lemma graphDenote_append_rx (B : Builder n) (q : Fin n) (θ : ℝ) :
    graphDenote (toGraph ((B.append q 0).append q θ)) =
      embedGate1 n q (hadamard * QCircuit.rzGate θ * hadamard) * graphDenote (toGraph B) := by
  rw [graphDenote_append_two, rzGate_zero, mul_one]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
lemma rzGate_pi : QCircuit.rzGate Real.pi = pauliZ := by
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]
    exact Complex.exp_pi_mul_I
  ext a b
  fin_cases a <;> fin_cases b <;> simp [QCircuit.rzGate, pauliZ, hexp]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
lemma rzGate_pi_div_two : QCircuit.rzGate (Real.pi / 2) = phaseS := by
  have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two,
      one_mul, zero_add]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [QCircuit.rzGate, phaseS, hexp]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
lemma rzGate_pi_div_four : QCircuit.rzGate (Real.pi / 4) = tGate := rfl

open CatCrypt.Quantum.QCircuit in
lemma rzGate_neg_pi_div_four : QCircuit.rzGate (-(Real.pi / 4)) = tDaggerGate := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [QCircuit.rzGate, tDaggerGate]


open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
lemma pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- Each one-wire gate's block denotes that gate. -/
lemma gateBlock_denote_unary (B : Builder n) :
    (∀ q : Fin n, graphDenote (toGraph (gateBlock (Gate.H q) B)) =
        gateEmbedding (Gate.H q) * graphDenote (toGraph B)) ∧
      (∀ (q : Fin n) (θ : ℝ), graphDenote (toGraph (gateBlock (Gate.Rz q θ) B)) =
        gateEmbedding (Gate.Rz q θ) * graphDenote (toGraph B)) ∧
      (∀ q : Fin n, graphDenote (toGraph (gateBlock (Gate.Z q) B)) =
        gateEmbedding (Gate.Z q) * graphDenote (toGraph B)) ∧
      (∀ q : Fin n, graphDenote (toGraph (gateBlock (Gate.S q) B)) =
        gateEmbedding (Gate.S q) * graphDenote (toGraph B)) ∧
      (∀ q : Fin n, graphDenote (toGraph (gateBlock (Gate.T q) B)) =
        gateEmbedding (Gate.T q) * graphDenote (toGraph B)) ∧
      (∀ q : Fin n, graphDenote (toGraph (gateBlock (Gate.Tdg q) B)) =
        gateEmbedding (Gate.Tdg q) * graphDenote (toGraph B)) ∧
      (∀ q : Fin n, graphDenote (toGraph (gateBlock (Gate.X q) B)) =
        gateEmbedding (Gate.X q) * graphDenote (toGraph B)) := by
  refine ⟨fun q => ?_, fun q θ => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_⟩
  · show graphDenote (toGraph (B.append q 0)) = embedGate1 n q hadamard * _
    rw [graphDenote_append, rzGate_zero, mul_one]
  · show graphDenote (toGraph ((B.append q θ).append q 0)) =
      embedGate1 n q (QCircuit.rzGate θ) * _
    rw [graphDenote_append_rz]
  · show graphDenote (toGraph ((B.append q Real.pi).append q 0)) = embedGate1 n q pauliZ * _
    rw [graphDenote_append_rz, rzGate_pi]
  · show graphDenote (toGraph ((B.append q (Real.pi / 2)).append q 0)) =
      embedGate1 n q phaseS * _
    rw [graphDenote_append_rz, rzGate_pi_div_two]
  · show graphDenote (toGraph ((B.append q (Real.pi / 4)).append q 0)) =
      embedGate1 n q tGate * _
    rw [graphDenote_append_rz, rzGate_pi_div_four]
  · show graphDenote (toGraph ((B.append q (-(Real.pi / 4))).append q 0)) =
      embedGate1 n q tDaggerGate * _
    rw [graphDenote_append_rz, rzGate_neg_pi_div_four]
  · show graphDenote (toGraph ((B.append q 0).append q Real.pi)) = embedGate1 n q pauliX * _
    rw [graphDenote_append_rx, rzGate_pi,
      CatCrypt.Quantum.GateUnitarity.hadamard_pauliZ_hadamard]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- `Y` costs a global `-i`: the block is `X · Z`, which is `-i · Y`. -/
lemma gateBlock_denote_Y (B : Builder n) (q : Fin n) :
    graphDenote (toGraph (gateBlock (Gate.Y q) B)) =
      (-Complex.I) • (gateEmbedding (Gate.Y q) * graphDenote (toGraph B)) := by
  show graphDenote (toGraph ((B.append q Real.pi).append q Real.pi)) =
    (-Complex.I) • (embedGate1 n q pauliY * _)
  rw [graphDenote_append_two, rzGate_pi,
    ← Matrix.mul_assoc (hadamard * pauliZ) hadamard pauliZ,
    CatCrypt.Quantum.GateUnitarity.hadamard_pauliZ_hadamard, pauliX_mul_pauliZ,
    CatCrypt.Quantum.GateUnitarity.embedGate1_smul, Matrix.smul_mul]


/-! ## The two-wire remainder

A cross block edits two wires, so the remainder it shares with the original has
both output edges removed. `c ≠ t` is what makes those two edges distinct. -/

lemma out_frontier_pair_ne (B : Builder n) (c t : Fin n) (hct : c ≠ t) :
    ((outVtx c, B.frontier c) : ℕ × ℕ) ≠ (outVtx t, B.frontier t) :=
  fun h => hct (outVtx_injective (congrArg Prod.fst h))

/-- What a cross block leaves untouched: every spider weight and every edge but
    the two outputs'. -/
def crossRest (B : Builder n) (c t : Fin n) (b : ℕ → Fin 2) : ℂ :=
  vertexProd B b *
    ∏ p ∈ ((edgeSet B).erase (outVtx c, B.frontier c)).erase (outVtx t, B.frontier t),
      hadamardMatrix (b p.1) (b p.2)

lemma natWeight_eq_crossRest (B : Builder n) (c t : Fin n) (hct : c ≠ t) (b : ℕ → Fin 2) :
    natWeight B b =
      hadamardMatrix (b (outVtx c)) (b (B.frontier c)) *
        (hadamardMatrix (b (outVtx t)) (b (B.frontier t)) * crossRest B c t b) := by
  have hmem : (outVtx t, B.frontier t) ∈ (edgeSet B).erase (outVtx c, B.frontier c) :=
    Finset.mem_erase.2 ⟨fun h => out_frontier_pair_ne B c t hct h.symm,
      out_frontier_mem_edgeSet B t⟩
  rw [natWeight_eq_appendRest B c, appendRest, crossRest,
    ← Finset.mul_prod_erase _ (fun p : ℕ × ℕ => hadamardMatrix (b p.1) (b p.2)) hmem]
  ring

/-- The two-wire remainder reads neither output. -/
lemma crossRest_congr (B : Builder n) (c t : Fin n) (b b' : ℕ → Fin 2)
    (h : ∀ a : ℕ, a ≠ outVtx c → a ≠ outVtx t → b a = b' a) :
    crossRest B c t b = crossRest B c t b' := by
  have hoc := outVtx_lt c
  have hot := outVtx_lt t
  have hfc := (B.frontier_interior c).1
  have hft := (B.frontier_interior t).1
  rw [crossRest, crossRest, vertexProd, vertexProd]
  refine congrArg₂ _ (Finset.prod_congr rfl fun a ha => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · rw [Finset.mem_Ico] at ha
    rw [spiderWeight, spiderWeight, h a (by omega) (by omega)]
  · rw [Finset.mem_erase, Finset.mem_erase, mem_edgeSet] at hp
    obtain ⟨hnt, hnc, hlt, hadj⟩ := hp
    have hfst : ∀ r : Fin n, p.1 = outVtx r → p = (outVtx r, B.frontier r) := by
      intro r hr
      exact Prod.ext hr ((B.outClean r p.2).1 (hr ▸ hadj))
    have hsnd : ∀ r : Fin n, p.2 ≠ outVtx r := by
      intro r hr
      have hsym : B.adj p.2 p.1 = true := by rw [B.adj_symm]; exact hadj
      have hfrr : p.1 = B.frontier r := (B.outClean r p.1).1 (hr ▸ hsym)
      have := (B.frontier_interior r).1
      have := outVtx_lt r
      omega
    rw [h p.1 (fun hc => hnc (hfst c hc)) (fun hc => hnt (hfst t hc)),
      h p.2 (hsnd c) (hsnd t)]

@[simp] lemma append_frontier_of_ne (B : Builder n) (c : Fin n) (α : ℝ) {t : Fin n}
    (h : t ≠ c) : (B.append c α).frontier t = B.frontier t :=
  Function.update_of_ne h _ _

@[simp] lemma append_frontier_self (B : Builder n) (c : Fin n) (α : ℝ) :
    (B.append c α).frontier c = 2 * n + B.numI :=
  Function.update_self _ _ _

/-- After appending to wire `c`, the remainder of a further append to a
    different wire is the two `c` factors against the two-wire remainder. -/
lemma appendRest_append_of_ne (B : Builder n) (c t : Fin n) (hct : c ≠ t)
    (b : ℕ → Fin 2) :
    appendRest (B.append c 0) t b =
      hadamardMatrix (b (B.frontier c)) (b (2 * n + B.numI)) *
        (hadamardMatrix (b (outVtx c)) (b (2 * n + B.numI)) * crossRest B c t b) := by
  have hft : B.frontier t < 2 * n + B.numI := (B.frontier_interior t).2
  have hoc : outVtx c < 2 * n := outVtx_lt c
  have hfc : 2 * n ≤ B.frontier c := (B.frontier_interior c).1
  have hne1 : ((B.frontier c, 2 * n + B.numI) : ℕ × ℕ) ≠ (outVtx t, B.frontier t) :=
    fun h => absurd (congrArg Prod.snd h) (by omega)
  have hne2 : ((outVtx c, 2 * n + B.numI) : ℕ × ℕ) ≠ (outVtx t, B.frontier t) :=
    fun h => absurd (congrArg Prod.snd h) (by omega)
  have hm2 : (outVtx c, 2 * n + B.numI) ∉
      ((edgeSet B).erase (outVtx c, B.frontier c)).erase (outVtx t, B.frontier t) :=
    fun hm => not_mem_edgeSet_fresh B (outVtx c)
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have hm1 : (B.frontier c, 2 * n + B.numI) ∉
      insert (outVtx c, 2 * n + B.numI)
        (((edgeSet B).erase (outVtx c, B.frontier c)).erase (outVtx t, B.frontier t)) := by
    rw [Finset.mem_insert]
    rintro (hm | hm)
    · exact absurd (congrArg Prod.fst hm) (by omega)
    · exact not_mem_edgeSet_fresh B (B.frontier c)
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  rw [appendRest, append_frontier_of_ne B c 0 (Ne.symm hct), edgeSet_append,
    Finset.erase_insert_of_ne hne1, Finset.erase_insert_of_ne hne2,
    Finset.prod_insert hm1, Finset.prod_insert hm2, vertexProd_append, crossRest]
  have hzero : (if b (2 * n + B.numI) = 1 then Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) else 1)
      = 1 := by
    split_ifs
    · simp
    · rfl
  rw [hzero]
  ring

/-- The weight of the two-append graph underlying a cross block: each wire's two
    factors, against the two-wire remainder. -/
lemma natWeight_append_append (B : Builder n) (c t : Fin n) (hct : c ≠ t) (b : ℕ → Fin 2) :
    natWeight ((B.append c 0).append t 0) b =
      hadamardMatrix (b (B.frontier t)) (b (2 * n + B.numI + 1)) *
          hadamardMatrix (b (outVtx t)) (b (2 * n + B.numI + 1)) *
        (hadamardMatrix (b (B.frontier c)) (b (2 * n + B.numI)) *
          (hadamardMatrix (b (outVtx c)) (b (2 * n + B.numI)) * crossRest B c t b)) := by
  have hidx : 2 * n + (B.append c 0).numI = 2 * n + B.numI + 1 := rfl
  have hzero : (if b (2 * n + B.numI + 1) = 1 then Complex.exp (Complex.I * ((0 : ℝ) : ℂ))
      else 1) = 1 := by
    split_ifs
    · simp
    · rfl
  rw [natWeight_append (B.append c 0) t 0 b, hidx, hzero, one_mul,
    append_frontier_of_ne B c 0 (Ne.symm hct), appendRest_append_of_ne B c t hct]


/-- The two fresh vertices of a cross block are not already joined. -/
lemma append_append_adj_fresh_false (B : Builder n) (c t : Fin n) (hct : c ≠ t) :
    ((B.append c 0).append t 0).adj (2 * n + B.numI) (2 * n + B.numI + 1) = false := by
  have hft : B.frontier t < 2 * n + B.numI := (B.frontier_interior t).2
  have hot : outVtx t < 2 * n := outVtx_lt t
  have hfr : (B.append c 0).frontier t = B.frontier t :=
    append_frontier_of_ne B c 0 (Ne.symm hct)
  show appendAdj (B.append c 0) t (2 * n + B.numI) (2 * n + B.numI + 1) = false
  unfold appendAdj
  split_ifs with h1 h2
  · rfl
  · exfalso
    rw [Bool.or_eq_true, pairEq_iff, pairEq_iff, hfr,
      show 2 * n + (B.append c 0).numI = 2 * n + B.numI + 1 from rfl] at h2
    omega
  · by_cases hcon : (B.append c 0).adj (2 * n + B.numI) (2 * n + B.numI + 1) = true
    · exfalso
      have := ((B.append c 0).adj_bounded _ _ hcon).2
      rw [append_numI] at this
      omega
    · exact Bool.eq_false_iff.2 hcon


/-- An assignment of a two-append graph is one of the original together with the
    two fresh bits. -/
lemma sum_over_two_appends (B : Builder n) (c t : Fin n) (α β : ℝ)
    (F : (Fin (toGraph ((B.append c α).append t β)).totalVertices → Fin 2) → ℂ) :
    (∑ b₂, F b₂) =
      ∑ b : Fin (toGraph B).totalVertices → Fin 2, ∑ x : Fin 2, ∑ y : Fin 2,
        F (appendAssign (B.append c α) t β (appendAssign B c α b x) y) := by
  rw [← Equiv.sum_comp (appendAssignEquiv (B.append c α) t β), Fintype.sum_prod_type,
    ← Equiv.sum_comp (appendAssignEquiv B c α), Fintype.sum_prod_type]
  rfl


lemma crossRest_congr_lt (B : Builder n) (c t : Fin n) (b b' : ℕ → Fin 2)
    (h : ∀ a : ℕ, a < 2 * n + B.numI → b a = b' a) :
    crossRest B c t b = crossRest B c t b' := by
  rw [crossRest, crossRest, vertexProd, vertexProd]
  refine congrArg₂ _ (Finset.prod_congr rfl fun a ha => ?_)
    (Finset.prod_congr rfl fun p hp => ?_)
  · rw [Finset.mem_Ico] at ha
    rw [spiderWeight, spiderWeight, h a ha.2]
  · rw [Finset.mem_erase, Finset.mem_erase, mem_edgeSet] at hp
    obtain ⟨-, -, -, hadj⟩ := hp
    obtain ⟨h1, h2⟩ := B.adj_bounded p.1 p.2 hadj
    rw [h p.1 h1, h p.2 h2]

/-- **The cross block, resummed.** Both fresh bits are summed on the inside, the
    cross edge coupling them, against a remainder that reads neither output. -/
theorem graphDenote_appendCross_apply (B : Builder n) (c t : Fin n) (hct : c ≠ t)
    (i j : Fin (2 ^ n)) :
    graphDenote (toGraph (B.appendCross c t hct)) i j =
      ∑ b : Fin (toGraph B).totalVertices → Fin 2, ∑ x : Fin 2, ∑ y : Fin 2,
        (if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
          (hadamardMatrix x y *
            (hadamardMatrix (natAssign B b (B.frontier t)) y *
                hadamardMatrix (natAssign B b (outVtx t)) y *
              (hadamardMatrix (natAssign B b (B.frontier c)) x *
                (hadamardMatrix (natAssign B b (outVtx c)) x *
                  crossRest B c t (natAssign B b))))) := by
  have hV : (toGraph B).totalVertices = 2 * n + B.numI := toGraph_totalVertices B
  have hV1 : (toGraph (B.append c 0)).totalVertices = 2 * n + B.numI + 1 := by
    simp only [toGraph_totalVertices, append_numI]
    omega
  have hfc : B.frontier c < 2 * n + B.numI := (B.frontier_interior c).2
  have hft : B.frontier t < 2 * n + B.numI := (B.frontier_interior t).2
  have hoc : outVtx c < 2 * n := outVtx_lt c
  have hot : outVtx t < 2 * n := outVtx_lt t
  have hlow : ∀ (b : Fin (toGraph B).totalVertices → Fin 2) (x y : Fin 2) (a : ℕ),
      a < 2 * n + B.numI →
      natAssign ((B.append c 0).append t 0)
          (appendAssign (B.append c 0) t 0 (appendAssign B c 0 b x) y) a =
        natAssign B b a := by
    intro b x y a ha
    rw [natAssign_appendAssign (B.append c 0) t 0 (appendAssign B c 0 b x) y a (by omega),
      natAssign_appendAssign B c 0 b x a (by omega)]
  rw [appendCross, graphDenote_addEdge_apply ((B.append c 0).append t 0) (2 * n + B.numI)
      (2 * n + B.numI + 1) _ _ _ (by omega) (append_append_adj_fresh_false B c t hct),
    sum_over_two_appends B c t 0 0]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  rw [natWeight_append_append B c t hct,
    crossRest_congr_lt B c t _ (natAssign B b) (fun a ha => hlow b x y a ha),
    hlow b x y (B.frontier t) hft, hlow b x y (outVtx t) (by omega),
    hlow b x y (B.frontier c) hfc, hlow b x y (outVtx c) (by omega),
    natAssign_appendAssign (B.append c 0) t 0 (appendAssign B c 0 b x) y (2 * n + B.numI)
      (by omega),
    natAssign_appendAssign_fresh B c 0 b x,
    show 2 * n + B.numI + 1 = 2 * n + (B.append c 0).numI from rfl,
    natAssign_appendAssign_fresh (B.append c 0) t 0 (appendAssign B c 0 b x) y]
  simp only [compatible_appendAssign]


/-! ## Moving two output bits into the row index -/

lemma inVtx_ne_of_ne {c t : Fin n} (hct : c ≠ t) : inVtx c ≠ inVtx t :=
  fun h => hct (inVtx_injective h)

/-- The two-wire form of `graphDenote_setBit_out`. -/
lemma graphDenote_setBit_out2 (B : Builder n) (c t : Fin n) (hct : c ≠ t)
    (i j : Fin (2 ^ n)) (x y : Fin 2) :
    graphDenote (toGraph B)
        (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j =
      ∑ b : Fin (toGraph B).totalVertices → Fin 2,
        (if compatible (toGraph B) i j b then (1 : ℂ) else 0) *
          (hadamardMatrix x (natAssign B b (B.frontier c)) *
            (hadamardMatrix y (natAssign B b (B.frontier t)) *
              crossRest B c t (natAssign B b))) := by
  have hinc : inVtx c < n := inVtx_lt c
  have hint : inVtx t < n := inVtx_lt t
  have hoc1 : n ≤ outVtx c := n_le_outVtx c
  have hoc2 : outVtx c < 2 * n := outVtx_lt c
  have hot1 : n ≤ outVtx t := n_le_outVtx t
  have hot2 : outVtx t < 2 * n := outVtx_lt t
  have hsubc : outVtx c - n = inVtx c := by unfold outVtx inVtx; omega
  have hsubt : outVtx t - n = inVtx t := by unfold outVtx inVtx; omega
  have hinne : inVtx c ≠ inVtx t := inVtx_ne_of_ne hct
  have hone : outIdx B c ≠ outIdx B t := by
    intro h
    exact hct (outVtx_injective (congrArg Fin.val h))
  have hfrc : 2 * n ≤ B.frontier c := (B.frontier_interior c).1
  have hfrt : 2 * n ≤ B.frontier t := (B.frontier_interior t).1
  have hfilter : ∀ (i₀ : Fin (2 ^ n))
      (F : (Fin (toGraph B).totalVertices → Fin 2) → ℂ),
      (∑ b, (if compatible (toGraph B) i₀ j b then (1 : ℂ) else 0) * F b) =
        ∑ b ∈ Finset.univ.filter (fun b => compatible (toGraph B) i₀ j b), F b := by
    intro i₀ F
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hpin : ∀ (i₀ : Fin (2 ^ n)) (r : Fin n) (b : Fin (toGraph B).totalVertices → Fin 2),
      compatible (toGraph B) i₀ j b → b (outIdx B r) = bitOf i₀.val (inVtx r) := by
    intro i₀ r b hb
    have h1 : n ≤ outVtx r := n_le_outVtx r
    have h2 : outVtx r < 2 * n := outVtx_lt r
    have h3 : outVtx r - n = inVtx r := by unfold outVtx inVtx; omega
    rw [compatible_output B i₀ j b hb (outIdx B r) (by simpa using h1) (by simpa using h2),
      outIdx_val, h3]
  have hmem : ∀ (i₀ : Fin (2 ^ n)) (u v : Fin 2) (b : Fin (toGraph B).totalVertices → Fin 2),
      compatible (toGraph B) i₀ j b →
      compatible (toGraph B)
        (setBit n (setBit n i₀ ⟨inVtx c, hinc⟩ u) ⟨inVtx t, hint⟩ v) j
        (Function.update (Function.update b (outIdx B c) u) (outIdx B t) v) := by
    intro i₀ u v b hb
    refine compatible_of B _ j _ (fun w hw => ?_) (fun w hw1 hw2 => ?_)
    · have hwc : w ≠ outIdx B c := by
        intro hc
        exact absurd (congrArg Fin.val hc) (by rw [outIdx_val]; omega)
      have hwt : w ≠ outIdx B t := by
        intro hc
        exact absurd (congrArg Fin.val hc) (by rw [outIdx_val]; omega)
      rw [Function.update_of_ne hwt, Function.update_of_ne hwc,
        compatible_input B i₀ j b hb w hw]
    · by_cases hwt : w = outIdx B t
      · subst hwt
        rw [Function.update_self, outIdx_val, hsubt]
        exact (bitOf_setBit_self n _ ⟨inVtx t, hint⟩ v).symm
      · rw [Function.update_of_ne hwt]
        have hwv : w.val ≠ outVtx t := fun hc => hwt (Fin.ext (by rw [outIdx_val]; exact hc))
        have hnet : w.val - n ≠ inVtx t := by rw [← hsubt]; omega
        by_cases hwc : w = outIdx B c
        · subst hwc
          rw [Function.update_self, outIdx_val, hsubc,
            bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ v hinc (by simpa using hinne)]
          exact (bitOf_setBit_self n i₀ ⟨inVtx c, hinc⟩ u).symm
        · have hwvc : w.val ≠ outVtx c := fun hc => hwc (Fin.ext (by rw [outIdx_val]; exact hc))
          have hnec : w.val - n ≠ inVtx c := by rw [← hsubc]; omega
          rw [Function.update_of_ne hwc, compatible_output B i₀ j b hb w hw1 hw2,
            bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ v (show w.val - n < n by omega) hnet,
            bitOf_setBit_of_ne n i₀ ⟨inVtx c, hinc⟩ u (show w.val - n < n by omega) hnec]
  have hback : ∀ (i₀ : Fin (2 ^ n)) (u v : Fin 2),
      setBit n (setBit n (setBit n (setBit n i₀ ⟨inVtx c, hinc⟩ u) ⟨inVtx t, hint⟩ v)
          ⟨inVtx c, hinc⟩ (bitOf i₀.val (inVtx c))) ⟨inVtx t, hint⟩ (bitOf i₀.val (inVtx t))
        = i₀ := by
    intro i₀ u v
    refine Fin.ext (eq_of_bitOf_eq (setBit n _ ⟨inVtx t, hint⟩ _).isLt i₀.isLt fun l hl => ?_)
    by_cases hlt : l = inVtx t
    · subst hlt
      exact bitOf_setBit_self n _ ⟨inVtx t, hint⟩ _
    · rw [bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ _ hl hlt]
      by_cases hlc : l = inVtx c
      · subst hlc
        exact bitOf_setBit_self n _ ⟨inVtx c, hinc⟩ _
      · rw [bitOf_setBit_of_ne n _ ⟨inVtx c, hinc⟩ _ hl hlc,
          bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ v hl hlt,
          bitOf_setBit_of_ne n i₀ ⟨inVtx c, hinc⟩ u hl hlc]
  have hupd : ∀ (b : Fin (toGraph B).totalVertices → Fin 2) (u v u' v' : Fin 2),
      Function.update (Function.update
          (Function.update (Function.update b (outIdx B c) u) (outIdx B t) v)
          (outIdx B c) u') (outIdx B t) v'
        = Function.update (Function.update b (outIdx B c) u') (outIdx B t) v' := by
    intro b u v u' v'
    funext w
    by_cases hwt : w = outIdx B t <;> by_cases hwc : w = outIdx B c <;>
      simp_all
  have hself : ∀ (i₀ : Fin (2 ^ n)) (b : Fin (toGraph B).totalVertices → Fin 2),
      compatible (toGraph B) i₀ j b →
      Function.update (Function.update b (outIdx B c) (bitOf i₀.val (inVtx c)))
        (outIdx B t) (bitOf i₀.val (inVtx t)) = b := by
    intro i₀ b hb
    rw [← hpin i₀ c b hb, Function.update_eq_self, ← hpin i₀ t b hb, Function.update_eq_self]
  rw [graphDenote, Matrix.of_apply, hfilter, hfilter]
  refine (Finset.sum_nbij'
    (fun b => Function.update (Function.update b (outIdx B c) x) (outIdx B t) y)
    (fun b => Function.update (Function.update b (outIdx B c) (bitOf i.val (inVtx c)))
      (outIdx B t) (bitOf i.val (inVtx t)))
    (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hmem i x y b (Finset.mem_filter.1 hb).2⟩)
    (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)).symm
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hc := hmem (setBit n (setBit n i ⟨inVtx c, hinc⟩ x) ⟨inVtx t, hint⟩ y)
      (bitOf i.val (inVtx c)) (bitOf i.val (inVtx t)) b (Finset.mem_filter.1 hb).2
    rwa [hback i x y] at hc
  · rw [hupd, hself i b (Finset.mem_filter.1 hb).2]
  · have hbc : bitOf (setBit n (setBit n i ⟨inVtx c, hinc⟩ x) ⟨inVtx t, hint⟩ y).val (inVtx c)
        = x := by
      rw [bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ y hinc (by simpa using hinne)]
      exact bitOf_setBit_self n i ⟨inVtx c, hinc⟩ x
    have hbt : bitOf (setBit n (setBit n i ⟨inVtx c, hinc⟩ x) ⟨inVtx t, hint⟩ y).val (inVtx t)
        = y := bitOf_setBit_self n _ ⟨inVtx t, hint⟩ y
    rw [hupd]
    have hs := hself (setBit n (setBit n i ⟨inVtx c, hinc⟩ x) ⟨inVtx t, hint⟩ y) b
      (Finset.mem_filter.1 hb).2
    rwa [hbc, hbt] at hs
  · have hoc : natAssign B (Function.update (Function.update b (outIdx B c) x)
        (outIdx B t) y) (outVtx c) = x := by
      rw [natAssign_update_ne B _ (outIdx B t) y (outVtx c) (by rw [outIdx_val]; omega),
        show outVtx c = (outIdx B c).val from rfl, natAssign_apply, Function.update_self]
    have hot : natAssign B (Function.update (Function.update b (outIdx B c) x)
        (outIdx B t) y) (outVtx t) = y := by
      rw [show outVtx t = (outIdx B t).val from rfl, natAssign_apply, Function.update_self]
    have hrest : crossRest B c t
        (natAssign B (Function.update (Function.update b (outIdx B c) x) (outIdx B t) y))
        = crossRest B c t (natAssign B b) := by
      refine crossRest_congr B c t _ _ (fun a hac hat => ?_)
      rw [natAssign_update_ne B _ (outIdx B t) y a (by rwa [outIdx_val]),
        natAssign_update_ne B b (outIdx B c) x a (by rwa [outIdx_val])]
    rw [assignWeight_eq_natWeight, natWeight_eq_crossRest B c t hct, hrest,
      natAssign_update_ne B _ (outIdx B t) y (B.frontier c) (by rw [outIdx_val]; omega),
      natAssign_update_ne B b (outIdx B c) x (B.frontier c) (by rw [outIdx_val]; omega),
      natAssign_update_ne B _ (outIdx B t) y (B.frontier t) (by rw [outIdx_val]; omega),
      natAssign_update_ne B b (outIdx B c) x (B.frontier t) (by rw [outIdx_val]; omega),
      hoc, hot]


/-! ## `embedGate2` in bit coordinates -/

open CatCrypt.Quantum.QCircuit in
/-- The embedded two-qubit gate reads the bits at `inVtx c` and `inVtx t` and
    requires every other bit to agree. -/
lemma embedGate2_apply_bitOf (n : ℕ) (c t : Fin n) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hct : c ≠ t) (r s : Fin (2 ^ n)) :
    embedGate2 n c t G hct r s =
      if ∀ k : Fin n, k ≠ c → k ≠ t → bitOf r.val (inVtx k) = bitOf s.val (inVtx k) then
        G ⟨(bitOf r.val (inVtx c)).val * 2 + (bitOf r.val (inVtx t)).val, by omega⟩
          ⟨(bitOf s.val (inVtx c)).val * 2 + (bitOf s.val (inVtx t)).val, by omega⟩
      else 0 := by
  have hbit : ∀ (v : ℕ) (k : Fin n),
      (⟨v / 2 ^ (n - 1 - k.val) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = bitOf v (inVtx k) := by
    intro v k
    rw [bitOf, inVtx]
    by_cases h : v / 2 ^ (n - 1 - k.val) % 2 = 1
    · rw [ite_eq_left h]
      exact Fin.ext h
    · rw [ite_eq_right h]
      refine Fin.ext ?_
      show v / 2 ^ (n - 1 - k.val) % 2 = 0
      have := Nat.mod_lt (v / 2 ^ (n - 1 - k.val)) (show 0 < 2 by omega)
      omega
  have hval : ∀ (v : ℕ) (k : Fin n),
      (bitOf v (inVtx k)).val = v / 2 ^ (n - 1 - k.val) % 2 :=
    fun v k => (congrArg Fin.val (hbit v k)).symm
  rw [embedGate2, Matrix.of_apply]
  simp only [hbit, hval]

open CatCrypt.Quantum.QCircuit in
/-- The columns an embedded two-qubit gate reaches from a row differ from it in
    two bits, so a product against it is a four-term sum. -/
lemma embedGate2_mul_apply (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (G : Matrix (Fin 4) (Fin 4) ℂ) (D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i j : Fin (2 ^ n)) :
    (embedGate2 n c t G hct * D) i j =
      ∑ x : Fin 2, ∑ y : Fin 2,
        G ⟨(bitOf i.val (inVtx c)).val * 2 + (bitOf i.val (inVtx t)).val, by omega⟩
            ⟨x.val * 2 + y.val, by omega⟩ *
          D (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j := by
  have hinc : inVtx c < n := inVtx_lt c
  have hint : inVtx t < n := inVtx_lt t
  have hinne : inVtx c ≠ inVtx t := inVtx_ne_of_ne hct
  set g : Fin 2 × Fin 2 → Fin (2 ^ n) :=
    fun p => setBit n (setBit n i ⟨inVtx c, hinc⟩ p.1) ⟨inVtx t, hint⟩ p.2 with hg
  have hbc : ∀ p : Fin 2 × Fin 2, bitOf (g p).val (inVtx c) = p.1 := by
    intro p
    rw [hg, bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ p.2 hinc (by simpa using hinne)]
    exact bitOf_setBit_self n i ⟨inVtx c, hinc⟩ p.1
  have hbt : ∀ p : Fin 2 × Fin 2, bitOf (g p).val (inVtx t) = p.2 := fun p =>
    bitOf_setBit_self n _ ⟨inVtx t, hint⟩ p.2
  have hbo : ∀ (p : Fin 2 × Fin 2) (l : ℕ), l < n → l ≠ inVtx c → l ≠ inVtx t →
      bitOf (g p).val l = bitOf i.val l := by
    intro p l hl hlc hlt
    rw [hg, bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ p.2 hl hlt,
      bitOf_setBit_of_ne n i ⟨inVtx c, hinc⟩ p.1 hl hlc]
  have hcond : ∀ p : Fin 2 × Fin 2,
      ∀ k : Fin n, k ≠ c → k ≠ t → bitOf i.val (inVtx k) = bitOf (g p).val (inVtx k) := by
    intro p k hkc hkt
    exact (hbo p (inVtx k) (inVtx_lt k) (fun h => hkc (inVtx_injective h))
      (fun h => hkt (inVtx_injective h))).symm
  have hgate : ∀ p : Fin 2 × Fin 2, embedGate2 n c t G hct i (g p) =
      G ⟨(bitOf i.val (inVtx c)).val * 2 + (bitOf i.val (inVtx t)).val, by omega⟩
        ⟨p.1.val * 2 + p.2.val, by omega⟩ := by
    intro p
    rw [embedGate2_apply_bitOf, ite_eq_left (hcond p)]
    congr 1
    refine Fin.ext ?_
    show (bitOf (g p).val (inVtx c)).val * 2 + (bitOf (g p).val (inVtx t)).val
      = p.1.val * 2 + p.2.val
    rw [hbc p, hbt p]
  have hinj : ∀ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)),
      ∀ q ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), g p = g q → p = q := by
    intro p _ q _ h
    exact Prod.ext (by rw [← hbc p, ← hbc q, h]) (by rw [← hbt p, ← hbt q, h])
  rw [Matrix.mul_apply,
    ← Finset.sum_subset (Finset.subset_univ (Finset.image g Finset.univ)) ?_,
    Finset.sum_image hinj, Fintype.sum_prod_type]
  · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hgate (x, y)]
  · intro s _ hs
    rw [embedGate2_apply_bitOf, ite_eq_right, zero_mul]
    intro hall
    refine hs (Finset.mem_image.2 ⟨(bitOf s.val (inVtx c), bitOf s.val (inVtx t)),
      Finset.mem_univ _, ?_⟩)
    refine Fin.ext (eq_of_bitOf_eq (g _).isLt s.isLt fun l hl => ?_)
    by_cases hlt : l = inVtx t
    · subst hlt
      exact hbt _
    · by_cases hlc : l = inVtx c
      · subst hlc
        exact hbc _
      · have hk : inVtx (⟨n - 1 - l, by omega⟩ : Fin n) = l := by
          show n - 1 - (n - 1 - l) = l
          omega
        rw [hbo _ l hl hlc hlt, ← hk]
        exact hall _ (fun h => hlc (by rw [← hk, h])) (fun h => hlt (by rw [← hk, h]))


/-! ## The cross block as a matrix identity -/

/-- The high bit of a two-bit index. -/
def hiBit (p : Fin 4) : Fin 2 := ⟨p.val / 2, by have := p.isLt; omega⟩

/-- The low bit of a two-bit index. -/
def loBit (p : Fin 4) : Fin 2 := ⟨p.val % 2, by omega⟩

@[simp] lemma hiBit_mk (x y : Fin 2) :
    hiBit ⟨x.val * 2 + y.val, by omega⟩ = x := by
  refine Fin.ext ?_
  show (x.val * 2 + y.val) / 2 = x.val
  have := y.isLt
  omega

@[simp] lemma loBit_mk (x y : Fin 2) :
    loBit ⟨x.val * 2 + y.val, by omega⟩ = y := by
  refine Fin.ext ?_
  show (x.val * 2 + y.val) % 2 = y.val
  have := y.isLt
  omega

/-- The gate a cross block applies: each wire's Hadamard, and the cross edge's
    factor between the two fresh bits. -/
def crossGate : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun p q =>
  hadamardMatrix (hiBit q) (loBit q) *
    (hadamardMatrix (hiBit p) (hiBit q) * hadamardMatrix (loBit p) (loBit q))

open CatCrypt.Quantum.QCircuit in
/-- **A cross block applies `crossGate` to its two wires.** Every edge is a
    Hadamard edge, and the cross edge is the only unpaired one, so it is the
    single source of a scalar. -/
theorem graphDenote_appendCross (B : Builder n) (c t : Fin n) (hct : c ≠ t) :
    graphDenote (toGraph (B.appendCross c t hct)) =
      embedGate2 n c t crossGate hct * graphDenote (toGraph B) := by
  have hsubc : outVtx c - n = inVtx c := by unfold outVtx inVtx; omega
  have hsubt : outVtx t - n = inVtx t := by unfold outVtx inVtx; omega
  ext i j
  have hout : ∀ (r : Fin n) (b : Fin (toGraph B).totalVertices → Fin 2),
      compatible (toGraph B) i j b →
      natAssign B b (outVtx r) = bitOf i.val (inVtx r) := by
    intro r b hb
    have h1 : n ≤ outVtx r := n_le_outVtx r
    have h2 : outVtx r < 2 * n := outVtx_lt r
    have h3 : outVtx r - n = inVtx r := by unfold outVtx inVtx; omega
    rw [show outVtx r = (outIdx B r).val from rfl, natAssign_apply,
      compatible_output B i j b hb (outIdx B r) (by simpa using h1) (by simpa using h2),
      outIdx_val, h3]
  rw [graphDenote_appendCross_apply, embedGate2_mul_apply]
  simp only [graphDenote_setBit_out2 B c t hct i j, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : compatible (toGraph B) i j b
  · rw [ite_eq_left hc, hout c b hc, hout t b hc, crossGate, Matrix.of_apply,
      hiBit_mk, loBit_mk, hiBit_mk, loBit_mk,
      hadamardMatrix_symm (natAssign B b (B.frontier t)) y,
      hadamardMatrix_symm (natAssign B b (B.frontier c)) x]
    ring
  · rw [ite_eq_right hc]
    ring

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- The scalar identity behind the `CZ` block: a matched pair of bits weighs the
    Hadamard entry, which is `(√2)⁻¹` times the controlled-Z entry. -/
lemma delta_hadamard_eq_cz (a b x y : Fin 2) :
    (if a = x then (1 : ℂ) else 0) * ((if b = y then (1 : ℂ) else 0) * hadamardMatrix x y) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        QCircuit.czGate ⟨a.val * 2 + b.val, by omega⟩ ⟨x.val * 2 + y.val, by omega⟩ := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num [QCircuit.czGate, hadamardMatrix, Matrix.of_apply, one_div]


lemma sum_hadamard_mul_hadamard' (u v : Fin 2) :
    (∑ w : Fin 2, hadamardMatrix u w * hadamardMatrix w v) = if u = v then 1 else 0 := by
  rw [← sum_hadamard_mul_hadamard u v]
  exact Finset.sum_congr rfl fun w _ => by rw [hadamardMatrix_symm w v]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- The two Hadamards against a cross block's gate are `(√2)⁻¹` times
    controlled-Z: each wire's pair of Hadamard edges contracts and the cross
    edge's factor is what is left. -/
lemma hadamards_mul_crossGate (n : ℕ) (c t : Fin n) (hct : c ≠ t) :
    embedGate1 n t hadamard * (embedGate1 n c hadamard * embedGate2 n c t crossGate hct) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • embedGate2 n c t QCircuit.czGate hct := by
  have hH : hadamard = hadamardMatrix := rfl
  have hinc : inVtx c < n := inVtx_lt c
  have hint : inVtx t < n := inVtx_lt t
  have hinne : inVtx c ≠ inVtx t := inVtx_ne_of_ne hct
  ext i j
  have hexp : ∀ y x : Fin 2,
      embedGate2 n c t crossGate hct
          (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x) j =
        (if ∀ k : Fin n, k ≠ c → k ≠ t → bitOf i.val (inVtx k) = bitOf j.val (inVtx k) then
          crossGate ⟨x.val * 2 + y.val, by omega⟩
            ⟨(bitOf j.val (inVtx c)).val * 2 + (bitOf j.val (inVtx t)).val, by omega⟩
        else 0) := by
    intro y x
    have hbc : bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val (inVtx c)
        = x := bitOf_setBit_self n _ ⟨inVtx c, hinc⟩ x
    have hbt : bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val (inVtx t)
        = y := by
      rw [bitOf_setBit_of_ne n _ ⟨inVtx c, hinc⟩ x hint (by simpa using hinne.symm)]
      exact bitOf_setBit_self n i ⟨inVtx t, hint⟩ y
    have hbo : ∀ l : ℕ, l < n → l ≠ inVtx c → l ≠ inVtx t →
        bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val l
          = bitOf i.val l := by
      intro l hl hlc hlt
      rw [bitOf_setBit_of_ne n _ ⟨inVtx c, hinc⟩ x hl hlc,
        bitOf_setBit_of_ne n i ⟨inVtx t, hint⟩ y hl hlt]
    rw [embedGate2_apply_bitOf]
    refine if_congr ?_ ?_ rfl
    · constructor
      · intro h k hkc hkt
        rw [← hbo (inVtx k) (inVtx_lt k) (fun hh => hkc (inVtx_injective hh))
          (fun hh => hkt (inVtx_injective hh))]
        exact h k hkc hkt
      · intro h k hkc hkt
        rw [hbo (inVtx k) (inVtx_lt k) (fun hh => hkc (inVtx_injective hh))
          (fun hh => hkt (inVtx_injective hh))]
        exact h k hkc hkt
    · have hidx : (⟨(bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val
            (inVtx c)).val * 2 +
          (bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val
            (inVtx t)).val, by omega⟩ : Fin 4)
        = ⟨x.val * 2 + y.val, by omega⟩ := by
        refine Fin.ext ?_
        show (bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val
            (inVtx c)).val * 2 +
          (bitOf (setBit n (setBit n i ⟨inVtx t, hint⟩ y) ⟨inVtx c, hinc⟩ x).val
            (inVtx t)).val = x.val * 2 + y.val
        rw [hbc, hbt]
      rw [hidx]
  rw [Matrix.smul_apply, embedGate2_apply_bitOf, embedGate1_mul_apply]
  have houter : ∀ y : Fin 2,
      (embedGate1 n c hadamard * embedGate2 n c t crossGate hct)
          (setBit n i ⟨inVtx t, hint⟩ y) j =
        (if ∀ k : Fin n, k ≠ c → k ≠ t → bitOf i.val (inVtx k) = bitOf j.val (inVtx k) then
          (if bitOf i.val (inVtx c) = bitOf j.val (inVtx c) then (1 : ℂ) else 0) *
            (hadamardMatrix (bitOf j.val (inVtx c)) (bitOf j.val (inVtx t)) *
              hadamardMatrix y (bitOf j.val (inVtx t)))
        else 0) := by
    intro y
    rw [embedGate1_mul_apply, hH,
      bitOf_setBit_of_ne n i ⟨inVtx t, hint⟩ y hinc (by simpa using hinne)]
    by_cases hcond : ∀ k : Fin n, k ≠ c → k ≠ t → bitOf i.val (inVtx k) = bitOf j.val (inVtx k)
    · rw [ite_eq_left hcond, ← sum_hadamard_mul_hadamard' (bitOf i.val (inVtx c))
        (bitOf j.val (inVtx c)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hexp y x, ite_eq_left hcond, crossGate, Matrix.of_apply, hiBit_mk, loBit_mk,
        hiBit_mk, loBit_mk]
      ring
    · rw [ite_eq_right hcond]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hexp y x, ite_eq_right hcond, mul_zero]
  simp only [houter]
  simp only [hH]
  by_cases hcond : ∀ k : Fin n, k ≠ c → k ≠ t → bitOf i.val (inVtx k) = bitOf j.val (inVtx k)
  · simp only [ite_eq_left hcond, smul_eq_mul]
    rw [show (∑ y : Fin 2, hadamardMatrix (bitOf i.val (inVtx t)) y *
            ((if bitOf i.val (inVtx c) = bitOf j.val (inVtx c) then (1 : ℂ) else 0) *
              (hadamardMatrix (bitOf j.val (inVtx c)) (bitOf j.val (inVtx t)) *
                hadamardMatrix y (bitOf j.val (inVtx t)))))
          = (if bitOf i.val (inVtx c) = bitOf j.val (inVtx c) then (1 : ℂ) else 0) *
            ((if bitOf i.val (inVtx t) = bitOf j.val (inVtx t) then (1 : ℂ) else 0) *
              hadamardMatrix (bitOf j.val (inVtx c)) (bitOf j.val (inVtx t))) from by
        rw [← sum_hadamard_mul_hadamard' (bitOf i.val (inVtx t)) (bitOf j.val (inVtx t)),
          Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring]
    exact delta_hadamard_eq_cz _ _ _ _
  · simp only [ite_eq_right hcond, mul_zero, Finset.sum_const_zero, smul_zero]


open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- A degenerate two-qubit gate emits nothing and denotes the identity. -/
lemma gateBlock_denote_CZ_self (B : Builder n) (c : Fin n) :
    graphDenote (toGraph (gateBlock (Gate.CZ c c) B)) =
      gateEmbedding (Gate.CZ c c) * graphDenote (toGraph B) := by
  show graphDenote (toGraph (if h : c = c then B else _)) =
    (if h : c = c then (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) else _) * _
  rw [dite_eq_left rfl, dite_eq_left rfl, one_mul]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- **The `CZ` block denotes controlled-Z, up to `(√2)⁻¹`.** The cross edge is
    the construction's only unpaired Hadamard edge, so it is the only scalar. -/
lemma gateBlock_denote_CZ (B : Builder n) (c t : Fin n) (h : c ≠ t) :
    graphDenote (toGraph (gateBlock (Gate.CZ c t) B)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (gateEmbedding (Gate.CZ c t) * graphDenote (toGraph B)) := by
  have hgb : gateBlock (Gate.CZ c t) B = ((B.appendCross c t h).append c 0).append t 0 := by
    show (if hh : c = t then B else ((B.appendCross c t hh).append c 0).append t 0) = _
    rw [dite_eq_right h]
  have hge : gateEmbedding (Gate.CZ c t) = embedGate2 n c t QCircuit.czGate h := by
    show (if hh : c = t then (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      else embedGate2 n c t QCircuit.czGate hh) = _
    rw [dite_eq_right h]
  rw [hgb, hge, graphDenote_append, graphDenote_append, rzGate_zero, mul_one,
    graphDenote_appendCross,
    ← Matrix.mul_assoc (embedGate1 n c hadamard) (embedGate2 n c t crossGate h),
    ← Matrix.mul_assoc (embedGate1 n t hadamard), hadamards_mul_crossGate,
    Matrix.smul_mul]


lemma hadamard_inv_sqrt : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div]

/-- Two Hadamard entries in the same column combine into one, at `(√2)⁻¹`. -/
lemma hadamard_mul_hadamard_row (p q v : Fin 2) :
    hadamardMatrix p v * hadamardMatrix q v =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * hadamardMatrix (p + q) v := by
  rw [hadamardMatrix_apply, hadamardMatrix_apply, hadamardMatrix_apply, hadamard_inv_sqrt]
  fin_cases p <;> fin_cases q <;> fin_cases v <;> norm_num [Fin.add_def]

/-- Three Hadamard edges meeting a summed bit contract to one delta at
    `(√2)⁻¹`. -/
lemma sum_hadamard_triple (p q r : Fin 2) :
    (∑ v : Fin 2, hadamardMatrix p v * (hadamardMatrix q v * hadamardMatrix v r)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if p + q = r then 1 else 0) := by
  rw [← sum_hadamard_mul_hadamard' (p + q) r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, hadamard_mul_hadamard_row p q v, mul_assoc]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- The scalar identity behind the `CNOT` block. -/
lemma delta_triple_eq_cnot (a b x y : Fin 2) :
    (if a = x then (1 : ℂ) else 0) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x + b = y then (1 : ℂ) else 0)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        cnot ⟨a.val * 2 + b.val, by omega⟩ ⟨x.val * 2 + y.val, by omega⟩ := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    simp [cnot, Matrix.of_apply]

/-- The position at index `l`, as the wire whose `inVtx` it is. -/
def wireOf (n : ℕ) (l : ℕ) (hl : l < n) : Fin n := ⟨n - 1 - l, by omega⟩

@[simp] lemma inVtx_wireOf (n l : ℕ) (hl : l < n) : inVtx (wireOf n l hl) = l := by
  show n - 1 - (n - 1 - l) = l
  omega

open CatCrypt.Quantum.QCircuit in
/-- `embedGate2`'s side condition over bit positions, the form `embedGate1`
    states its own in. -/
lemma embedGate2_apply_bitOf' (n : ℕ) (c t : Fin n) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (hct : c ≠ t) (r s : Fin (2 ^ n)) :
    embedGate2 n c t G hct r s =
      if ∀ l : Fin n, l.val ≠ inVtx c → l.val ≠ inVtx t →
          bitOf r.val l.val = bitOf s.val l.val then
        G ⟨(bitOf r.val (inVtx c)).val * 2 + (bitOf r.val (inVtx t)).val, by omega⟩
          ⟨(bitOf s.val (inVtx c)).val * 2 + (bitOf s.val (inVtx t)).val, by omega⟩
      else 0 := by
  rw [embedGate2_apply_bitOf]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h l hlc hlt
    have hk := h (wireOf n l.val l.isLt)
    rw [inVtx_wireOf] at hk
    exact hk (fun hh => hlc (by rw [← inVtx_wireOf n l.val l.isLt, hh]))
      (fun hh => hlt (by rw [← inVtx_wireOf n l.val l.isLt, hh]))
  · intro h k hkc hkt
    exact h ⟨inVtx k, inVtx_lt k⟩ (fun hh => hkc (inVtx_injective hh))
      (fun hh => hkt (inVtx_injective hh))

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- The target wire's Hadamard read at a row whose two wire bits have been set:
    it survives only when the control bit already matches the column's. This is
    the leaf of the `CNOT` block's composition. -/
lemma embedGate1_at_double_setBit (n : ℕ) (c t : Fin n) (hct : c ≠ t)
    (i j : Fin (2 ^ n)) (u v : Fin 2) :
    embedGate1 n t hadamard
        (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ u) ⟨inVtx t, inVtx_lt t⟩ v) j =
      (if ∀ l : Fin n, l.val ≠ inVtx c → l.val ≠ inVtx t →
            bitOf i.val l.val = bitOf j.val l.val then
        (if u = bitOf j.val (inVtx c) then
          hadamardMatrix v (bitOf j.val (inVtx t)) else 0)
      else 0) := by
  have hH : hadamard = hadamardMatrix := rfl
  have hinc : inVtx c < n := inVtx_lt c
  have hint : inVtx t < n := inVtx_lt t
  have hinne : inVtx c ≠ inVtx t := inVtx_ne_of_ne hct
  have hbt : bitOf (setBit n (setBit n i ⟨inVtx c, hinc⟩ u) ⟨inVtx t, hint⟩ v).val (inVtx t)
      = v := bitOf_setBit_self n _ ⟨inVtx t, hint⟩ v
  have hbc : bitOf (setBit n (setBit n i ⟨inVtx c, hinc⟩ u) ⟨inVtx t, hint⟩ v).val (inVtx c)
      = u := by
    rw [bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ v hinc (by simpa using hinne)]
    exact bitOf_setBit_self n i ⟨inVtx c, hinc⟩ u
  have hbo : ∀ l : ℕ, l < n → l ≠ inVtx c → l ≠ inVtx t →
      bitOf (setBit n (setBit n i ⟨inVtx c, hinc⟩ u) ⟨inVtx t, hint⟩ v).val l
        = bitOf i.val l := by
    intro l hl hlc hlt
    rw [bitOf_setBit_of_ne n _ ⟨inVtx t, hint⟩ v hl hlt,
      bitOf_setBit_of_ne n i ⟨inVtx c, hinc⟩ u hl hlc]
  rw [embedGate1_apply_bitOf, hH, hbt]
  by_cases hcond : ∀ l : Fin n, l.val ≠ inVtx c → l.val ≠ inVtx t →
      bitOf i.val l.val = bitOf j.val l.val
  · rw [ite_eq_left hcond]
    by_cases hu : u = bitOf j.val (inVtx c)
    · rw [ite_eq_left hu, ite_eq_left]
      intro l hl
      by_cases hlc : l.val = inVtx c
      · rw [show l = (⟨inVtx c, hinc⟩ : Fin n) from Fin.ext hlc, hbc, hu]
      · rw [hbo l.val l.isLt hlc hl]
        exact hcond l hlc hl
    · rw [ite_eq_right hu, ite_eq_right]
      intro hall
      exact hu (by rw [← hbc]; exact hall ⟨inVtx c, hinc⟩ (by simpa using hinne))
  · rw [ite_eq_right hcond, ite_eq_right]
    intro hall
    refine hcond fun l hlc hlt => ?_
    rw [← hbo l.val l.isLt hlc hlt]
    exact hall l hlt


/-- A double sum whose inner factor pins the outer index collapses to a single
    sum. Stated generically so no dependent index reaches `Finset.sum_ite_eq'`. -/
lemma sum_pair_collapse (w : Fin 2) (F : Fin 2 → Fin 2 → ℂ) (G : Fin 2 → ℂ) :
    (∑ u : Fin 2, ∑ v : Fin 2, F u v * (if u = w then G v else 0)) =
      ∑ v : Fin 2, F w v * G v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ w (fun u => F u v * G v), ite_eq_left (Finset.mem_univ _)]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- The cross block's gate with the target wire's Hadamard on both sides is
    `(√2)⁻¹` times controlled-NOT. -/
lemma crossGate_conj_hadamard (n : ℕ) (c t : Fin n) (hct : c ≠ t) :
    embedGate1 n c hadamard * (embedGate2 n c t crossGate hct * embedGate1 n t hadamard) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • embedGate2 n c t cnot hct := by
  have hH : hadamard = hadamardMatrix := rfl
  have hinc : inVtx c < n := inVtx_lt c
  have hint : inVtx t < n := inVtx_lt t
  have hinne : inVtx c ≠ inVtx t := inVtx_ne_of_ne hct
  ext i j
  have hmid : ∀ x : Fin 2,
      (embedGate2 n c t crossGate hct * embedGate1 n t hadamard)
          (setBit n i ⟨inVtx c, hinc⟩ x) j =
        (if ∀ l : Fin n, l.val ≠ inVtx c → l.val ≠ inVtx t →
              bitOf i.val l.val = bitOf j.val l.val then
          hadamardMatrix x (bitOf j.val (inVtx c)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (if bitOf j.val (inVtx c) + bitOf i.val (inVtx t) = bitOf j.val (inVtx t)
                then (1 : ℂ) else 0))
        else 0) := by
    intro x
    have hrc : bitOf (setBit n i ⟨inVtx c, hinc⟩ x).val (inVtx c) = x :=
      bitOf_setBit_self n i ⟨inVtx c, hinc⟩ x
    have hrt : bitOf (setBit n i ⟨inVtx c, hinc⟩ x).val (inVtx t) = bitOf i.val (inVtx t) :=
      bitOf_setBit_of_ne n i ⟨inVtx c, hinc⟩ x hint (by simpa using hinne.symm)
    rw [embedGate2_mul_apply]
    simp only [embedGate1_at_double_setBit n c t hct, hrc, hrt, setBit_idem]
    by_cases hcond : ∀ l : Fin n, l.val ≠ inVtx c → l.val ≠ inVtx t →
        bitOf i.val l.val = bitOf j.val l.val
    · simp only [ite_eq_left hcond]
      rw [sum_pair_collapse (bitOf j.val (inVtx c))
          (fun u v => crossGate ⟨x.val * 2 + (bitOf i.val (inVtx t)).val, by omega⟩
            ⟨u.val * 2 + v.val, by omega⟩)
          (fun v => hadamardMatrix v (bitOf j.val (inVtx t))),
        ← sum_hadamard_triple (bitOf j.val (inVtx c)) (bitOf i.val (inVtx t))
          (bitOf j.val (inVtx t)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [crossGate, Matrix.of_apply, hiBit_mk, loBit_mk, hiBit_mk, loBit_mk]
      ring
    · simp only [ite_eq_right hcond, mul_zero, Finset.sum_const_zero]
  rw [Matrix.smul_apply, embedGate2_apply_bitOf', embedGate1_mul_apply]
  simp only [hmid]
  simp only [hH]
  by_cases hcond : ∀ l : Fin n, l.val ≠ inVtx c → l.val ≠ inVtx t →
      bitOf i.val l.val = bitOf j.val l.val
  · simp only [ite_eq_left hcond, smul_eq_mul]
    rw [show (∑ x : Fin 2, hadamardMatrix (bitOf i.val (inVtx c)) x *
            (hadamardMatrix x (bitOf j.val (inVtx c)) *
              (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (if bitOf j.val (inVtx c) + bitOf i.val (inVtx t) = bitOf j.val (inVtx t)
                  then (1 : ℂ) else 0))))
          = (if bitOf i.val (inVtx c) = bitOf j.val (inVtx c) then (1 : ℂ) else 0) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (if bitOf j.val (inVtx c) + bitOf i.val (inVtx t) = bitOf j.val (inVtx t)
                then (1 : ℂ) else 0)) from by
        rw [← sum_hadamard_mul_hadamard' (bitOf i.val (inVtx c)) (bitOf j.val (inVtx c)),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by ring]
    exact delta_triple_eq_cnot _ _ _ _
  · simp only [ite_eq_right hcond, mul_zero, Finset.sum_const_zero, smul_zero]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- A degenerate `CNOT` emits nothing and denotes the identity. -/
lemma gateBlock_denote_CNOT_self (B : Builder n) (c : Fin n) :
    graphDenote (toGraph (gateBlock (Gate.CNOT c c) B)) =
      gateEmbedding (Gate.CNOT c c) * graphDenote (toGraph B) := by
  show graphDenote (toGraph (if h : c = c then B else _)) =
    (if h : c = c then (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) else _) * _
  rw [dite_eq_left rfl, dite_eq_left rfl, one_mul]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- **The `CNOT` block denotes controlled-NOT, up to `(√2)⁻¹`.** Its two parity
    vertices sit asymmetrically — one on the target before the cross, one on the
    control after — which is what makes the block `H_t · CZ · H_t`. -/
lemma gateBlock_denote_CNOT (B : Builder n) (c t : Fin n) (h : c ≠ t) :
    graphDenote (toGraph (gateBlock (Gate.CNOT c t) B)) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (gateEmbedding (Gate.CNOT c t) * graphDenote (toGraph B)) := by
  have hgb : gateBlock (Gate.CNOT c t) B = ((B.append t 0).appendCross c t h).append c 0 := by
    show (if hh : c = t then B else ((B.append t 0).appendCross c t hh).append c 0) = _
    rw [dite_eq_right h]
  have hge : gateEmbedding (Gate.CNOT c t) = embedGate2 n c t cnot h := by
    show (if hh : c = t then (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      else embedGate2 n c t cnot hh) = _
    rw [dite_eq_right h]
  rw [hgb, hge, graphDenote_append, graphDenote_appendCross, graphDenote_append]
  simp only [rzGate_zero, mul_one]
  rw [← Matrix.mul_assoc (embedGate2 n c t crossGate h) (embedGate1 n t hadamard),
    ← Matrix.mul_assoc (embedGate1 n c hadamard), crossGate_conj_hadamard, Matrix.smul_mul]
/-! ## Structural checks on small circuits

The adjacency of a translated circuit is decidable, so the shape of the
construction can be checked outright before the denotation chain is built. -/

open CatCrypt.Quantum.QCircuit in
/-- One wire, no gates: the seed vertex joined to the input and the output. -/
example : (circuitToGraph (n := 1) .empty).numInterior = 1 := by decide

open CatCrypt.Quantum.QCircuit in
/-- The seed's input edge. -/
example : (circuitToGraph (n := 1) .empty).adj ⟨0, by decide⟩ ⟨2, by decide⟩ = true := by
  decide

open CatCrypt.Quantum.QCircuit in
/-- The seed's output edge. -/
example : (circuitToGraph (n := 1) .empty).adj ⟨1, by decide⟩ ⟨2, by decide⟩ = true := by
  decide

open CatCrypt.Quantum.QCircuit in
/-- The seed joins no input directly to an output. -/
example : (circuitToGraph (n := 1) .empty).adj ⟨0, by decide⟩ ⟨1, by decide⟩ = false := by
  decide

open CatCrypt.Quantum.QCircuit in
/-- A Hadamard adds one vertex. -/
example :
    (circuitToGraph (n := 1)
      (Circuit.gate (Gate.H ⟨0, by decide⟩) .empty)).numInterior = 2 := by
  decide

open CatCrypt.Quantum.QCircuit in
/-- A `T` gate adds two. -/
example :
    (circuitToGraph (n := 1)
      (Circuit.gate (Gate.T ⟨0, by decide⟩) .empty)).numInterior = 3 := by
  decide

open CatCrypt.Quantum.QCircuit in
/-- A degenerate `CNOT` adds none. -/
example :
    (circuitToGraph (n := 1)
      (Circuit.gate (Gate.CNOT ⟨0, by decide⟩ ⟨0, by decide⟩) .empty)).numInterior
      = 1 := by decide

open CatCrypt.Quantum.QCircuit in
/-- A `CNOT` on two wires adds four. -/
example :
    (circuitToGraph (n := 2)
      (Circuit.gate (Gate.CNOT ⟨0, by decide⟩ ⟨1, by decide⟩) .empty)).numInterior = 6 := by
  decide

open CatCrypt.Quantum.QCircuit in
/-- After a Hadamard the output is joined to the fresh vertex, not to the seed. -/
example :
    (circuitToGraph (n := 1) (Circuit.gate (Gate.H ⟨0, by decide⟩) .empty)).adj
      ⟨1, by decide⟩ ⟨3, by decide⟩ = true := by decide

open CatCrypt.Quantum.QCircuit in
/-- and the seed's old edge to the output is gone. -/
example :
    (circuitToGraph (n := 1) (Circuit.gate (Gate.H ⟨0, by decide⟩) .empty)).adj
      ⟨1, by decide⟩ ⟨2, by decide⟩ = false := by decide
end Builder

end CatCrypt.Quantum.ZXGraph

end
