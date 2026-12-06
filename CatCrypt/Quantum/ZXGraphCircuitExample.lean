/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphCircuitDenote

/-!
# Circuit pairs identified by a graph rewrite

Two phase-`0` spiders appended to one wire are the two fresh vertices of
`ZXGraph.extendEdge` applied to that wire's output edge, so
`graphDenote_extendEdge` — the boundary-extension rule of the graph calculus —
identifies the two graphs on the nose. Feeding that identification to
`unitaryDenote_eq_of_graphEquiv` equates the unitary channels of circuits with
different gate lists and different `circuitCost`.

## Main results

* `graphDenote_append_zero_twice`: appending two phase-`0` spiders to a wire
  leaves `graphDenote` unchanged, by the edge extension of that wire's output
  edge.
* `unitaryDenote_hh_eq_empty`: `H q; H q` and the empty circuit have the same
  unitary channel, concluded through `unitaryDenote_eq_of_graphEquiv`.
* `unitaryDenote_hhhh_eq_hh`: four Hadamards and two Hadamards on one wire have
  the same unitary channel, likewise.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.ZXBridge

variable {n : ℕ}

/-! ## The wire's current vertex as a graph index -/

/-- The interior vertex carrying wire `q`, as an index of `toGraph B`. -/
def frontierIdx (B : Builder n) (q : Fin n) : Fin (toGraph B).totalVertices :=
  ⟨B.frontier q, by
    have := (B.frontier_interior q).2
    simp only [toGraph_totalVertices]
    omega⟩

@[simp] lemma frontierIdx_val (B : Builder n) (q : Fin n) :
    (frontierIdx B q).val = B.frontier q := rfl

/-- The edge joining a wire's output to the vertex carrying that wire. -/
lemma adj_frontierIdx_outIdx (B : Builder n) (q : Fin n) :
    (toGraph B).adj (frontierIdx B q) (outIdx B q) = true := by
  show B.adj (B.frontier q) (outVtx q) = true
  rw [B.adj_symm]
  exact (B.outClean q (B.frontier q)).2 rfl

/-! ## Two phase-`0` appends are the edge extension -/

/-- The adjacency identity behind `appendAdj_zero_twice_eq_extendAdjNat`, with
    the output vertex `o`, the wire's vertex `f`, the two fresh vertices `w`,
    `w + 1` and the underlying adjacency taken as data. -/
lemma appendAdj_extendAdjNat_aux (o f w : ℕ) (adj : ℕ → ℕ → Bool) (a b : ℕ)
    (hof : o < f) (hfw : f < w)
    (hbound : ∀ x y : ℕ, ¬ (x < w ∧ y < w) → adj x y = false) :
    (if (a = o ∧ b = w) ∨ (a = w ∧ b = o) then false
      else if ((a = w ∧ b = w + 1) ∨ (a = w + 1 ∧ b = w)) ∨
          (a = w + 1 ∧ b = o) ∨ (a = o ∧ b = w + 1) then true
      else if (a = o ∧ b = f) ∨ (a = f ∧ b = o) then false
      else if ((a = f ∧ b = w) ∨ (a = w ∧ b = f)) ∨ (a = w ∧ b = o) ∨ (a = o ∧ b = w) then true
      else adj a b) =
    (if ((a = w ∧ b = w + 1) ∨ (a = w ∧ b = f) ∨ (a = w + 1 ∧ b = o)) ∨
        ((b = w ∧ a = w + 1) ∨ (b = w ∧ a = f) ∨ (b = w + 1 ∧ a = o)) then true
      else if (a = f ∧ b = o) ∨ (b = f ∧ a = o) then false
      else if _ha : a < w then (if _hb : b < w then adj a b else false) else false) := by
  by_cases hab : a < w ∧ b < w
  · obtain ⟨haw, hbw⟩ := hab
    have h1 : a ≠ w := by omega
    have h2 : a ≠ w + 1 := by omega
    have h3 : b ≠ w := by omega
    have h4 : b ≠ w + 1 := by omega
    simp only [h1, h2, h3, h4, false_and, and_false, or_false,
      ite_false, dite_eq_left haw, dite_eq_left hbw]
    split_ifs <;> first | rfl | omega
  · rw [hbound a b hab]
    by_cases haw : a < w
    · have hbw : ¬ b < w := fun h => hab ⟨haw, h⟩
      have h1 : a ≠ w := by omega
      have h2 : a ≠ w + 1 := by omega
      have h3 : b ≠ o := by omega
      have h4 : b ≠ f := by omega
      simp only [h1, h2, h3, h4, and_false, false_and, or_false, false_or, ite_false,
        dite_eq_left haw, dite_eq_right hbw]
      split_ifs <;> first | rfl | omega
    · have h1 : a ≠ o := by omega
      have h2 : a ≠ f := by omega
      simp only [h1, h2, and_false, false_and, or_false, false_or, ite_false, dite_eq_right haw]
      split_ifs <;> first | rfl | omega

/-- The adjacency of two phase-`0` appends to wire `q`, at natural-number
    indices, is the adjacency of the edge extension of that wire's output
    edge. -/
lemma appendAdj_zero_twice_eq_extendAdjNat (B : Builder n) (q : Fin n) (a b : ℕ) :
    appendAdj (B.append q 0) q a b =
      ZXGraph.extendAdjNat (toGraph B) (frontierIdx B q) (outIdx B q) a b := by
  have hout : outVtx q < 2 * n := outVtx_lt q
  have hf1 : 2 * n ≤ B.frontier q := (B.frontier_interior q).1
  have hf2 : B.frontier q < 2 * n + B.numI := (B.frontier_interior q).2
  have hbound : ∀ x y : ℕ, ¬ (x < 2 * n + B.numI ∧ y < 2 * n + B.numI) → B.adj x y = false := by
    intro x y hxy
    by_contra hc
    exact hxy (B.adj_bounded x y (by simpa using hc))
  have e1 : (B.append q 0).frontier q = 2 * n + B.numI := Function.update_self _ _ _
  have e2 : ∀ x y : ℕ, (B.append q 0).adj x y = appendAdj B q x y := fun _ _ => rfl
  unfold appendAdj
  rw [e1, e2]
  simp only [append_numI, appendAdj, ZXGraph.extendAdjNat, ZXGraph.adjNat, frontierIdx_val,
    outIdx_val, toGraph_totalVertices, toGraph_adj, Bool.or_eq_true, pairEq_iff]
  exact appendAdj_extendAdjNat_aux (outVtx q) (B.frontier q) (2 * n + B.numI) B.adj a b
    (by omega) hf2 hbound

/-- The phases of two phase-`0` appends are the phases of the edge extension. -/
lemma phase_zero_twice_eq_extendEdge (B : Builder n) (q : Fin n)
    (v : Fin (toGraph ((B.append q 0).append q 0)).totalVertices)
    (hv : (toGraph ((B.append q 0).append q 0)).isInterior v) :
    (toGraph ((B.append q 0).append q 0)).phase
        (ZXGraph.interiorIndex _ v hv) =
      ((toGraph B).extendEdge (frontierIdx B q) (outIdx B q)).phase
        (Fin.cast rfl (ZXGraph.interiorIndex _ v hv)) := by
  have hvi : n + n ≤ v.val := hv
  have hvl : v.val < 2 * n + (B.numI + 1 + 1) := by
    have := v.isLt
    simpa only [toGraph_totalVertices, append_numI] using this
  show (if 2 * n + (v.val - (n + n)) = 2 * n + (B.numI + 1) then (0 : ℝ)
      else if 2 * n + (v.val - (n + n)) = 2 * n + B.numI then 0
      else B.phase (2 * n + (v.val - (n + n)))) =
    if _h : v.val - (n + n) < B.numI then B.phase (2 * n + (v.val - (n + n))) else 0
  split_ifs <;> first | rfl | omega

/-- **Appending two phase-`0` spiders to a wire preserves the denotation.** The
    two fresh vertices are those of `ZXGraph.extendEdge` on the edge joining the
    wire's output to the vertex carrying it. -/
theorem graphDenote_append_zero_twice (B : Builder n) (q : Fin n) :
    graphDenote (toGraph ((B.append q 0).append q 0)) = graphDenote (toGraph B) := by
  refine Eq.trans (ZXGraph.graphDenote_congr_shared _
      ((toGraph B).extendEdge (frontierIdx B q) (outIdx B q)) rfl ?_ ?_)
    (ZXGraph.graphDenote_extendEdge (toGraph B) (frontierIdx B q) (outIdx B q)
      (adj_frontierIdx_outIdx B q))
  · intro i j
    exact appendAdj_zero_twice_eq_extendAdjNat B q i.val j.val
  · intro v hv
    exact phase_zero_twice_eq_extendEdge B q v hv

/-! ## Two circuit pairs -/

/-- Two Hadamards on wire `q`. -/
def hh (q : Fin n) : Circuit n := Circuit.ofList [Gate.H q, Gate.H q]

/-- Four Hadamards on wire `q`. -/
def hhhh (q : Fin n) : Circuit n :=
  Circuit.ofList [Gate.H q, Gate.H q, Gate.H q, Gate.H q]

@[simp] lemma gateCount_hh (q : Fin n) : (hh q).gateCount = 2 := rfl

@[simp] lemma gateCount_hhhh (q : Fin n) : (hhhh q).gateCount = 4 := rfl

@[simp] lemma circuitCost_hh (q : Fin n) : circuitCost (hh q) = 2 := rfl

@[simp] lemma circuitCost_hhhh (q : Fin n) : circuitCost (hhhh q) = 4 := rfl

/-- The graph of `hh q` is the graph of the empty circuit with the output edge
    of wire `q` extended. -/
theorem graphDenote_circuitToGraph_hh (q : Fin n) :
    graphDenote (circuitToGraph (hh q)) =
      graphDenote (circuitToGraph (Circuit.empty : Circuit n)) :=
  graphDenote_append_zero_twice (seed n) q

/-- The graph of `hhhh q` is the graph of `hh q` with the output edge of wire
    `q` extended. -/
theorem graphDenote_circuitToGraph_hhhh (q : Fin n) :
    graphDenote (circuitToGraph (hhhh q)) = graphDenote (circuitToGraph (hh q)) :=
  graphDenote_append_zero_twice ((seed n).append q 0 |>.append q 0) q

/-- **Two Hadamards on a wire have the unitary channel of the empty circuit.**
    The graphs are identified by the edge extension, and
    `unitaryDenote_eq_of_graphEquiv` carries that to the channel semantics. -/
theorem unitaryDenote_hh_eq_empty (q : Fin n) :
    unitaryDenote (hh q) = unitaryDenote (Circuit.empty : Circuit n) :=
  unitaryDenote_eq_of_graphEquiv _ _ 1
    ((graphDenote_circuitToGraph_hh q).trans (one_smul _ _).symm)

/-- **Four Hadamards on a wire have the unitary channel of two.** -/
theorem unitaryDenote_hhhh_eq_hh (q : Fin n) :
    unitaryDenote (hhhh q) = unitaryDenote (hh q) :=
  unitaryDenote_eq_of_graphEquiv _ _ 1
    ((graphDenote_circuitToGraph_hhhh q).trans (one_smul _ _).symm)

end CatCrypt.Quantum.ZXGraph.Builder

end
