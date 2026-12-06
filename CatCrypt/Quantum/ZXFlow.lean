/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphCircuit

/-!
# Causal flow

Circuit extraction from an arbitrary graph-like diagram is open; under a flow
condition it is not. `CausalFlow` is the Danos–Kashefi condition: a successor for
every non-output, ordered so that a vertex precedes its successor and everything
else that successor touches.

The order is carried as a numbering rather than an abstract partial order. A
causal flow's order can always be linearised, and a numbering is what the
extraction procedure consumes.

The graphs a circuit translates to are not arbitrary. Their wires are paths, and
the `Builder` frontier is the successor, so a flow is available by construction —
`seedFlow` is that for the empty circuit.

## Main definitions

* `isOutputVertex` — the output boundary.
* `CausalFlow` — a successor with its numbering and the three conditions.

## Main results

* `seedFlow` — the seed graph carries a causal flow: each wire is the path from
  its input through its seed vertex to its output.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-- Whether a vertex index is on the output boundary. -/
def isOutputVertex (g : ZXGraph m n) (v : Fin g.totalVertices) : Prop :=
  m ≤ v.val ∧ v.val < m + n

instance (g : ZXGraph m n) (v : Fin g.totalVertices) : Decidable (isOutputVertex g v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A causal flow on a graph-like diagram: a successor for every non-output,
    numbered so that a vertex precedes its successor, and precedes everything
    else that successor is adjacent to. -/
structure CausalFlow (g : ZXGraph m n) where
  /-- The successor of each vertex; unconstrained on the outputs. -/
  succ : Fin g.totalVertices → Fin g.totalVertices
  /-- The order, as a numbering. -/
  ord : Fin g.totalVertices → ℕ
  /-- A non-output is adjacent to its successor. -/
  succ_adj : ∀ v, ¬ isOutputVertex g v → g.adj v (succ v) = true
  /-- A non-output precedes its successor. -/
  ord_lt_succ : ∀ v, ¬ isOutputVertex g v → ord v < ord (succ v)
  /-- A non-output precedes everything else its successor touches. -/
  ord_lt_of_adj_succ : ∀ v w, ¬ isOutputVertex g v → w ≠ v →
    g.adj (succ v) w = true → ord v < ord w

namespace Builder

open CatCrypt.Quantum.QCircuit

/-! ## The seed carries a flow -/

/-- The successor on the seed: an input's is its seed vertex, a seed vertex's is
    its output, and an output is left where it is. -/
def seedSucc (n : ℕ) (v : Fin (toGraph (seed n)).totalVertices) :
    Fin (toGraph (seed n)).totalVertices :=
  if h : v.val < n then
    ⟨2 * n + (n - 1 - v.val), by
      have := v.isLt
      simp only [toGraph_totalVertices, seed_numI] at this ⊢
      omega⟩
  else if h2 : 2 * n ≤ v.val then
    ⟨n + (n - 1 - (v.val - 2 * n)), by
      have := v.isLt
      simp only [toGraph_totalVertices, seed_numI] at this ⊢
      omega⟩
  else v

/-- The numbering on the seed: inputs, then seed vertices, then outputs. -/
def seedOrd (n : ℕ) (v : Fin (toGraph (seed n)).totalVertices) : ℕ :=
  if v.val < n then 0 else if 2 * n ≤ v.val then 1 else 2

/-- **The seed graph carries a causal flow.** Each wire is the path from its
    input through its seed vertex to its output, which is the successor. -/
noncomputable def seedFlow (n : ℕ) : CausalFlow (toGraph (seed n)) where
  succ := seedSucc n
  ord := seedOrd n
  succ_adj := by
    intro v hv
    have hlt := v.isLt
    simp only [toGraph_totalVertices, seed_numI] at hlt
    rw [isOutputVertex] at hv
    show seedAdj n v.val (seedSucc n v).val = true
    rw [seedAdj, decide_eq_true_eq]
    by_cases h : v.val < n
    · refine ⟨⟨n - 1 - v.val, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
      · show v.val = n - 1 - (n - 1 - v.val)
        omega
      · show (seedSucc n v).val = 2 * n + (n - 1 - v.val)
        rw [seedSucc, dite_eq_left h]
    · have h2 : 2 * n ≤ v.val := by omega
      refine ⟨⟨v.val - 2 * n, by omega⟩, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
      · show v.val = 2 * n + (v.val - 2 * n)
        omega
      · show (seedSucc n v).val = outVtx ⟨v.val - 2 * n, by omega⟩
        rw [seedSucc, dite_eq_right h, dite_eq_left h2]
        rfl
  ord_lt_succ := by
    intro v hv
    have hlt := v.isLt
    simp only [toGraph_totalVertices, seed_numI] at hlt
    rw [isOutputVertex] at hv
    rw [seedOrd, seedOrd]
    by_cases h : v.val < n
    · rw [ite_eq_left h, seedSucc, dite_eq_left h]
      show 0 < if 2 * n + (n - 1 - v.val) < n then 0 else if 2 * n ≤ 2 * n + _ then 1 else 2
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · have h2 : 2 * n ≤ v.val := by omega
      rw [ite_eq_right h, ite_eq_left h2, seedSucc, dite_eq_right h, dite_eq_left h2]
      show 1 < if n + (n - 1 - (v.val - 2 * n)) < n then 0
        else if 2 * n ≤ n + (n - 1 - (v.val - 2 * n)) then 1 else 2
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  ord_lt_of_adj_succ := by
    intro v w hv hwv hadj
    have hlt := v.isLt
    have hwlt := w.isLt
    simp only [toGraph_totalVertices, seed_numI] at hlt hwlt
    rw [isOutputVertex] at hv
    have hadj' : seedAdj n (seedSucc n v).val w.val = true := hadj
    rw [seedAdj, decide_eq_true_eq] at hadj'
    obtain ⟨q, hq⟩ := hadj'
    have hq1 := inVtx_lt q
    have hq2 := n_le_outVtx q
    have hq3 := outVtx_lt q
    have hq4 := q.isLt
    rw [seedOrd, seedOrd]
    by_cases h : v.val < n
    · rw [ite_eq_left h]
      have hs : (seedSucc n v).val = 2 * n + (n - 1 - v.val) := by
        rw [seedSucc, dite_eq_left h]
      rw [hs] at hq
      have hwne : w.val ≠ v.val := fun hc => hwv (Fin.ext hc)
      unfold inVtx outVtx at hq
      rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        first
          | omega
          | (rw [ite_eq_right (by omega)]; split_ifs <;> omega)
    · have h2 : 2 * n ≤ v.val := by omega
      rw [ite_eq_right h, ite_eq_left h2]
      have hs : (seedSucc n v).val = n + (n - 1 - (v.val - 2 * n)) := by
        rw [seedSucc, dite_eq_right h, dite_eq_left h2]
      rw [hs] at hq
      have hwne : w.val ≠ v.val := fun hc => hwv (Fin.ext hc)
      unfold inVtx outVtx at hq
      rcases hq with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega

end Builder

end CatCrypt.Quantum.ZXGraph
