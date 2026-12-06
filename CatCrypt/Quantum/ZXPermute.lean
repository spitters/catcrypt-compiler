/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXIsolated

/-!
# Relabelling the interior

A graph's denotation does not depend on how its interior vertices are numbered.
The assignment sum reindexes along the permutation, the boundary pinning does not
see it, and the vertex and edge products are permuted in place.

This is what a comparison of two reduced graphs needs. The rewrites number their
output by the order they fired in, so two graphs that agree as diagrams still
disagree index by index, and no amount of further reduction fixes that.

## Main definitions

* `liftPerm` — a permutation of the interior, as one of every vertex.
* `permuteInterior` — the relabelled graph.

The edge product is the delicate part. `edgeFactor` orients each pair by index so
that an edge is counted once, and a permutation can reverse which endpoint is
smaller; the bijection therefore sorts, and `hadamardMatrix_symm` is what makes
the reversal immaterial.

## Main results

* `graphDenote_permuteInterior` — relabelling the interior preserves the
  denotation exactly, and `graphEquiv_permuteInterior` in the scalar form.
* `prod_edgePairs_permuteInterior` — the edge product is invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-- The vertex set, split into boundary and interior. -/
def vertexSplit (g : ZXGraph m n) : Fin (m + n) ⊕ Fin g.numInterior ≃ Fin g.totalVertices :=
  finSumFinEquiv

@[simp] lemma vertexSplit_inl_val (g : ZXGraph m n) (i : Fin (m + n)) :
    (vertexSplit g (Sum.inl i)).val = i.val := rfl

@[simp] lemma vertexSplit_inr_val (g : ZXGraph m n) (k : Fin g.numInterior) :
    (vertexSplit g (Sum.inr k)).val = m + n + k.val := rfl

/-- A permutation of the interior, as a permutation of every vertex fixing the
    boundary. -/
def liftPerm (g : ZXGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    Equiv.Perm (Fin g.totalVertices) :=
  (vertexSplit g).permCongr (Equiv.sumCongr (Equiv.refl (Fin (m + n))) σ)

/-- The relabelled graph: the same diagram with its interior renumbered. -/
def permuteInterior (g : ZXGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i => g.phase (σ i)
  adj := fun i j => g.adj (liftPerm g σ i) (liftPerm g σ j)
  adj_symm := fun i j => g.adj_symm _ _
  adj_irrefl := fun i => g.adj_irrefl _

-- `permuteInterior` keeps `numInterior`; unfolding it when implicit arguments
-- are checked lets `Fin g.totalVertices` and
-- `Fin (permuteInterior g σ).totalVertices` be identified.
attribute [local implicit_reducible] permuteInterior

@[simp] lemma permuteInterior_numInterior (g : ZXGraph m n)
    (σ : Equiv.Perm (Fin g.numInterior)) :
    (permuteInterior g σ).numInterior = g.numInterior := rfl

@[simp] lemma permuteInterior_totalVertices (g : ZXGraph m n)
    (σ : Equiv.Perm (Fin g.numInterior)) :
    (permuteInterior g σ).totalVertices = g.totalVertices := rfl

section

variable (g : ZXGraph m n) (σ : Equiv.Perm (Fin g.numInterior))

/-- The lift fixes the boundary. -/
lemma liftPerm_boundary (v : Fin g.totalVertices) (hv : v.val < m + n) :
    (liftPerm g σ v).val = v.val := by
  have hsplit : (vertexSplit g).symm v = Sum.inl ⟨v.val, hv⟩ := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  show (vertexSplit g (Equiv.sumCongr (Equiv.refl _) σ ((vertexSplit g).symm v))).val = v.val
  rw [hsplit]
  simp

/-- On the interior the lift is `σ`, shifted by the boundary width. -/
lemma liftPerm_interior (k : Fin g.numInterior) :
    (liftPerm g σ ⟨m + n + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩).val
      = m + n + (σ k).val := by
  have hsplit : (vertexSplit g).symm
      ⟨m + n + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
      = Sum.inr k := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  show (vertexSplit g (Equiv.sumCongr (Equiv.refl _) σ ((vertexSplit g).symm _))).val = _
  rw [hsplit]
  simp

/-- The lift preserves being on the boundary. -/
lemma liftPerm_lt_iff (v : Fin g.totalVertices) :
    (liftPerm g σ v).val < m + n ↔ v.val < m + n := by
  constructor
  · intro h
    by_contra hv
    push Not at hv
    have hk : v.val - (m + n) < g.numInterior := by
      have := v.isLt; simp only [ZXGraph.totalVertices] at this; omega
    have hv' : v = ⟨m + n + (⟨v.val - (m + n), hk⟩ : Fin g.numInterior).val, by
        simp only [ZXGraph.totalVertices]; omega⟩ := Fin.ext (by simp; omega)
    rw [hv', liftPerm_interior] at h
    omega
  · intro h
    rw [liftPerm_boundary g σ v h]
    exact h

end

section Transfer

variable (g : ZXGraph m n) (σ : Equiv.Perm (Fin g.numInterior))
  (b : Fin g.totalVertices → Fin 2)

/-- Boundary pinning does not see the relabelling. -/
lemma compatible_permuteInterior (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    compatible (permuteInterior g σ) i j (fun v => b (liftPerm g σ v)) ↔ compatible g i j b := by
  have hin : ∀ k : Fin m,
      b (liftPerm g σ ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩)
        = b ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ := by
    intro k
    congr 1
    exact Fin.ext (liftPerm_boundary g σ _ (by have := k.isLt; simp only [Fin.val_mk]; omega))
  have hout : ∀ k : Fin n,
      b (liftPerm g σ ⟨m + k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩)
        = b ⟨m + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ := by
    intro k
    congr 1
    exact Fin.ext (liftPerm_boundary g σ _ (by have := k.isLt; simp only [Fin.val_mk]; omega))
  unfold compatible
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).symm.trans (h1 k), fun k => (hout k).symm.trans (h2 k)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).trans (h1 k), fun k => (hout k).trans (h2 k)⟩

/-- Each vertex keeps its weight under the relabelling. -/
lemma vertexWeight_permuteInterior (v : Fin g.totalVertices) :
    vertexWeight (permuteInterior g σ) (fun w => b (liftPerm g σ w)) v
      = vertexWeight g b (liftPerm g σ v) := by
  rw [vertexWeight, vertexWeight]
  by_cases h : v.val ≥ m + n
  · have h' : (liftPerm g σ v).val ≥ m + n := by
      by_contra hc
      push Not at hc
      exact absurd ((liftPerm_lt_iff g σ v).1 hc) (by omega)
    rw [dite_eq_left (show v.val ≥ m + n from h), dite_eq_left h']
    have hk : v.val - (m + n) < g.numInterior := by
      have := v.isLt; simp only [ZXGraph.totalVertices] at this; omega
    have hv' : v = ⟨m + n + (⟨v.val - (m + n), hk⟩ : Fin g.numInterior).val, by
        simp only [ZXGraph.totalVertices]; omega⟩ := Fin.ext (by simp; omega)
    have hk' : (liftPerm g σ v).val - (m + n) < g.numInterior := by
      have := (liftPerm g σ v).isLt; simp only [ZXGraph.totalVertices] at this; omega
    have hidx : (permuteInterior g σ).phase ⟨v.val - (m + n), hk⟩
        = g.phase ⟨(liftPerm g σ v).val - (m + n), hk'⟩ := by
      show g.phase (σ ⟨v.val - (m + n), hk⟩) = _
      congr 1
      refine Fin.ext ?_
      conv_lhs => rw [show (σ ⟨v.val - (m + n), hk⟩ : Fin g.numInterior).val
        = (liftPerm g σ ⟨m + n + (⟨v.val - (m + n), hk⟩ : Fin g.numInterior).val, by
            simp only [ZXGraph.totalVertices]; omega⟩).val - (m + n) from by
          rw [liftPerm_interior]; omega]
      congr 2
      exact congrArg (liftPerm g σ) hv'.symm
    exact congrArg
      (fun x : ℝ => if b (liftPerm g σ v) = 1 then Complex.exp (Complex.I * (x : ℂ)) else 1) hidx
  · have h' : ¬ ((liftPerm g σ v).val ≥ m + n) := by
      push Not at h ⊢
      exact (liftPerm_lt_iff g σ v).2 h
    rw [dite_eq_right h, dite_eq_right h']

/-- The ordered pair of two distinct vertices, smaller index first. -/
def sortPair (p : Fin g.totalVertices × Fin g.totalVertices) :
    Fin g.totalVertices × Fin g.totalVertices :=
  if p.1.val < p.2.val then p else (p.2, p.1)

/-- The pairs an edge product actually ranges over. -/
def edgePairs (h : ZXGraph m n) : Finset (Fin h.totalVertices × Fin h.totalVertices) :=
  Finset.univ.filter (fun p => p.1.val < p.2.val ∧ h.adj p.1 p.2 = true)

lemma prod_edgeFactor_eq (h : ZXGraph m n) (b' : Fin h.totalVertices → Fin 2) :
    (∏ p : Fin h.totalVertices × Fin h.totalVertices, edgeFactor h b' p)
      = ∏ p ∈ edgePairs h, hadamardMatrix (b' p.1) (b' p.2) := by
  rw [edgePairs, Finset.prod_filter]
  exact Finset.prod_congr rfl fun p _ => rfl

lemma mem_edgePairs (h : ZXGraph m n) (p : Fin h.totalVertices × Fin h.totalVertices) :
    p ∈ edgePairs h ↔ p.1.val < p.2.val ∧ h.adj p.1 p.2 = true := by
  rw [edgePairs, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

lemma sortPair_of_lt {p : Fin g.totalVertices × Fin g.totalVertices}
    (h : p.1.val < p.2.val) : sortPair g p = p := ite_eq_left h

lemma sortPair_of_ge {p : Fin g.totalVertices × Fin g.totalVertices}
    (h : ¬ p.1.val < p.2.val) : sortPair g p = (p.2, p.1) := ite_eq_right h

/-- Distinct endpoints, since no vertex is adjacent to itself. -/
lemma ne_of_adj {h : ZXGraph m n} {u v : Fin h.totalVertices} (hadj : h.adj u v = true) :
    u.val ≠ v.val := by
  rintro hc
  rw [show u = v from Fin.ext hc, h.adj_irrefl] at hadj
  exact Bool.false_ne_true hadj

/-- **The edge product is invariant under relabelling.** The permutation is a
    bijection on edges; it can reverse which endpoint has the smaller index, and
    `hadamardMatrix_symm` is what makes that immaterial. -/
lemma prod_edgePairs_permuteInterior :
    (∏ p ∈ edgePairs (permuteInterior g σ),
        hadamardMatrix (b (liftPerm g σ p.1)) (b (liftPerm g σ p.2)))
      = ∏ q ∈ edgePairs g, hadamardMatrix (b q.1) (b q.2) := by
  classical
  refine Finset.prod_nbij' (i := fun p => sortPair g (liftPerm g σ p.1, liftPerm g σ p.2))
    (j := fun q => sortPair g ((liftPerm g σ).symm q.1, (liftPerm g σ).symm q.2))
    ?hi ?hj ?left ?right ?val
  case hi =>
    intro p hp
    have hadj : g.adj (liftPerm g σ p.1) (liftPerm g σ p.2) = true :=
      ((mem_edgePairs _ p).1 hp).2
    have hne := ne_of_adj hadj
    by_cases hlt : (liftPerm g σ p.1).val < (liftPerm g σ p.2).val
    · rw [sortPair_of_lt g hlt, mem_edgePairs]
      exact ⟨hlt, hadj⟩
    · rw [sortPair_of_ge g hlt, mem_edgePairs]
      exact ⟨show (liftPerm g σ p.2).val < (liftPerm g σ p.1).val from by omega,
        by rw [g.adj_symm]; exact hadj⟩
  case hj =>
    intro q hq
    have hadj : g.adj q.1 q.2 = true := ((mem_edgePairs _ q).1 hq).2
    have hadj' : (permuteInterior g σ).adj ((liftPerm g σ).symm q.1) ((liftPerm g σ).symm q.2)
        = true := by
      show g.adj (liftPerm g σ ((liftPerm g σ).symm q.1))
        (liftPerm g σ ((liftPerm g σ).symm q.2)) = true
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hadj
    have hne := ne_of_adj hadj'
    by_cases hlt : ((liftPerm g σ).symm q.1).val < ((liftPerm g σ).symm q.2).val
    · rw [sortPair_of_lt g hlt, mem_edgePairs]
      exact ⟨hlt, hadj'⟩
    · rw [sortPair_of_ge g hlt, mem_edgePairs]
      exact ⟨show ((liftPerm g σ).symm q.2).val < ((liftPerm g σ).symm q.1).val from by omega,
        by rw [(permuteInterior g σ).adj_symm]; exact hadj'⟩
  case left =>
    intro p hp
    have hp1 : p.1.val < p.2.val := ((mem_edgePairs _ p).1 hp).1
    by_cases hlt : (liftPerm g σ p.1).val < (liftPerm g σ p.2).val
    · rw [show sortPair g (liftPerm g σ p.1, liftPerm g σ p.2)
          = (liftPerm g σ p.1, liftPerm g σ p.2) from sortPair_of_lt g hlt]
      show sortPair g ((liftPerm g σ).symm (liftPerm g σ p.1),
        (liftPerm g σ).symm (liftPerm g σ p.2)) = p
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        show sortPair g (p.1, p.2) = (p.1, p.2) from sortPair_of_lt g hp1]
    · rw [show sortPair g (liftPerm g σ p.1, liftPerm g σ p.2)
          = (liftPerm g σ p.2, liftPerm g σ p.1) from sortPair_of_ge g hlt]
      show sortPair g ((liftPerm g σ).symm (liftPerm g σ p.2),
        (liftPerm g σ).symm (liftPerm g σ p.1)) = p
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        show sortPair g (p.2, p.1) = (p.1, p.2) from
          sortPair_of_ge g (show ¬ p.2.val < p.1.val from by omega)]
  case right =>
    intro q hq
    have hq1 : q.1.val < q.2.val := ((mem_edgePairs _ q).1 hq).1
    by_cases hlt : ((liftPerm g σ).symm q.1).val < ((liftPerm g σ).symm q.2).val
    · rw [show sortPair g ((liftPerm g σ).symm q.1, (liftPerm g σ).symm q.2)
          = ((liftPerm g σ).symm q.1, (liftPerm g σ).symm q.2) from sortPair_of_lt g hlt]
      show sortPair g (liftPerm g σ ((liftPerm g σ).symm q.1),
        liftPerm g σ ((liftPerm g σ).symm q.2)) = q
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        show sortPair g (q.1, q.2) = (q.1, q.2) from sortPair_of_lt g hq1]
    · rw [show sortPair g ((liftPerm g σ).symm q.1, (liftPerm g σ).symm q.2)
          = ((liftPerm g σ).symm q.2, (liftPerm g σ).symm q.1) from sortPair_of_ge g hlt]
      show sortPair g (liftPerm g σ ((liftPerm g σ).symm q.2),
        liftPerm g σ ((liftPerm g σ).symm q.1)) = q
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        show sortPair g (q.2, q.1) = (q.1, q.2) from
          sortPair_of_ge g (show ¬ q.2.val < q.1.val from by omega)]
  case val =>
    intro p _
    by_cases hlt : (liftPerm g σ p.1).val < (liftPerm g σ p.2).val
    · rw [sortPair_of_lt g hlt]
    · rw [sortPair_of_ge g hlt]
      exact hadamardMatrix_symm _ _


/-- The weight of a relabelled assignment is the old weight. -/
lemma assignWeight_permuteInterior :
    assignWeight (permuteInterior g σ) (fun w => b (liftPerm g σ w)) = assignWeight g b := by
  rw [assignWeight, assignWeight]
  congr 1
  · exact Eq.trans (Finset.prod_congr rfl fun v _ => vertexWeight_permuteInterior g σ b v)
      (Equiv.prod_comp (liftPerm g σ) (fun w => vertexWeight g b w))
  · rw [prod_edgeFactor_eq, prod_edgeFactor_eq]
    exact prod_edgePairs_permuteInterior g σ b

end Transfer

/-- **Relabelling the interior preserves the denotation exactly.** -/
theorem graphDenote_permuteInterior (g : ZXGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    graphDenote (permuteInterior g σ) = graphDenote g := by
  ext i j
  show (∑ b' : Fin (permuteInterior g σ).totalVertices → Fin 2,
      (if compatible (permuteInterior g σ) i j b' then (1 : ℂ) else 0) *
        assignWeight (permuteInterior g σ) b')
    = ∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b
  refine Eq.trans (Equiv.sum_comp (Equiv.arrowCongr (liftPerm g σ).symm (Equiv.refl (Fin 2)))
    (fun b' : Fin (permuteInterior g σ).totalVertices → Fin 2 =>
      (if compatible (permuteInterior g σ) i j b' then (1 : ℂ) else 0) *
        assignWeight (permuteInterior g σ) b')).symm ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (Equiv.arrowCongr (liftPerm g σ).symm (Equiv.refl (Fin 2))) b
      = fun w => b (liftPerm g σ w) := by
    funext w
    show (Equiv.refl (Fin 2)) (b ((liftPerm g σ).symm.symm w)) = b (liftPerm g σ w)
    rw [Equiv.symm_symm]
    rfl
  rw [hb]
  congr 1
  · exact if_congr (compatible_permuteInterior g σ b i j) rfl rfl
  · exact assignWeight_permuteInterior g σ b

/-- **Relabelling costs no scalar.** -/
theorem graphEquiv_permuteInterior (g : ZXGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    GraphEquiv (graphDenote (permuteInterior g σ)) (graphDenote g) :=
  ⟨1, one_ne_zero, by rw [graphDenote_permuteInterior, one_smul]⟩

end CatCrypt.Quantum.ZXGraph
