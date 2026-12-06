/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphDenote

@[expose] public section

set_option autoImplicit false

/-!
# The denotation of graph-like diagrams against the tree denotation

`ZXGraphDenote.graphDenote` is the tensor-network denotation of a graph-like ZX graph; it depends
on every edge and phase (`ZXGraphDenote.graphDenote_not_vacuous`). `ZXDiagram.denote` of
`ZXCalculus.lean` is the denotation of tree-shaped diagrams, which carries the proved rewrite
rules (`spider_fusion`, `pi_copy`, `hadamardBox_denote_eq`, the Euler decomposition). This module
relates the two on the graphs that are trees: the edgeless graph and the graph with one interior
vertex and no boundary. A general graph has an arbitrary symmetric adjacency, and its
translation to a tree needs routing of edges through cups, caps and swaps; the tree-shaped
`ZXGraph.toZXDiagram` is faithful only for one interior vertex.

## Main results

* `graphDenote_emptyGraph` — the edgeless graph without interior vertices denotes the `1 × 1`
  identity, the denotation of `ZXDiagram.empty`;
* `graphDenote_ofZSpider_scalar` — the graph `ofZSpider 0 0 α` with one interior vertex and no
  boundary denotes `1 + e^{iα}`, the denotation of `zSpider 0 0 α`.
-/

open scoped Matrix ComplexOrder

noncomputable section

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.ZXGraph.ZXGraph

/-! ## The edgeless interior-free graph: bridge to `empty` -/

/-- `emptyGraph 0 0` has a single vertex slot of total dimension `2^0 = 1`,
    no interior vertices and no edges; its faithful denotation is the `1 × 1`
    identity, matching `(ZXDiagram.empty).denote`. -/
theorem graphDenote_emptyGraph :
    graphDenote (emptyGraph 0 0) = (ZXDiagram.empty : ZXDiagram 0 0).denote := by
  ext i j
  fin_cases i; fin_cases j
  simp only [graphDenote, Matrix.of_apply, compatible, IsEmpty.forall_iff, and_self,
    ite_true, one_mul, ZXDiagram.denote, Matrix.one_apply_eq]
  -- assignWeight over the empty graph: empty product of vertices and edges = 1.
  have hone : ∀ b : Fin (emptyGraph 0 0).totalVertices → Fin 2,
      assignWeight (emptyGraph 0 0) b = 1 := by
    intro b
    rw [assignWeight]
    have hv : (∏ v, vertexWeight (emptyGraph 0 0) b v) = 1 := by
      apply Finset.prod_eq_one; intro x _; exact x.elim0
    have he : (∏ p : (Fin (emptyGraph 0 0).totalVertices) ×
        (Fin (emptyGraph 0 0).totalVertices), edgeFactor (emptyGraph 0 0) b p) = 1 := by
      apply Finset.prod_eq_one; intro x _; exact x.1.elim0
    rw [hv, he, one_mul]
  simp only [hone]
  rw [Finset.sum_const, Finset.card_univ]
  simp [ZXGraph.totalVertices, emptyGraph]

/-! ## The single-interior-vertex boundary-free graph: bridge to a Z-spider -/

/-- `ofZSpider 0 0 α` has exactly one interior vertex (a Z-spider of phase `α`)
    and no boundary wires, hence no edges. Its faithful scalar denotation is
    `1 + e^{iα}`, which is exactly `(zSpider 0 0 α).denote`.

    This is the matrix equality `graphDenote g = (zSpider …).denote` that
    the stub `toZXDiagram` only *claims* for `numInterior = 1` — here verified
    against the faithful denotation, not the placeholder. -/
theorem graphDenote_ofZSpider_scalar (α : ℝ) :
    graphDenote (ofZSpider 0 0 α) = (ZXDiagram.zSpider 0 0 α : ZXDiagram 0 0).denote := by
  ext i j
  fin_cases i; fin_cases j
  -- LHS: sum over b : Fin 1 → Fin 2 of assignWeight; compatible is vacuously true.
  simp only [graphDenote, Matrix.of_apply, compatible, IsEmpty.forall_iff, and_self,
    ite_true, one_mul]
  -- The only edge predicate `adj` is false (no boundary to attach to), so
  -- assignWeight = vertexWeight of the single interior vertex.
  have hassign : ∀ b : Fin (ofZSpider 0 0 α).totalVertices → Fin 2,
      assignWeight (ofZSpider 0 0 α) b
        = (if b ⟨0, by simp [ZXGraph.totalVertices, ofZSpider]⟩ = 1
            then Complex.exp (Complex.I * ↑α) else 1) := by
    intro b
    rw [assignWeight]
    have htv : (ofZSpider 0 0 α).totalVertices = 1 := rfl
    have he : (∏ p : (Fin (ofZSpider 0 0 α).totalVertices) ×
        (Fin (ofZSpider 0 0 α).totalVertices), edgeFactor (ofZSpider 0 0 α) b p) = 1 := by
      apply Finset.prod_eq_one; intro x _; simp only [edgeFactor]; rw [ite_eq_right]
      intro hc; have h1 := x.1.isLt; have h2 := x.2.isLt; omega
    have hv : (∏ v, vertexWeight (ofZSpider 0 0 α) b v) =
        (if b ⟨0, by rw [htv]; omega⟩ = 1 then Complex.exp (Complex.I * ↑α) else 1) := by
      rw [Finset.prod_eq_single ⟨0, by rw [htv]; omega⟩]
      · simp only [vertexWeight]
        rw [dite_eq_left (by simp)]
        congr 1
      · intro v _ hv0; exact absurd (Fin.ext (by have := v.isLt; omega)) hv0
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hv, he, mul_one]
  simp only [hassign]
  haveI hu : Unique (Fin (ofZSpider 0 0 α).totalVertices) := inferInstanceAs (Unique (Fin 1))
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin (ofZSpider 0 0 α).totalVertices) (Fin 2)) _
      (fun a => if a = 1 then Complex.exp (Complex.I * ↑α) else 1)
      (fun b => by
        simp only [Equiv.funUnique_apply]
        have hd : b default = b ⟨0, by simp [ZXGraph.totalVertices, ofZSpider]⟩ :=
          congrArg b (Subsingleton.elim _ _)
        simp only [hd]),
    Fin.sum_univ_two]
  simp [denote, zSpiderMatrix, repeatedBasisKet]
