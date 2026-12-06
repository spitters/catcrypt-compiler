/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXPermute
public import CatCrypt.Quantum.ZXPivotResidue

/-!
# Padding and relabelling on residues

`ResGraph.beq` compares the vertex count and then the adjacency and residues
index by index. The rewrites isolate the vertex they act on rather than deleting
it, and they number their output by the order they fired in, so two circuits that
reduce to the same diagram still fail that comparison on both counts.

`sAddIsolated` and `sPermute` are the two moves that close the gap, on the
residue representation, and each denotes what its `ZXGraph` counterpart denotes:
padding costs a factor of two per vertex and relabelling costs nothing, both of
which `GraphEquiv` absorbs.

## Main definitions

* `sAddIsolated`, `sPad` — append isolated residue-`0` vertices.
* `sPermute` — relabel the interior.

## Main results

* `graphEquiv_sPad`, `graphEquiv_sPermute` — each preserves the denotation up to
  a nonzero scalar.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-! ## Padding -/

/-- Append an interior vertex of residue `0` with no edges. -/
def sAddIsolated (g : ResGraph m n) : ResGraph m n where
  numInterior := g.numInterior + 1
  phase := fun i => if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0
  adj := fun i j => sAdjNat g i.val j.val
  adj_symm := fun i j => g.toZXGraph.adjNat_symm i.val j.val
  adj_irrefl := fun i => g.toZXGraph.adjNat_irrefl i.val

@[simp] lemma sAddIsolated_numInterior (g : ResGraph m n) :
    (sAddIsolated g).numInterior = g.numInterior + 1 := rfl

/-- **The residue padding is the rule's padding.** The fresh vertex carries
    residue `0`, which denotes phase `0`, so the graphs are equal outright. -/
theorem toZXGraph_sAddIsolated (g : ResGraph m n) :
    (sAddIsolated g).toZXGraph = addIsolated g.toZXGraph := by
  show (⟨g.numInterior + 1,
      fun i => phaseOfResidue (if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0),
      _, _, _⟩ : ZXGraph m n)
    = ⟨g.numInterior + 1,
      fun i => if h : i.val < g.numInterior then g.toZXGraph.phase ⟨i.val, h⟩ else 0, _, _, _⟩
  congr 1
  funext i
  split_ifs with h
  · rfl
  · rfl

/-- Append `k` isolated residue-`0` vertices. -/
def sPad (g : ResGraph m n) : ℕ → ResGraph m n
  | 0 => g
  | k + 1 => sAddIsolated (sPad g k)

@[simp] lemma sPad_numInterior (g : ResGraph m n) (k : ℕ) :
    (sPad g k).numInterior = g.numInterior + k := by
  induction k with
  | zero => rfl
  | succ k ih => show (sPad g k).numInterior + 1 = _; rw [ih]; omega

/-- **Padding preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_sPad (g : ResGraph m n) (k : ℕ) :
    ZXGraph.GraphEquiv (graphDenote (sPad g k).toZXGraph) (graphDenote g.toZXGraph) := by
  induction k with
  | zero => exact ZXGraph.GraphEquiv.refl _
  | succ k ih =>
    refine ZXGraph.GraphEquiv.trans ?_ ih
    show ZXGraph.GraphEquiv (graphDenote (sAddIsolated (sPad g k)).toZXGraph) _
    rw [toZXGraph_sAddIsolated]
    exact graphEquiv_addIsolated _

/-! ## Relabelling -/

/-- The lift of an interior map to every vertex, computed on the residue graph's
    own indices. `liftPerm` reads a `ZXGraph`, whose phases are reals, so it
    cannot be evaluated; this can, and it takes a plain function so that a search
    can run before anything has been shown to be a permutation. -/
def sLiftFn (g : ResGraph m n) (f : Fin g.numInterior → Fin g.numInterior)
    (v : Fin (m + n + g.numInterior)) : Fin (m + n + g.numInterior) :=
  if h : v.val < m + n then v
  else
    have hk : v.val - (m + n) < g.numInterior := by have := v.isLt; omega
    ⟨m + n + (f ⟨v.val - (m + n), hk⟩).val, by
      have := (f ⟨v.val - (m + n), hk⟩).isLt; omega⟩

/-- Relabel the interior along a plain function. -/
def sPermuteFn (g : ResGraph m n) (f : Fin g.numInterior → Fin g.numInterior) :
    ResGraph m n where
  numInterior := g.numInterior
  phase := fun i => g.phase (f i)
  adj := fun i j => g.adj (sLiftFn g f i) (sLiftFn g f j)
  adj_symm := fun i j => g.adj_symm _ _
  adj_irrefl := fun i => g.adj_irrefl _

/-- The lift of a permutation. -/
def sLift (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    Fin (m + n + g.numInterior) → Fin (m + n + g.numInterior) :=
  sLiftFn g σ

/-- The computed lift is the one the denotation lemma is stated for. -/
lemma sLift_eq (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior))
    (v : Fin (m + n + g.numInterior)) :
    (sLift g σ v).val = (liftPerm g.toZXGraph σ v).val := by
  rw [sLift, sLiftFn]
  split_ifs with h
  · exact (liftPerm_boundary g.toZXGraph σ v h).symm
  · have hk : v.val - (m + n) < g.numInterior := by have := v.isLt; omega
    have hv : v = ⟨m + n + (⟨v.val - (m + n), hk⟩ : Fin g.numInterior).val, by
        simp only [ZXGraph.totalVertices]; omega⟩ := Fin.ext (by simp; omega)
    conv_rhs => rw [hv]
    exact (liftPerm_interior g.toZXGraph σ ⟨v.val - (m + n), hk⟩).symm

/-- Relabel the interior of a residue graph. -/
def sPermute (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) : ResGraph m n :=
  sPermuteFn g σ

@[simp] lemma sPermute_numInterior (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    (sPermute g σ).numInterior = g.numInterior := rfl

/-- **The residue relabelling is the rule's relabelling.** -/
theorem toZXGraph_sPermute (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    (sPermute g σ).toZXGraph = permuteInterior g.toZXGraph σ := by
  show (⟨g.numInterior, fun i => phaseOfResidue (g.phase (σ i)),
      fun i j => g.adj (sLift g σ i) (sLift g σ j), _, _⟩ : ZXGraph m n)
    = ⟨g.numInterior, fun i => g.toZXGraph.phase (σ i),
      fun i j => g.adj (liftPerm g.toZXGraph σ i) (liftPerm g.toZXGraph σ j), _, _⟩
  congr 1
  funext i j
  rw [show sLift g σ i = liftPerm g.toZXGraph σ i from Fin.ext (sLift_eq g σ i),
    show sLift g σ j = liftPerm g.toZXGraph σ j from Fin.ext (sLift_eq g σ j)]

/-- **Relabelling preserves the denotation exactly.** -/
theorem graphDenote_sPermute (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    graphDenote (sPermute g σ).toZXGraph = graphDenote g.toZXGraph := by
  rw [toZXGraph_sPermute]
  exact graphDenote_permuteInterior g.toZXGraph σ

theorem graphEquiv_sPermute (g : ResGraph m n) (σ : Equiv.Perm (Fin g.numInterior)) :
    ZXGraph.GraphEquiv (graphDenote (sPermute g σ).toZXGraph) (graphDenote g.toZXGraph) :=
  ⟨1, one_ne_zero, by rw [graphDenote_sPermute, one_smul]⟩

end CatCrypt.Quantum.ZXGraph
