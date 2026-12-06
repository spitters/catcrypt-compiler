/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphBoundary

/-!
# An isolated vertex is a scalar

Local complementation and pivoting both *isolate* the vertex they act on rather
than deleting it, so the vertex count never falls and two graphs of different
size never compare equal however far they are reduced. Reading an isolated
phase-`0` vertex off as a scalar is what lets a comparison see past that.

The assignment sum splits on the isolated vertex's bit. Nothing else reads that
bit — the vertex has no edges, its own weight is `1` at phase `0`, and it is not
on the boundary — so both summands are the denotation without it.

## Main definitions

* `addIsolated` — append an isolated interior vertex of phase `0`.

## Main results

* `graphDenote_addIsolated` — appending one doubles the denotation.
* `graphEquiv_addIsolated` — so the two are equivalent up to a nonzero scalar.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-! ## Splitting one fresh bit off an assignment -/

section Snoc

variable {T : ℕ} (b : Fin T → Fin 2) (c : Fin 2)

/-- Below the fresh index, a one-step `snoc` reads the old assignment. -/
lemma snocOne_of_lt (w : Fin (T + 1)) (i : Fin T) (h : w.val = i.val) :
    (Fin.snoc b c : Fin (T + 1) → Fin 2) w = b i := by
  rw [show w = i.castSucc from Fin.ext h, Fin.snoc_castSucc]

/-- At the fresh index it reads the fresh bit. -/
lemma snocOne_last (w : Fin (T + 1)) (h : w.val = T) :
    (Fin.snoc b c : Fin (T + 1) → Fin 2) w = c := by
  rw [show w = Fin.last T from Fin.ext h, Fin.snoc_last]

end Snoc

/-! ## The extension by an isolated vertex -/

/-- Append an interior vertex of phase `0` with no edges. `adjNat` is `false`
    outside the old vertex range, so the new vertex is isolated by
    construction. -/
def addIsolated (g : ZXGraph m n) : ZXGraph m n where
  numInterior := g.numInterior + 1
  phase := fun i => if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0
  adj := fun i j => g.adjNat i.val j.val
  adj_symm := fun i j => g.adjNat_symm i.val j.val
  adj_irrefl := fun i => g.adjNat_irrefl i.val

@[simp] lemma addIsolated_numInterior (g : ZXGraph m n) :
    (addIsolated g).numInterior = g.numInterior + 1 := rfl

@[simp] lemma addIsolated_totalVertices (g : ZXGraph m n) :
    (addIsolated g).totalVertices = g.totalVertices + 1 := rfl

@[simp] lemma addIsolated_phase (g : ZXGraph m n) (i : Fin (addIsolated g).numInterior) :
    (addIsolated g).phase i = if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0 :=
  rfl

@[simp] lemma addIsolated_adj (g : ZXGraph m n)
    (i j : Fin (addIsolated g).totalVertices) :
    (addIsolated g).adj i j = g.adjNat i.val j.val := rfl

section Transfer

variable (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2) (c : Fin 2)

/-- An old vertex, at the extended index type. -/
def isoCast (v : Fin g.totalVertices) : Fin (addIsolated g).totalVertices :=
  ⟨v.val, by have := v.isLt; simp only [addIsolated_totalVertices]; omega⟩

@[simp] lemma isoCast_val (v : Fin g.totalVertices) : (isoCast g v).val = v.val := rfl

/-- The fresh vertex. -/
def isoLast : Fin (addIsolated g).totalVertices :=
  ⟨g.totalVertices, by simp⟩

@[simp] lemma isoLast_val : (isoLast g).val = g.totalVertices := rfl

/-- The extended assignment. -/
def isoAssign : Fin (addIsolated g).totalVertices → Fin 2 := Fin.snoc b c

@[simp] lemma isoAssign_cast (v : Fin g.totalVertices) :
    isoAssign g b c (isoCast g v) = b v := snocOne_of_lt b c _ _ rfl

@[simp] lemma isoAssign_last : isoAssign g b c (isoLast g) = c :=
  snocOne_last b c _ rfl

/-- Summation over the extended assignments splits off the fresh bit. -/
lemma sum_isoAssign (Φ : (Fin (addIsolated g).totalVertices → Fin 2) → ℂ) :
    (∑ b' : Fin (addIsolated g).totalVertices → Fin 2, Φ b') =
      ∑ c : Fin 2, ∑ b : Fin g.totalVertices → Fin 2, Φ (isoAssign g b c) :=
  sum_snoc_last (T := g.totalVertices) Φ

/-- A product over the extended vertex set splits off the fresh vertex. -/
lemma prod_isoVertices {M : Type*} [CommMonoid M]
    (f : Fin (addIsolated g).totalVertices → M) :
    (∏ v, f v) = (∏ v : Fin g.totalVertices, f (isoCast g v)) * f (isoLast g) :=
  Fin.prod_univ_castSucc (n := g.totalVertices) f

/-- Boundary pinning is unaffected: the pinned vertices keep their indices. -/
lemma compatible_addIsolated (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    compatible (addIsolated g) i j (isoAssign g b c) ↔ compatible g i j b := by
  have hin : ∀ k : Fin m,
      isoAssign g b c ⟨k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
        = b ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :=
    fun _ => snocOne_of_lt b c _ _ rfl
  have hout : ∀ k : Fin n,
      isoAssign g b c ⟨m + k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
        = b ⟨m + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :=
    fun _ => snocOne_of_lt b c _ _ rfl
  unfold compatible
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).symm.trans (h1 k), fun k => (hout k).symm.trans (h2 k)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).trans (h1 k), fun k => (hout k).trans (h2 k)⟩

/-- The old vertices keep their weights. -/
lemma vertexWeight_addIsolated_cast (v : Fin g.totalVertices) :
    vertexWeight (addIsolated g) (isoAssign g b c) (isoCast g v) = vertexWeight g b v := by
  have hv : v.val < m + n + g.numInterior := v.isLt
  simp only [vertexWeight, isoCast_val, isoAssign_cast]
  by_cases h : v.val ≥ m + n
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [addIsolated_phase]
    rw [dite_eq_left (show v.val - (m + n) < g.numInterior by omega)]
  · rw [dite_eq_right h, dite_eq_right h]

/-- The fresh vertex carries phase `0`, hence weight `1`. -/
lemma vertexWeight_addIsolated_last :
    vertexWeight (addIsolated g) (isoAssign g b c) (isoLast g) = 1 := by
  unfold vertexWeight
  rw [dite_eq_left (show (isoLast g).val ≥ m + n by
    simp only [isoLast_val, ZXGraph.totalVertices]; omega)]
  simp only [addIsolated_phase]
  rw [dite_eq_right (by simp only [isoLast_val, ZXGraph.totalVertices]; omega)]
  split <;> simp

/-- Every pair touching the fresh vertex contributes `1`. -/
lemma edgeFactor_addIsolated_last_left (w : Fin (addIsolated g).totalVertices) :
    edgeFactor (addIsolated g) (isoAssign g b c) (isoLast g, w) = 1 := by
  refine edgeFactor_of_not_lt _ _ ?_
  have hw := w.isLt
  simp only [addIsolated_totalVertices] at hw
  show ¬ (g.totalVertices < w.val)
  omega

lemma edgeFactor_addIsolated_last_right (w : Fin (addIsolated g).totalVertices) :
    edgeFactor (addIsolated g) (isoAssign g b c) (w, isoLast g) = 1 := by
  show (if w.val < (isoLast g).val ∧ (addIsolated g).adj w (isoLast g) then _ else (1 : ℂ)) = 1
  refine ite_eq_right (fun hc => ?_)
  have h1 : (addIsolated g).adj w (isoLast g) = true := hc.2
  rw [addIsolated_adj, g.adjNat_symm, isoLast_val,
    g.adjNat_of_not_lt (lt_irrefl _)] at h1
  exact Bool.false_ne_true h1

/-- The old pairs keep their factors. -/
lemma edgeFactor_addIsolated_cast (p q : Fin g.totalVertices) :
    edgeFactor (addIsolated g) (isoAssign g b c) (isoCast g p, isoCast g q)
      = edgeFactor g b (p, q) := by
  simp only [edgeFactor, isoCast_val, isoAssign_cast, addIsolated_adj, g.adjNat_mk]

/-- The weight of an extended assignment is the old weight. -/
lemma assignWeight_addIsolated :
    assignWeight (addIsolated g) (isoAssign g b c) = assignWeight g b := by
  rw [assignWeight, assignWeight]
  congr 1
  · rw [prod_isoVertices, vertexWeight_addIsolated_last]
    simp only [mul_one]
    exact Finset.prod_congr rfl fun v _ => vertexWeight_addIsolated_cast g b c v
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type, prod_isoVertices,
      show (∏ q : Fin (addIsolated g).totalVertices,
          edgeFactor (addIsolated g) (isoAssign g b c) (isoLast g, q)) = 1 from
        Finset.prod_eq_one fun q _ => edgeFactor_addIsolated_last_left g b c q]
    simp only [mul_one]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [prod_isoVertices, edgeFactor_addIsolated_last_right g b c (isoCast g p)]
    simp only [mul_one]
    exact Finset.prod_congr rfl fun q _ => edgeFactor_addIsolated_cast g b c p q

end Transfer

/-- **Appending an isolated phase-`0` vertex doubles the denotation.** -/
theorem graphDenote_addIsolated (g : ZXGraph m n) :
    graphDenote (addIsolated g) = (2 : ℂ) • graphDenote g := by
  ext i j
  show (∑ b' : Fin (addIsolated g).totalVertices → Fin 2,
      (if compatible (addIsolated g) i j b' then (1 : ℂ) else 0) *
        assignWeight (addIsolated g) b') = _
  rw [sum_isoAssign]
  have key : ∀ (c : Fin 2) (b : Fin g.totalVertices → Fin 2),
      (if compatible (addIsolated g) i j (isoAssign g b c) then (1 : ℂ) else 0) *
        assignWeight (addIsolated g) (isoAssign g b c)
        = (if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b := by
    intro c b
    rw [assignWeight_addIsolated]
    congr 1
    by_cases hc : compatible g i j b
    · rw [ite_eq_left ((compatible_addIsolated g b c i j).2 hc), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc ((compatible_addIsolated g b c i j).1 h)), ite_eq_right hc]
  have hg : graphDenote g i j = ∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b := rfl
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => key c b,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hg,
    Matrix.smul_apply, smul_eq_mul]
  norm_num

/-- **An isolated phase-`0` vertex costs only a scalar.** -/
theorem graphEquiv_addIsolated (g : ZXGraph m n) :
    GraphEquiv (graphDenote (addIsolated g)) (graphDenote g) :=
  ⟨2, two_ne_zero, graphDenote_addIsolated g⟩

end CatCrypt.Quantum.ZXGraph
