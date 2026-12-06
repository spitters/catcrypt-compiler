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
# Input/output extension of a graph-like ZX graph

`ZXGraph.extendEdge g x y` replaces the edge `{x, y}` of `g` by the path
`x — w₁ — w₂ — y` through two fresh phase-`0` interior vertices. Applied to the
single edge joining a spider to a boundary vertex, it makes that spider satisfy
`allNeighboursInterior`, the domain condition of the local-complementation and
pivot soundness theorems in `ZXGraphDenote`.

Two vertices are inserted rather than one because every edge of a `ZXGraph` is a
Hadamard edge and `H * H * H = H`: the three Hadamard edges of the path
contribute exactly the Hadamard factor of the replaced edge once the two fresh
bits are summed out (`hadamard_cubed_sum`).

## Main definitions

* `ZXGraph.extendEdge` — the two-vertex edge subdivision.
* `ZXGraph.extendCast` — the inclusion of the old vertex indices, `Fin.castLE`
  along `ZXGraph.extendEdge_le`.
* `ZXGraph.extendFst`, `ZXGraph.extendSnd` — the two fresh interior vertices.
* `allNeighboursInterior_extendEdge` — a spider with a single boundary edge has
  all neighbours interior after that edge is extended.
* `hadamard_cubed_sum` — `∑ p, ∑ q, H a p * H p q * H q c = H a c`.
* `graphDenote_extendEdge` — the extension preserves `graphDenote` exactly.
* `localComplementLC_preserves_clifford_of_boundary` — local complementation at a
  Clifford spider with one boundary edge, sound up to the scalar of
  `localComplementLC_preserves_clifford`.

## References

* Duncan, Kissinger, Perdrix, van de Wetering — *Graph-theoretic Simplification
  of Quantum Circuits with the ZX-calculus*, Quantum 4, 279 (2020), §5,
  equation (8) and Corollary 5.5.
-/

open scoped Matrix ComplexOrder

noncomputable section

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

namespace ZXGraph

/-! ## Adjacency read through natural-number indices -/

/-- Adjacency of `g` at natural-number indices, `false` outside the vertex range.
    Index arithmetic on the extended graph is stated on `ℕ`, so the underlying
    adjacency is needed in that form. -/
def adjNat (g : ZXGraph m n) (a b : ℕ) : Bool :=
  if ha : a < g.totalVertices then
    if hb : b < g.totalVertices then g.adj ⟨a, ha⟩ ⟨b, hb⟩ else false
  else false

@[simp] lemma adjNat_mk (g : ZXGraph m n) (i j : Fin g.totalVertices) :
    g.adjNat i.val j.val = g.adj i j := by
  rw [adjNat, dite_eq_left i.isLt, dite_eq_left j.isLt, Fin.eta, Fin.eta]

lemma adjNat_symm (g : ZXGraph m n) (a b : ℕ) : g.adjNat a b = g.adjNat b a := by
  unfold adjNat
  by_cases ha : a < g.totalVertices
  · by_cases hb : b < g.totalVertices
    · rw [dite_eq_left ha, dite_eq_left hb, dite_eq_left hb, dite_eq_left ha, g.adj_symm]
    · rw [dite_eq_left ha, dite_eq_right hb, dite_eq_right hb]
  · by_cases hb : b < g.totalVertices
    · rw [dite_eq_right ha, dite_eq_left hb, dite_eq_right ha]
    · rw [dite_eq_right ha, dite_eq_right hb]

lemma adjNat_irrefl (g : ZXGraph m n) (a : ℕ) : g.adjNat a a = false := by
  unfold adjNat
  by_cases ha : a < g.totalVertices
  · rw [dite_eq_left ha, dite_eq_left ha, g.adj_irrefl]
  · rw [dite_eq_right ha]

lemma adjNat_of_not_lt (g : ZXGraph m n) {a b : ℕ} (h : ¬ a < g.totalVertices) :
    g.adjNat a b = false := by
  rw [adjNat, dite_eq_right h]

/-! ## The extended adjacency -/

/-- Adjacency of `extendEdge g x y` at natural-number indices: the three path
    edges `{x, w₁}`, `{w₁, w₂}`, `{w₂, y}` (indices `w₁ = g.totalVertices`,
    `w₂ = g.totalVertices + 1`), the old adjacency with `{x, y}` deleted, and
    nothing else. -/
def extendAdjNat (g : ZXGraph m n) (x y : Fin g.totalVertices) (a b : ℕ) : Bool :=
  if ((a = g.totalVertices ∧ b = g.totalVertices + 1) ∨ (a = g.totalVertices ∧ b = x.val)
        ∨ (a = g.totalVertices + 1 ∧ b = y.val)) ∨
      ((b = g.totalVertices ∧ a = g.totalVertices + 1) ∨ (b = g.totalVertices ∧ a = x.val)
        ∨ (b = g.totalVertices + 1 ∧ a = y.val)) then
    true
  else if (a = x.val ∧ b = y.val) ∨ (b = x.val ∧ a = y.val) then
    false
  else
    g.adjNat a b

lemma extendAdjNat_symm (g : ZXGraph m n) (x y : Fin g.totalVertices) (a b : ℕ) :
    extendAdjNat g x y a b = extendAdjNat g x y b a := by
  unfold extendAdjNat
  simp only [or_comm, and_comm]
  rw [g.adjNat_symm a b]

lemma extendAdjNat_irrefl (g : ZXGraph m n) (x y : Fin g.totalVertices) (a : ℕ) :
    extendAdjNat g x y a a = false := by
  have hx := x.isLt
  have hy := y.isLt
  rw [extendAdjNat, ite_eq_right (by omega)]
  split_ifs
  · rfl
  · exact g.adjNat_irrefl a

/-! ## The extension -/

/-- **Input/output extension of the edge `{x, y}`**: two fresh phase-`0` interior
    vertices `w₁` (index `g.totalVertices`) and `w₂` (index `g.totalVertices + 1`)
    replace the edge `{x, y}` by the path `x — w₁ — w₂ — y`. Every other edge and
    every old phase is unchanged, and the old vertex indices keep their values. -/
def extendEdge (g : ZXGraph m n) (x y : Fin g.totalVertices) : ZXGraph m n where
  numInterior := g.numInterior + 2
  phase := fun i => if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0
  adj := fun i j => extendAdjNat g x y i.val j.val
  adj_symm := fun i j => extendAdjNat_symm g x y i.val j.val
  adj_irrefl := fun i => extendAdjNat_irrefl g x y i.val

@[simp] lemma extendEdge_numInterior (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (g.extendEdge x y).numInterior = g.numInterior + 2 := rfl

@[simp] lemma extendEdge_totalVertices (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (g.extendEdge x y).totalVertices = g.totalVertices + 2 := rfl

/-- The old vertex range sits inside the extended one. -/
lemma extendEdge_le (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    g.totalVertices ≤ (g.extendEdge x y).totalVertices := by
  rw [extendEdge_totalVertices]; omega

/-- The inclusion of an old vertex index into the extended graph; it preserves
    the underlying natural number. -/
def extendCast (g : ZXGraph m n) (x y : Fin g.totalVertices) (w : Fin g.totalVertices) :
    Fin (g.extendEdge x y).totalVertices :=
  Fin.castLE (extendEdge_le g x y) w

@[simp] lemma extendCast_val (g : ZXGraph m n) (x y w : Fin g.totalVertices) :
    (extendCast g x y w).val = w.val := rfl

lemma extendCast_injective (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    Function.Injective (extendCast g x y) := by
  intro a c h
  have hval := congrArg Fin.val h
  exact Fin.ext hval

/-- The first fresh interior vertex, of index `g.totalVertices`. -/
def extendFst (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    Fin (g.extendEdge x y).totalVertices :=
  ⟨g.totalVertices, by rw [extendEdge_totalVertices]; omega⟩

/-- The second fresh interior vertex, of index `g.totalVertices + 1`. -/
def extendSnd (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    Fin (g.extendEdge x y).totalVertices :=
  ⟨g.totalVertices + 1, by rw [extendEdge_totalVertices]; omega⟩

@[simp] lemma extendFst_val (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (extendFst g x y).val = g.totalVertices := rfl

@[simp] lemma extendSnd_val (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (extendSnd g x y).val = g.totalVertices + 1 := rfl

/-! ## Adjacency and phase normal forms -/

/-- On a pair of old vertices the extended adjacency is the old adjacency with
    the pair `{x, y}` deleted. -/
lemma extendEdge_adj_cast (g : ZXGraph m n) (x y i j : Fin g.totalVertices) :
    (g.extendEdge x y).adj (extendCast g x y i) (extendCast g x y j) =
      if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then false else g.adj i j := by
  have hi := i.isLt
  have hj := j.isLt
  show extendAdjNat g x y i.val j.val = _
  rw [extendAdjNat, ite_eq_right (by omega)]
  by_cases h : (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  · rw [ite_eq_left h, ite_eq_left]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
    · exact Or.inr ⟨congrArg Fin.val h2, congrArg Fin.val h1⟩
  · rw [ite_eq_right h, ite_eq_right, adjNat_mk]
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
    · exact h (Or.inr ⟨Fin.ext h2, Fin.ext h1⟩)

/-- `w₁` is adjacent exactly to `x` among the old vertices. -/
@[simp] lemma extendEdge_adj_fst_cast (g : ZXGraph m n) (x y j : Fin g.totalVertices) :
    (g.extendEdge x y).adj (extendFst g x y) (extendCast g x y j) = decide (j = x) := by
  have hx := x.isLt
  have hy := y.isLt
  have hj := j.isLt
  show extendAdjNat g x y g.totalVertices j.val = _
  by_cases h : j = x
  · subst h
    rw [extendAdjNat, ite_eq_left (by omega)]
    simp
  · have hjx : j.val ≠ x.val := fun hh => h (Fin.ext hh)
    rw [extendAdjNat, ite_eq_right (by omega), ite_eq_right (by omega),
      adjNat_of_not_lt g (by omega)]
    simp [h]

/-- `w₂` is adjacent exactly to `y` among the old vertices. -/
@[simp] lemma extendEdge_adj_snd_cast (g : ZXGraph m n) (x y j : Fin g.totalVertices) :
    (g.extendEdge x y).adj (extendSnd g x y) (extendCast g x y j) = decide (j = y) := by
  have hx := x.isLt
  have hy := y.isLt
  have hj := j.isLt
  show extendAdjNat g x y (g.totalVertices + 1) j.val = _
  by_cases h : j = y
  · subst h
    rw [extendAdjNat, ite_eq_left (by omega)]
    simp
  · have hjy : j.val ≠ y.val := fun hh => h (Fin.ext hh)
    rw [extendAdjNat, ite_eq_right (by omega), ite_eq_right (by omega),
      adjNat_of_not_lt g (by omega)]
    simp [h]

/-- The two fresh vertices are adjacent. -/
@[simp] lemma extendEdge_adj_fst_snd (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (g.extendEdge x y).adj (extendFst g x y) (extendSnd g x y) = true := by
  show extendAdjNat g x y g.totalVertices (g.totalVertices + 1) = _
  rw [extendAdjNat, ite_eq_left (by omega)]

/-- Phases of the extended graph: the old phases on the old interior indices,
    `0` on the two fresh ones. -/
lemma extendEdge_phase (g : ZXGraph m n) (x y : Fin g.totalVertices)
    (i : Fin (g.extendEdge x y).numInterior) :
    (g.extendEdge x y).phase i =
      if h : i.val < g.numInterior then g.phase ⟨i.val, h⟩ else 0 := rfl

/-! ## Interiority -/

@[simp] lemma extendEdge_isInterior_fst (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (g.extendEdge x y).isInterior (extendFst g x y) := by
  show m + n ≤ g.totalVertices
  rw [ZXGraph.totalVertices]; omega

@[simp] lemma extendEdge_isInterior_snd (g : ZXGraph m n) (x y : Fin g.totalVertices) :
    (g.extendEdge x y).isInterior (extendSnd g x y) := by
  show m + n ≤ g.totalVertices + 1
  rw [ZXGraph.totalVertices]; omega

/-- An old interior vertex stays interior: `extendCast` preserves the index. -/
lemma extendEdge_isInterior_cast (g : ZXGraph m n) (x y w : Fin g.totalVertices)
    (hw : g.isInterior w) : (g.extendEdge x y).isInterior (extendCast g x y w) := hw

end ZXGraph

/-! ## The extension makes a boundary-adjacent spider interior-neighboured -/

/-- After extending the single boundary edge `{v, b}` of `v`, every neighbour of
    `v` is interior: the fresh vertex `w₁` replaces `b`, and the remaining
    neighbours of `v` were interior already. This is the hypothesis
    `allNeighboursInterior` required by `localComplementLC_preserves_clifford`
    and by `pivotLC_preserves`. -/
theorem allNeighboursInterior_extendEdge (g : ZXGraph m n) (v b : Fin g.totalVertices)
    (hadj : g.adj v b = true)
    (hrest : ∀ w, g.adj v w = true → w = b ∨ g.isInterior w) :
    allNeighboursInterior (g.extendEdge v b) (ZXGraph.extendCast g v b v) := by
  have hvb : v ≠ b := by
    rintro rfl
    rw [g.adj_irrefl] at hadj
    exact Bool.noConfusion hadj
  intro w hw
  -- Split on whether `w` is one of the two fresh vertices or an old vertex.
  rcases Nat.lt_trichotomy w.val g.totalVertices with hlt | heq | hgt
  · -- `w` is an old vertex.
    have hwc : w = ZXGraph.extendCast g v b ⟨w.val, hlt⟩ := Fin.ext rfl
    rw [hwc, ZXGraph.extendEdge_adj_cast] at hw
    have hne : ¬ ((v = v ∧ (⟨w.val, hlt⟩ : Fin g.totalVertices) = b) ∨
        (v = b ∧ (⟨w.val, hlt⟩ : Fin g.totalVertices) = v)) := by
      intro hc
      rw [ite_eq_left hc] at hw
      exact Bool.noConfusion hw
    rw [ite_eq_right hne] at hw
    rcases hrest _ hw with hwb | hint
    · exact absurd (Or.inl ⟨rfl, hwb⟩) hne
    · exact hint
  · -- `w = w₁`, the first fresh vertex.
    have : w = ZXGraph.extendFst g v b := Fin.ext heq
    rw [this]
    exact ZXGraph.extendEdge_isInterior_fst g v b
  · -- `w = w₂`, the second fresh vertex: not adjacent to `v`, since `v ≠ b`.
    have hwlt : w.val < g.totalVertices + 2 := w.isLt
    have hw2 : w = ZXGraph.extendSnd g v b :=
      Fin.ext (by rw [ZXGraph.extendSnd_val]; omega)
    rw [hw2, (g.extendEdge v b).adj_symm, ZXGraph.extendEdge_adj_snd_cast] at hw
    exact absurd (of_decide_eq_true hw) hvb

/-! ## The Hadamard kernel of the two-vertex insertion -/

/-- Hadamard edge factors are symmetric. -/
lemma hadamardMatrix_symm (a c : Fin 2) : hadamardMatrix a c = hadamardMatrix c a := by
  rw [hadamardMatrix_apply, hadamardMatrix_apply, Nat.mul_comm]

/-- Summing the two fresh bits of the inserted path contracts its three Hadamard
    edges to the single Hadamard edge they replace: `H * H * H = H`. -/
lemma hadamard_cubed_sum (a c : Fin 2) :
    (∑ p : Fin 2, ∑ q : Fin 2,
        hadamardMatrix a p * hadamardMatrix p q * hadamardMatrix q c) = hadamardMatrix a c := by
  have key : (hadamardMatrix * hadamardMatrix * hadamardMatrix) a c =
      ∑ p : Fin 2, ∑ q : Fin 2,
        hadamardMatrix a p * hadamardMatrix p q * hadamardMatrix q c := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [← key, hadamardMatrix_sq, Matrix.one_mul]

/-! ## Splitting the two fresh bits off an assignment -/

section Snoc

variable {T : ℕ}

/-- The assignment on `Fin (T + 2)` that extends `b` by the bits `c₁` at index `T`
    and `c₂` at index `T + 1`. -/
def snocPair (b : Fin T → Fin 2) (c₁ c₂ : Fin 2) : Fin (T + 2) → Fin 2 :=
  Fin.snoc (Fin.snoc b c₁) c₂

/-- Summation over assignments to `Fin (T + 1)` splits off the last bit. -/
lemma sum_snoc_last (F : (Fin (T + 1) → Fin 2) → ℂ) :
    (∑ b' : Fin (T + 1) → Fin 2, F b') =
      ∑ c : Fin 2, ∑ b : Fin T → Fin 2, F (Fin.snoc b c) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (T + 1) => Fin 2))
        (fun p => F (Fin.snoc p.2 p.1)) F (fun _ => rfl), Fintype.sum_prod_type]

/-- Summation over assignments to `Fin (T + 2)` splits off the last two bits. -/
lemma sum_snoc_two (F : (Fin (T + 2) → Fin 2) → ℂ) :
    (∑ b' : Fin (T + 2) → Fin 2, F b') =
      ∑ c₂ : Fin 2, ∑ c₁ : Fin 2, ∑ b : Fin T → Fin 2, F (snocPair b c₁ c₂) := by
  rw [sum_snoc_last]
  exact Finset.sum_congr rfl fun c₂ _ => sum_snoc_last _

/-- A product over `Fin (T + 2)` splits off its last two factors. -/
lemma prod_univ_add_two {M : Type*} [CommMonoid M] (f : Fin (T + 2) → M) :
    (∏ v, f v) =
      (∏ v : Fin T, f (Fin.castSucc (Fin.castSucc v))) *
        f (Fin.castSucc (Fin.last T)) * f (Fin.last (T + 1)) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]

variable (b : Fin T → Fin 2) (c₁ c₂ : Fin 2)

/-- Below index `T`, `snocPair` reads the old assignment. -/
lemma snocPair_of_lt (w : Fin (T + 2)) (i : Fin T) (h : w.val = i.val) :
    snocPair b c₁ c₂ w = b i := by
  have hw : w = Fin.castSucc (Fin.castSucc i) := Fin.ext h
  subst hw
  rw [snocPair, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- At index `T`, `snocPair` reads the first fresh bit. -/
lemma snocPair_fst (w : Fin (T + 2)) (h : w.val = T) : snocPair b c₁ c₂ w = c₁ := by
  have hw : w = Fin.castSucc (Fin.last T) := Fin.ext (by simpa using h)
  subst hw
  rw [snocPair, Fin.snoc_castSucc, Fin.snoc_last]

/-- At index `T + 1`, `snocPair` reads the second fresh bit. -/
lemma snocPair_snd (w : Fin (T + 2)) (h : w.val = T + 1) : snocPair b c₁ c₂ w = c₂ := by
  have hw : w = Fin.last (T + 1) := Fin.ext (by simpa using h)
  subst hw
  rw [snocPair, Fin.snoc_last]

end Snoc

/-! ## Transfer of the tensor-network data along the extension -/

section Transfer

variable (g : ZXGraph m n) (x y : Fin g.totalVertices) (b : Fin g.totalVertices → Fin 2)
  (c₁ c₂ : Fin 2)

/-- The assignment on the extended graph determined by an old assignment `b` and
    the bits `c₁`, `c₂` of the two fresh vertices. -/
def extendAssign : Fin (g.extendEdge x y).totalVertices → Fin 2 := snocPair b c₁ c₂

@[simp] lemma extendAssign_cast (v : Fin g.totalVertices) :
    extendAssign g x y b c₁ c₂ (ZXGraph.extendCast g x y v) = b v :=
  snocPair_of_lt b c₁ c₂ _ _ rfl

@[simp] lemma extendAssign_fst :
    extendAssign g x y b c₁ c₂ (ZXGraph.extendFst g x y) = c₁ := snocPair_fst b c₁ c₂ _ rfl

@[simp] lemma extendAssign_snd :
    extendAssign g x y b c₁ c₂ (ZXGraph.extendSnd g x y) = c₂ := snocPair_snd b c₁ c₂ _ rfl

/-- Summation over assignments of the extended graph splits into the old
    assignment and the two fresh bits. -/
lemma sum_extendAssign (Φ : (Fin (g.extendEdge x y).totalVertices → Fin 2) → ℂ) :
    (∑ b' : Fin (g.extendEdge x y).totalVertices → Fin 2, Φ b') =
      ∑ b : Fin g.totalVertices → Fin 2, ∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
        Φ (extendAssign g x y b c₁ c₂) := by
  have h1 : (∑ c₂ : Fin 2, ∑ c₁ : Fin 2, ∑ b : Fin g.totalVertices → Fin 2,
        Φ (extendAssign g x y b c₁ c₂))
      = ∑ b : Fin g.totalVertices → Fin 2, ∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
        Φ (extendAssign g x y b c₁ c₂) := by
    rw [Finset.sum_congr rfl (fun c₂ (_ : c₂ ∈ (Finset.univ : Finset (Fin 2))) =>
      Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
        (t := (Finset.univ : Finset (Fin g.totalVertices → Fin 2)))
        (f := fun c₁ b => Φ (extendAssign g x y b c₁ c₂)))]
    exact Finset.sum_comm
  exact (sum_snoc_two (T := g.totalVertices) Φ).trans h1

/-- A product over the extended vertex set splits off the two fresh vertices. -/
lemma prod_extendVertices {M : Type*} [CommMonoid M]
    (f : Fin (g.extendEdge x y).totalVertices → M) :
    (∏ v, f v) = (∏ v : Fin g.totalVertices, f (ZXGraph.extendCast g x y v)) *
      f (ZXGraph.extendFst g x y) * f (ZXGraph.extendSnd g x y) :=
  prod_univ_add_two (T := g.totalVertices) f

/-- Boundary pinning is unaffected by the extension: the pinned vertices keep
    their indices and their bits. -/
lemma compatible_extendEdge (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    compatible (g.extendEdge x y) i j (extendAssign g x y b c₁ c₂) ↔ compatible g i j b := by
  have hin : ∀ k : Fin m,
      snocPair b c₁ c₂ ⟨k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
        = b ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :=
    fun _ => snocPair_of_lt b c₁ c₂ _ _ rfl
  have hout : ∀ k : Fin n,
      snocPair b c₁ c₂ ⟨m + k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
        = b ⟨m + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :=
    fun _ => snocPair_of_lt b c₁ c₂ _ _ rfl
  unfold compatible
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).symm.trans (h1 k), fun k => (hout k).symm.trans (h2 k)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).trans (h1 k), fun k => (hout k).trans (h2 k)⟩

/-- Spider weights of the old vertices are unchanged. -/
lemma vertexWeight_extendEdge_cast (v : Fin g.totalVertices) :
    vertexWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂) (ZXGraph.extendCast g x y v)
      = vertexWeight g b v := by
  have hv : v.val < m + n + g.numInterior := v.isLt
  simp only [vertexWeight, ZXGraph.extendCast_val, extendAssign_cast]
  by_cases h : v.val ≥ m + n
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [ZXGraph.extendEdge_phase]
    rw [dite_eq_left (show v.val - (m + n) < g.numInterior by omega)]
  · rw [dite_eq_right h, dite_eq_right h]

/-- The two fresh vertices carry phase `0`, hence weight `1`. -/
lemma vertexWeight_extendEdge_fst :
    vertexWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
      (ZXGraph.extendFst g x y) = 1 := by
  unfold vertexWeight
  rw [dite_eq_left (show (ZXGraph.extendFst g x y).val ≥ m + n by
    simp only [ZXGraph.extendFst_val, ZXGraph.totalVertices]; omega)]
  simp only [ZXGraph.extendEdge_phase]
  rw [dite_eq_right (by simp only [ZXGraph.extendFst_val, ZXGraph.totalVertices]; omega)]
  split <;> simp

lemma vertexWeight_extendEdge_snd :
    vertexWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
      (ZXGraph.extendSnd g x y) = 1 := by
  unfold vertexWeight
  rw [dite_eq_left (show (ZXGraph.extendSnd g x y).val ≥ m + n by
    simp only [ZXGraph.extendSnd_val, ZXGraph.totalVertices]; omega)]
  simp only [ZXGraph.extendEdge_phase]
  rw [dite_eq_right (by simp only [ZXGraph.extendSnd_val, ZXGraph.totalVertices]; omega)]
  split <;> simp

/-- The vertex product is unchanged: the two fresh vertices contribute `1`. -/
lemma vertexProd_extendEdge :
    (∏ v : Fin (g.extendEdge x y).totalVertices,
        vertexWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂) v)
      = ∏ v : Fin g.totalVertices, vertexWeight g b v := by
  rw [prod_extendVertices g x y (vertexWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂)),
    vertexWeight_extendEdge_fst, vertexWeight_extendEdge_snd, mul_one, mul_one]
  exact Finset.prod_congr rfl fun v _ => vertexWeight_extendEdge_cast g x y b c₁ c₂ v

/-! ### Hadamard-edge factors of the extended graph -/

/-- A pair that is not in increasing index order carries no edge factor. -/
lemma edgeFactor_of_not_lt {g' : ZXGraph m n} (b' : Fin g'.totalVertices → Fin 2)
    (p : Fin g'.totalVertices × Fin g'.totalVertices) (h : ¬ p.1.val < p.2.val) :
    edgeFactor g' b' p = 1 := by
  rw [edgeFactor, ite_eq_right (fun hc => h hc.1)]

/-- On a pair of old vertices the extended edge factor is the old one, except on
    the deleted pair `{x, y}`. -/
lemma edgeFactor_extendEdge_cast (i j : Fin g.totalVertices) :
    edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        (ZXGraph.extendCast g x y i, ZXGraph.extendCast g x y j)
      = if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then 1 else edgeFactor g b (i, j) := by
  rw [edgeFactor, edgeFactor]
  simp only [ZXGraph.extendCast_val, ZXGraph.extendEdge_adj_cast, extendAssign_cast]
  by_cases hd : (i = x ∧ j = y) ∨ (i = y ∧ j = x)
  · simp only [ite_eq_left hd]
    rw [ite_eq_right (by rintro ⟨-, h2⟩; exact Bool.noConfusion h2)]
  · simp only [ite_eq_right hd]

/-- The old vertex `x` is joined to the first fresh vertex. -/
lemma edgeFactor_extendEdge_cast_fst (i : Fin g.totalVertices) :
    edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        (ZXGraph.extendCast g x y i, ZXGraph.extendFst g x y)
      = if i = x then hadamardMatrix (b i) c₁ else 1 := by
  rw [edgeFactor,
    (g.extendEdge x y).adj_symm (ZXGraph.extendCast g x y i) (ZXGraph.extendFst g x y)]
  simp only [ZXGraph.extendCast_val, ZXGraph.extendFst_val, ZXGraph.extendEdge_adj_fst_cast,
    extendAssign_cast, extendAssign_fst]
  by_cases h : i = x
  · rw [ite_eq_left ⟨i.isLt, by simp [h]⟩, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨-, h2⟩
    exact h (of_decide_eq_true h2)

/-- The old vertex `y` is joined to the second fresh vertex. -/
lemma edgeFactor_extendEdge_cast_snd (i : Fin g.totalVertices) :
    edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        (ZXGraph.extendCast g x y i, ZXGraph.extendSnd g x y)
      = if i = y then hadamardMatrix (b i) c₂ else 1 := by
  rw [edgeFactor,
    (g.extendEdge x y).adj_symm (ZXGraph.extendCast g x y i) (ZXGraph.extendSnd g x y)]
  simp only [ZXGraph.extendCast_val, ZXGraph.extendSnd_val, ZXGraph.extendEdge_adj_snd_cast,
    extendAssign_cast, extendAssign_snd]
  have hi : i.val < g.totalVertices + 1 := by have := i.isLt; omega
  by_cases h : i = y
  · rw [ite_eq_left ⟨hi, by simp [h]⟩, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨-, h2⟩
    exact h (of_decide_eq_true h2)

/-- The two fresh vertices are joined. -/
lemma edgeFactor_extendEdge_fst_snd :
    edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        (ZXGraph.extendFst g x y, ZXGraph.extendSnd g x y) = hadamardMatrix c₁ c₂ := by
  rw [edgeFactor, ite_eq_left]
  · simp
  · refine ⟨by simp, ?_⟩
    simp only [ZXGraph.extendEdge_adj_fst_snd]

/-! ### The edge product of the extended graph -/

/-- The extended Hadamard-edge product splits into the old pairs — with the pair
    `{x, y}` contributing `1` — and the three factors of the inserted path. -/
lemma edgeProd_extendEdge_split :
    (∏ p : Fin (g.extendEdge x y).totalVertices × Fin (g.extendEdge x y).totalVertices,
        edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂) p)
      = (∏ p : Fin g.totalVertices × Fin g.totalVertices,
          if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then (1 : ℂ) else edgeFactor g b p)
        * (hadamardMatrix (b x) c₁ * hadamardMatrix c₁ c₂ * hadamardMatrix (b y) c₂) := by
  have hrow : ∀ i : Fin g.totalVertices,
      (∏ j : Fin (g.extendEdge x y).totalVertices,
          edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
            (ZXGraph.extendCast g x y i, j))
        = (∏ j : Fin g.totalVertices,
            if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then (1 : ℂ) else edgeFactor g b (i, j))
          * (if i = x then hadamardMatrix (b i) c₁ else 1)
          * (if i = y then hadamardMatrix (b i) c₂ else 1) := by
    intro i
    rw [prod_extendVertices g x y (fun j => edgeFactor (g.extendEdge x y)
        (extendAssign g x y b c₁ c₂) (ZXGraph.extendCast g x y i, j)),
      edgeFactor_extendEdge_cast_fst, edgeFactor_extendEdge_cast_snd]
    congr 2
    exact Finset.prod_congr rfl fun j _ => edgeFactor_extendEdge_cast g x y b c₁ c₂ i j
  have hfst : (∏ j : Fin (g.extendEdge x y).totalVertices,
      edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        (ZXGraph.extendFst g x y, j)) = hadamardMatrix c₁ c₂ := by
    rw [prod_extendVertices g x y (fun j => edgeFactor (g.extendEdge x y)
        (extendAssign g x y b c₁ c₂) (ZXGraph.extendFst g x y, j)),
      Finset.prod_eq_one (fun j _ => edgeFactor_of_not_lt _ _
        (by have := j.isLt; simp only [ZXGraph.extendFst_val, ZXGraph.extendCast_val]; omega)),
      edgeFactor_of_not_lt _ _ (by simp),
      edgeFactor_extendEdge_fst_snd]
    ring
  have hsnd : (∏ j : Fin (g.extendEdge x y).totalVertices,
      edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        (ZXGraph.extendSnd g x y, j)) = 1 := by
    rw [prod_extendVertices g x y (fun j => edgeFactor (g.extendEdge x y)
        (extendAssign g x y b c₁ c₂) (ZXGraph.extendSnd g x y, j)),
      Finset.prod_eq_one (fun j _ => edgeFactor_of_not_lt _ _
        (by have := j.isLt; simp only [ZXGraph.extendSnd_val, ZXGraph.extendCast_val]; omega)),
      edgeFactor_of_not_lt _ _ (by simp),
      edgeFactor_of_not_lt _ _ (by simp)]
    ring
  have hflat : (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then (1 : ℂ) else edgeFactor g b p)
      = ∏ i : Fin g.totalVertices, ∏ j : Fin g.totalVertices,
          if (i = x ∧ j = y) ∨ (i = y ∧ j = x) then (1 : ℂ) else edgeFactor g b (i, j) :=
    Fintype.prod_prod_type _
  rw [Fintype.prod_prod_type, prod_extendVertices g x y
      (fun i => ∏ j : Fin (g.extendEdge x y).totalVertices,
        edgeFactor (g.extendEdge x y) (extendAssign g x y b c₁ c₂) (i, j)),
    hfst, hsnd, Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => hrow i), hflat,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

/-! ### Deleting the replaced edge -/

/-- Restoring the deleted edge factor of an increasing pair recovers the whole
    edge product. -/
lemma prod_delete_pair (u v : Fin g.totalVertices) (huv : u.val < v.val)
    (hadj : g.adj u v = true) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then (1 : ℂ) else edgeFactor g b p)
      * hadamardMatrix (b u) (b v)
      = ∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p := by
  classical
  have hmem : ((u, v) : Fin g.totalVertices × Fin g.totalVertices) ∈
      (Finset.univ : Finset (Fin g.totalVertices × Fin g.totalVertices)) := Finset.mem_univ _
  have hoff : ∀ p ∈ (Finset.univ : Finset (Fin g.totalVertices × Fin g.totalVertices)).erase (u, v),
      (if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then (1 : ℂ) else edgeFactor g b p)
        = edgeFactor g b p := by
    intro p hp
    rw [Finset.mem_erase] at hp
    by_cases hd : (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)
    · rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (Prod.ext h1 h2) hp.1
      · rw [ite_eq_left (Or.inr ⟨h1, h2⟩)]
        refine (edgeFactor_of_not_lt b p ?_).symm
        rw [h1, h2]
        omega
    · rw [ite_eq_right hd]
  have hA : (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        if (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u) then (1 : ℂ) else edgeFactor g b p)
      = ∏ p ∈ (Finset.univ : Finset (Fin g.totalVertices × Fin g.totalVertices)).erase (u, v),
          edgeFactor g b p := by
    rw [← Finset.mul_prod_erase _ _ hmem, ite_eq_left (Or.inl ⟨rfl, rfl⟩), one_mul]
    exact Finset.prod_congr rfl hoff
  have hB : (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p)
      = hadamardMatrix (b u) (b v) *
        ∏ p ∈ (Finset.univ : Finset (Fin g.totalVertices × Fin g.totalVertices)).erase (u, v),
          edgeFactor g b p := by
    rw [← Finset.mul_prod_erase _ _ hmem]
    congr 1
    rw [edgeFactor, ite_eq_left ⟨huv, hadj⟩]
  rw [hA, hB]
  ring

/-- Restoring the factor of the replaced edge `{x, y}` recovers the whole edge
    product of `g`. -/
lemma edgeProd_delete (hxy : g.adj x y = true) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then (1 : ℂ) else edgeFactor g b p)
      * hadamardMatrix (b x) (b y)
      = ∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p := by
  have hne : x.val ≠ y.val := by
    intro h
    rw [Fin.ext h, g.adj_irrefl] at hxy
    exact Bool.noConfusion hxy
  rcases Nat.lt_or_ge x.val y.val with h | h
  · exact prod_delete_pair g b x y h hxy
  · have hlt : y.val < x.val := by omega
    have hyx : g.adj y x = true := by rw [g.adj_symm]; exact hxy
    rw [hadamardMatrix_symm (b x) (b y), ← prod_delete_pair g b y x hlt hyx]
    congr 1
    exact Finset.prod_congr rfl fun p _ => if_congr or_comm rfl rfl

/-! ## The extension preserves the denotation -/

/-- Summing the two fresh bits contracts the inserted path back to the replaced
    Hadamard edge, leaving the assignment weight unchanged. -/
lemma assignWeight_extendEdge (hxy : g.adj x y = true) :
    (∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
        assignWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂)) = assignWeight g b := by
  have hK : (∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
      hadamardMatrix (b x) c₁ * hadamardMatrix c₁ c₂ * hadamardMatrix (b y) c₂)
      = hadamardMatrix (b x) (b y) := by
    rw [Finset.sum_comm, ← hadamard_cubed_sum (b x) (b y)]
    exact Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => by
      rw [hadamardMatrix_symm (b y) c₂]
  have hfac : ∀ c₁ c₂ : Fin 2,
      assignWeight (g.extendEdge x y) (extendAssign g x y b c₁ c₂)
        = ((∏ v : Fin g.totalVertices, vertexWeight g b v) *
            ∏ p : Fin g.totalVertices × Fin g.totalVertices,
              if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then (1 : ℂ)
              else edgeFactor g b p)
          * (hadamardMatrix (b x) c₁ * hadamardMatrix c₁ c₂ * hadamardMatrix (b y) c₂) := by
    intro c₁ c₂
    rw [assignWeight, vertexProd_extendEdge, edgeProd_extendEdge_split, ← mul_assoc]
  rw [Finset.sum_congr rfl (fun c₂ (_ : c₂ ∈ (Finset.univ : Finset (Fin 2))) =>
    Finset.sum_congr rfl (fun c₁ (_ : c₁ ∈ (Finset.univ : Finset (Fin 2))) => hfac c₁ c₂))]
  simp only [← Finset.mul_sum, hK]
  rw [assignWeight, mul_assoc, edgeProd_delete g x y b hxy]

end Transfer

/-- **Input/output extension preserves the denotation.** Replacing an edge of a
    graph-like ZX graph by a path through two fresh phase-`0` interior vertices
    leaves `graphDenote` unchanged, exactly (no scalar). -/
theorem graphDenote_extendEdge (g : ZXGraph m n) (x y : Fin g.totalVertices)
    (hxy : g.adj x y = true) : graphDenote (g.extendEdge x y) = graphDenote g := by
  ext i j
  simp only [graphDenote, Matrix.of_apply]
  rw [sum_extendAssign g x y]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcompat : ∀ c₁ c₂ : Fin 2,
      (if compatible (g.extendEdge x y) i j (extendAssign g x y b c₁ c₂) then (1 : ℂ) else 0)
        = if compatible g i j b then (1 : ℂ) else 0 :=
    fun c₁ c₂ => if_congr (compatible_extendEdge g x y b c₁ c₂ i j) rfl rfl
  simp only [hcompat, ← Finset.mul_sum]
  rw [assignWeight_extendEdge g x y b hxy]

/-! ## Local complementation at a boundary-adjacent Clifford spider -/

/-- The phase of an old interior vertex is unchanged by the extension. -/
lemma extendEdge_phase_interiorIndex (g : ZXGraph m n) (x y v : Fin g.totalVertices)
    (hv : g.isInterior v) :
    (g.extendEdge x y).phase
        (interiorIndex (g.extendEdge x y) (ZXGraph.extendCast g x y v)
          (ZXGraph.extendEdge_isInterior_cast g x y v hv))
      = g.phase (interiorIndex g v hv) := by
  rw [ZXGraph.extendEdge_phase]
  have hlt : v.val - (m + n) < g.numInterior := by
    have hv' : v.val < g.totalVertices := v.isLt
    have : v.val ≥ m + n := hv
    simp only [ZXGraph.totalVertices] at hv'
    omega
  exact dite_eq_left hlt

/-- **Local complementation at a Clifford spider adjacent to one boundary
    vertex.** `localComplementLC_preserves_clifford` requires every neighbour of
    the rewritten vertex to be interior, which fails at a spider joined to an
    input or an output. Extending that one edge restores the hypothesis and
    leaves `graphDenote` unchanged, so the rewrite is sound on the original
    graph up to the same nonzero scalar. -/
theorem localComplementLC_preserves_clifford_of_boundary
    (g : ZXGraph m n) (v b : Fin g.totalVertices) (hv : g.isInterior v)
    (hadj : g.adj v b = true)
    (hrest : ∀ w, g.adj v w = true → w = b ∨ g.isInterior w)
    (hph : g.phase (interiorIndex g v hv) = Real.pi / 2) :
    GraphEquiv
      (graphDenote ((g.extendEdge v b).localComplementLC (ZXGraph.extendCast g v b v)))
      (graphDenote g) := by
  have hv' : (g.extendEdge v b).isInterior (ZXGraph.extendCast g v b v) :=
    ZXGraph.extendEdge_isInterior_cast g v b v hv
  have hph' : (g.extendEdge v b).phase
      (interiorIndex (g.extendEdge v b) (ZXGraph.extendCast g v b v) hv') = Real.pi / 2 := by
    rw [extendEdge_phase_interiorIndex g v b v hv, hph]
  have h := localComplementLC_preserves_clifford (g.extendEdge v b)
    (ZXGraph.extendCast g v b v) hv' hph'
    (allNeighboursInterior_extendEdge g v b hadj hrest)
  rwa [graphDenote_extendEdge g v b hadj] at h


end CatCrypt.Quantum.ZXGraph

end
