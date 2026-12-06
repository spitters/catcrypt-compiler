/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXUnfuse

/-!
# The CNOT step of frontier extraction

`rowAdd g c fc ft` is the biadjacency row operation of the extraction algorithm
of Duncan, Kissinger, Perdrix and van de Wetering (*Graph-theoretic
simplification of quantum circuits with the ZX-calculus*, §7): with `fc`, `ft`
the frontier spiders of wires `c`, `t`, every edge between `ft` and a neighbour
of `fc` other than the output of `c` is toggled, and `ft` gains the phase `π`
when `fc` and `ft` are joined. `graphDenote_rowAdd` states that, with `fc` at
phase `0`, the graph before the operation denotes `CNOT` with control `c` and
target `t` applied to the graph after it, up to a nonzero scalar.

## Proof shape

An assignment's weight splits at one vertex into that vertex's spider weight,
the Hadamard factors of its edges, and a remainder that does not read its bit
(`assignWeight_split_at`). Splitting at `fc` shows that adding the bit of `ft`
to the bit of `fc` multiplies the weight of `g` by a sign over the neighbours
of `fc`; splitting at `ft` shows that `rowAdd` multiplies the weight by the
same sign over the toggled neighbours, times a constant; and splitting at the
output of `t` shows that flipping the pinned output bit by the bit of the
output of `c` supplies the remaining sign. The bit addition at `fc` is a
bijection on assignments, so the two entry sums agree up to the constant.

## Main results

* `rowAdd` — the row operation on `ZXGraph n n`.
* `graphDenote_rowAdd` — `graphDenote g = k • (embedGate2 n c t cnot hct *
  graphDenote (rowAdd g c fc ft))`, with `k = rowAddScalar g c fc ft`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

/-! ## The row operation -/

/-- The vertices whose edge to `ft` the row operation toggles: the neighbours of
    `fc` other than the output of `c` and `ft` itself. -/
def rowAddToggled (g : ZXGraph n n) (c : Fin n) (fc ft z : Fin g.totalVertices) : Prop :=
  g.adj fc z = true ∧ z ≠ outV g c ∧ z ≠ ft

instance (g : ZXGraph n n) (c : Fin n) (fc ft z : Fin g.totalVertices) :
    Decidable (rowAddToggled g c fc ft z) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The adjacency after the row operation: every edge between `ft` and a
    neighbour of `fc` other than the output of `c` is toggled. -/
def rowAddAdj (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (i j : Fin g.totalVertices) : Bool :=
  if i = j then false
  else if i = ft ∧ j ≠ outV g c ∧ j ≠ ft then g.adj i j != g.adj fc j
  else if j = ft ∧ i ≠ outV g c ∧ i ≠ ft then g.adj i j != g.adj fc i
  else g.adj i j

lemma rowAddAdj_symm (g : ZXGraph n n) (c : Fin n) (fc ft i j : Fin g.totalVertices) :
    rowAddAdj g c fc ft i j = rowAddAdj g c fc ft j i := by
  simp only [rowAddAdj]
  by_cases h1 : i = j
  · rw [ite_eq_left h1, ite_eq_left h1.symm]
  · rw [ite_eq_right h1, ite_eq_right (Ne.symm h1)]
    by_cases h2 : i = ft ∧ j ≠ outV g c ∧ j ≠ ft
    · rw [ite_eq_left h2, ite_eq_right (show ¬ (j = ft ∧ i ≠ outV g c ∧ i ≠ ft) from fun h => h2.2.2 h.1),
        ite_eq_left h2, g.adj_symm i j]
    · rw [ite_eq_right h2]
      by_cases h3 : j = ft ∧ i ≠ outV g c ∧ i ≠ ft
      · rw [ite_eq_left h3, ite_eq_left h3, g.adj_symm i j]
      · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h2, g.adj_symm i j]

lemma rowAddAdj_irrefl (g : ZXGraph n n) (c : Fin n) (fc ft i : Fin g.totalVertices) :
    rowAddAdj g c fc ft i i = false := by
  rw [rowAddAdj, ite_eq_left rfl]

/-- **The row operation.** The edges between `ft` and the neighbours of `fc`
    other than the output of `c` are toggled, and `ft` gains the phase `π` when
    `fc` and `ft` are joined. -/
noncomputable def rowAdd (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices) :
    ZXGraph n n where
  numInterior := g.numInterior
  phase := fun i =>
    if n + n + i.val = ft.val ∧ g.adj fc ft = true then g.phase i + Real.pi else g.phase i
  adj := rowAddAdj g c fc ft
  adj_symm := rowAddAdj_symm g c fc ft
  adj_irrefl := rowAddAdj_irrefl g c fc ft

-- `rowAdd` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets `Fin g.totalVertices` and `Fin (rowAdd g c fc ft).totalVertices`
-- be identified.
attribute [local implicit_reducible] rowAdd

@[simp] lemma rowAdd_numInterior (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices) :
    (rowAdd g c fc ft).numInterior = g.numInterior := rfl

/-- The row operation at `ft`: the edge to `z` is toggled exactly when `z` is a
    toggled vertex. -/
lemma rowAddAdj_ft (g : ZXGraph n n) (c : Fin n) (fc ft z : Fin g.totalVertices) :
    rowAddAdj g c fc ft ft z =
      if rowAddToggled g c fc ft z then !g.adj ft z else g.adj ft z := by
  by_cases hz : ft = z
  · subst hz
    rw [rowAddAdj, ite_eq_left rfl, ite_eq_right (fun h => h.2.2 rfl), g.adj_irrefl]
  · rw [rowAddAdj, ite_eq_right hz]
    by_cases ho : z = outV g c
    · rw [ite_eq_right (fun h => h.2.1 ho), ite_eq_right (fun h => hz h.1.symm),
        ite_eq_right (fun h => h.2.1 ho)]
    · rw [ite_eq_left ⟨rfl, ho, fun h => hz h.symm⟩]
      by_cases hfc : g.adj fc z = true
      · rw [ite_eq_left ⟨hfc, ho, fun h => hz h.symm⟩, hfc]
        cases g.adj ft z <;> rfl
      · have hfc' : g.adj fc z = false := by simpa using hfc
        rw [ite_eq_right (fun h => hfc h.1), hfc']
        cases g.adj ft z <;> rfl

/-- Away from `ft`, the row operation keeps the adjacency. -/
lemma rowAddAdj_of_ne (g : ZXGraph n n) (c : Fin n) (fc ft i j : Fin g.totalVertices)
    (hi : i ≠ ft) (hj : j ≠ ft) : rowAddAdj g c fc ft i j = g.adj i j := by
  by_cases hij : i = j
  · subst hij
    rw [rowAddAdj_irrefl, g.adj_irrefl]
  · rw [rowAddAdj, ite_eq_right hij, ite_eq_right (fun h => hi h.1), ite_eq_right (fun h => hj h.1)]

/-! ## The edge product, split at a vertex

The edge product is stated over an adjacency function on `Fin N` rather than a
graph, so that the products of `g` and of `rowAdd g …`, whose vertex types are
equal only by unfolding, are both indexed by `Fin g.totalVertices`. -/

/-- The Hadamard-edge factor of an ordered pair under an adjacency function:
    `edgeFactor` with the graph replaced by its adjacency. -/
noncomputable def edgeTerm {N : ℕ} (adj : Fin N → Fin N → Bool) (b : Fin N → Fin 2)
    (p : Fin N × Fin N) : ℂ :=
  if p.1.val < p.2.val ∧ adj p.1 p.2 = true then hadamardMatrix (b p.1) (b p.2) else 1

/-- The adjacency of `g`, typed over `Fin g.totalVertices`. -/
def adjOf {m : ℕ} (g : ZXGraph m n) : Fin g.totalVertices → Fin g.totalVertices → Bool := g.adj

@[simp] lemma adjOf_apply {m : ℕ} (g : ZXGraph m n) (i j : Fin g.totalVertices) :
    adjOf g i j = g.adj i j := rfl

lemma edgeFactor_eq_edgeTerm {m : ℕ} (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeFactor g b p = edgeTerm (adjOf g) b p := rfl

lemma edgeTerm_of_not_lt {N : ℕ} (adj : Fin N → Fin N → Bool) (b : Fin N → Fin 2)
    (p : Fin N × Fin N) (h : ¬ p.1.val < p.2.val) : edgeTerm adj b p = 1 :=
  ite_eq_right fun hc => h hc.1

lemma edgeTerm_congr {N : ℕ} (adj : Fin N → Fin N → Bool) (b b' : Fin N → Fin 2)
    (p : Fin N × Fin N) (h1 : b p.1 = b' p.1) (h2 : b p.2 = b' p.2) :
    edgeTerm adj b p = edgeTerm adj b' p := by
  simp only [edgeTerm, h1, h2]

/-- The Hadamard factors of the edges at `u`. -/
noncomputable def edgeProdAt {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N)
    (b : Fin N → Fin 2) : ℂ :=
  ∏ z, if adj u z = true then hadamardMatrix (b u) (b z) else 1

/-- The edge product over the ordered pairs avoiding `u`. -/
noncomputable def edgeProdOff {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N)
    (b : Fin N → Fin 2) : ℂ :=
  ∏ p : Fin N × Fin N, if p.1 = u ∨ p.2 = u then 1 else edgeTerm adj b p

/-- The two ordered pairs on an edge at `u` contribute one Hadamard entry. -/
lemma edgeTerm_mul_edgeTerm_swap {N : ℕ} (adj : Fin N → Fin N → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (b : Fin N → Fin 2) (u z : Fin N) (hz : z ≠ u) :
    edgeTerm adj b (u, z) * edgeTerm adj b (z, u)
      = if adj u z = true then hadamardMatrix (b u) (b z) else 1 := by
  have hne : u.val ≠ z.val := fun h => hz (Fin.ext h.symm)
  simp only [edgeTerm]
  by_cases hadj : adj u z = true
  · rw [ite_eq_left hadj]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left ⟨hlt, hadj⟩, ite_eq_right (fun h => absurd h.1 (by omega)), mul_one]
    · rw [ite_eq_right (fun h => absurd h.1 (by omega)), ite_eq_left ⟨hgt, by rw [hsymm]; exact hadj⟩,
        one_mul, hadamardMatrix_symm]
  · have hadj' : ¬ adj z u = true := by rw [hsymm]; exact hadj
    rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.2), ite_eq_right (fun h => hadj' h.2), mul_one]

/-- **Splitting the edge product at `u`**: the edges at `u` and the pairs
    avoiding `u`. -/
lemma edgeProd_split_at {N : ℕ} (adj : Fin N → Fin N → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (hirr : ∀ i, adj i i = false) (u : Fin N)
    (b : Fin N → Fin 2) :
    (∏ p, edgeTerm adj b p) = edgeProdAt adj u b * edgeProdOff adj u b := by
  have hpt : ∀ p : Fin N × Fin N,
      edgeTerm adj b p
        = (if p.1 = u ∨ p.2 = u then 1 else edgeTerm adj b p) *
          ((if p.1 = u ∧ p.2 ≠ u then edgeTerm adj b p else 1) *
            (if p.2 = u ∧ p.1 ≠ u then edgeTerm adj b p else 1)) := by
    intro p
    by_cases hp1 : p.1 = u
    · by_cases hp2 : p.2 = u
      · rw [ite_eq_left (Or.inl hp1), ite_eq_right (fun h => h.2 hp2), ite_eq_right (fun h => h.2 hp1),
          edgeTerm_of_not_lt adj b p (by rw [hp1, hp2]; exact lt_irrefl _)]
        ring
      · rw [ite_eq_left (Or.inl hp1), ite_eq_left ⟨hp1, hp2⟩, ite_eq_right (fun h => hp2 h.1)]
        ring
    · by_cases hp2 : p.2 = u
      · rw [ite_eq_left (Or.inr hp2), ite_eq_right (fun h => hp1 h.1), ite_eq_left ⟨hp2, hp1⟩]
        ring
      · rw [ite_eq_right (by tauto), ite_eq_right (fun h => hp1 h.1), ite_eq_right (fun h => hp2 h.1)]
        ring
  have hrow : (∏ p : Fin N × Fin N, if p.1 = u ∧ p.2 ≠ u then edgeTerm adj b p else 1)
      = ∏ z, if z ≠ u then edgeTerm adj b (u, z) else 1 := by
    rw [Fintype.prod_prod_type]
    rw [show (∏ x, ∏ y, if x = u ∧ y ≠ u then edgeTerm adj b (x, y) else 1)
        = ∏ x, if x = u then ∏ y, (if y ≠ u then edgeTerm adj b (x, y) else 1) else 1 from
      Finset.prod_congr rfl fun x _ => by
        by_cases hx : x = u
        · rw [ite_eq_left hx]
          exact Finset.prod_congr rfl fun y _ => by simp only [hx, true_and]
        · rw [ite_eq_right hx]
          exact Finset.prod_eq_one fun y _ => ite_eq_right (fun h => hx h.1)]
    rw [Fintype.prod_ite_eq']
  have hcol : (∏ p : Fin N × Fin N, if p.2 = u ∧ p.1 ≠ u then edgeTerm adj b p else 1)
      = ∏ z, if z ≠ u then edgeTerm adj b (z, u) else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ≠ u
    · rw [ite_eq_left hx]
      rw [show (∏ y, if y = u ∧ x ≠ u then edgeTerm adj b (x, y) else 1)
          = ∏ y, if y = u then edgeTerm adj b (x, y) else 1 from
        Finset.prod_congr rfl fun y _ => by simp only [ne_eq, hx, not_false_eq_true, and_true]]
      rw [Fintype.prod_ite_eq']
    · rw [ite_eq_right hx]
      exact Finset.prod_eq_one fun y _ => ite_eq_right (fun h => hx h.2)
  rw [Finset.prod_congr rfl (fun p _ => hpt p), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, hrow, hcol, ← Finset.prod_mul_distrib, edgeProdAt, edgeProdOff,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases hz : z ≠ u
  · rw [ite_eq_left hz, ite_eq_left hz, edgeTerm_mul_edgeTerm_swap adj hsymm b u z hz]
  · rw [ite_eq_right hz, ite_eq_right hz, mul_one]
    rw [not_not] at hz
    rw [hz, hirr, ite_eq_right Bool.false_ne_true]

/-- The edge product avoiding `u` reads only the bits away from `u`. -/
lemma edgeProdOff_congr {N : ℕ} (adj : Fin N → Fin N → Bool) (u : Fin N)
    (b b' : Fin N → Fin 2) (h : ∀ z, z ≠ u → b z = b' z) :
    edgeProdOff adj u b = edgeProdOff adj u b' := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 = u ∨ p.2 = u
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact edgeTerm_congr adj b b' p (h _ (fun h1 => hp (Or.inl h1)))
      (h _ (fun h2 => hp (Or.inr h2)))

/-- The edge product avoiding `u` reads only the adjacency away from `u`. -/
lemma edgeProdOff_congr_adj {N : ℕ} (adj adj' : Fin N → Fin N → Bool) (u : Fin N)
    (b : Fin N → Fin 2) (h : ∀ i j, i ≠ u → j ≠ u → adj i j = adj' i j) :
    edgeProdOff adj u b = edgeProdOff adj' u b := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 = u ∨ p.2 = u
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, edgeTerm, edgeTerm,
      h p.1 p.2 (fun h1 => hp (Or.inl h1)) (fun h2 => hp (Or.inr h2))]

/-! ## The weight, split at a vertex -/

/-- The part of an assignment's weight that does not read the bit at `u`: the
    spider weights away from `u` and the edge factors of the pairs avoiding `u`. -/
noncomputable def restAt {m : ℕ} (g : ZXGraph m n) (u : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ v ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase u, vertexWeight g b v) *
    edgeProdOff (adjOf g) u b

/-- **The weight, split at `u`.** -/
lemma assignWeight_split_at {m : ℕ} (g : ZXGraph m n) (u : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight g b = (vertexWeight g b u * edgeProdAt (adjOf g) u b) * restAt g u b := by
  rw [assignWeight, restAt,
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin g.totalVertices))
      (fun v => vertexWeight g b v) (Finset.mem_univ u),
    Finset.prod_congr rfl (fun p _ => edgeFactor_eq_edgeTerm g b p),
    edgeProd_split_at (adjOf g) g.adj_symm g.adj_irrefl u b]
  ring

lemma restAt_update {m : ℕ} (g : ZXGraph m n) (u : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (y : Fin 2) :
    restAt g u (Function.update b u y) = restAt g u b := by
  unfold restAt
  congr 1
  · exact Finset.prod_congr rfl fun v hv =>
      vertexWeight_congr g _ _ v (Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _)
  · exact edgeProdOff_congr _ u _ _ fun z hz => Function.update_of_ne hz _ _

/-! ## Scalars -/

lemma sqrt_two_ne_zero' : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  simp only [ne_eq, Complex.ofReal_eq_zero]
  positivity

lemma sqrt_two_mul_self : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- A Hadamard entry squared is `2⁻¹`. -/
lemma hadamardMatrix_mul_self (a c : Fin 2) : hadamardMatrix a c * hadamardMatrix a c = (2 : ℂ)⁻¹ := by
  rw [hadamardMatrix_apply, ← Builder.hadamard_inv_sqrt]
  fin_cases a <;> fin_cases c <;> simp
  all_goals rw [← mul_inv, sqrt_two_mul_self]

/-- `√2` times a diagonal Hadamard entry is the sign of the bit. -/
lemma sqrt_two_mul_hadamard_self (x : Fin 2) :
    ((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix x x = (-1) ^ x.val := by
  rw [hadamardMatrix_apply, ← Builder.hadamard_inv_sqrt, ← mul_assoc,
    mul_inv_cancel₀ sqrt_two_ne_zero', one_mul, fin_two_val_mul_self]

/-- A Hadamard entry at a sum of bits splits into the two entries, at `√2`. -/
lemma hadamard_add_left (x y v : Fin 2) :
    hadamardMatrix (x + y) v
      = ((Real.sqrt 2 : ℝ) : ℂ) * (hadamardMatrix x v * hadamardMatrix y v) := by
  rw [Builder.hadamard_mul_hadamard_row, ← mul_assoc, mul_inv_cancel₀ sqrt_two_ne_zero',
    one_mul]

lemma fin_two_eq_zero_of_ne_one (x : Fin 2) (h : x ≠ 1) : x = 0 := by
  revert h; revert x; decide

lemma fin_two_add_add_self (x y : Fin 2) : x + y + y = x := by
  revert y; revert x; decide

lemma prod_ite_and_const {α : Type*} [Fintype α] [DecidableEq α] (P : Prop) [Decidable P]
    (f : α → ℂ) (a : α) :
    (∏ z, if z = a ∧ P then f z else 1) = if P then f a else 1 := by
  by_cases hP : P
  · simp only [hP, and_true, ite_true, Fintype.prod_ite_eq']
  · simp only [hP, and_false, ite_false, Finset.prod_const_one]

/-- The constant by which the row operation scales an entry: `√2` for each
    toggled edge that was present and `(√2)⁻¹` for each that was absent. -/
noncomputable def rowAddRatio (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices) : ℂ :=
  ∏ z : Fin g.totalVertices, if rowAddToggled g c fc ft z then
    (if g.adj ft z = true then ((Real.sqrt 2 : ℝ) : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) else 1

/-- The scalar of `graphDenote_rowAdd`: `(√2)⁻¹` for each toggled edge that was
    present and `√2` for each that was absent, the inverse of `rowAddRatio`. -/
noncomputable def rowAddScalar (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices) : ℂ :=
  ∏ z : Fin g.totalVertices, if rowAddToggled g c fc ft z then
    (if g.adj ft z = true then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)) else 1

lemma rowAddScalar_mul_ratio (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices) :
    rowAddScalar g c fc ft * rowAddRatio g c fc ft = 1 := by
  rw [rowAddScalar, rowAddRatio, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun z _ => ?_
  by_cases hz : rowAddToggled g c fc ft z
  · rw [ite_eq_left hz, ite_eq_left hz]
    by_cases ha : g.adj ft z = true
    · rw [ite_eq_left ha, ite_eq_left ha, inv_mul_cancel₀ sqrt_two_ne_zero']
    · rw [ite_eq_right ha, ite_eq_right ha, mul_inv_cancel₀ sqrt_two_ne_zero']
  · rw [ite_eq_right hz, ite_eq_right hz, mul_one]

lemma rowAddScalar_ne_zero (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices) :
    rowAddScalar g c fc ft ≠ 0 :=
  left_ne_zero_of_mul_eq_one (rowAddScalar_mul_ratio g c fc ft)

/-! ## The row operation at `ft` -/

/-- Away from `ft`, the row operation keeps the spider weights. -/
lemma vertexWeight_rowAdd_of_ne (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (v : Fin g.totalVertices) (hv : v ≠ ft) :
    vertexWeight (rowAdd g c fc ft) b v = vertexWeight g b v := by
  by_cases hi : v.val ≥ n + n
  · rw [vertexWeight_interior (rowAdd g c fc ft) b hi, vertexWeight_interior g b hi]
    have : (rowAdd g c fc ft).phase (interiorIndex (rowAdd g c fc ft) v hi)
        = g.phase (interiorIndex g v hi) := by
      show (if n + n + (v.val - (n + n)) = ft.val ∧ g.adj fc ft = true
        then g.phase (interiorIndex g v hi) + Real.pi else g.phase (interiorIndex g v hi))
          = g.phase (interiorIndex g v hi)
      rw [ite_eq_right (fun h => hv (Fin.ext (by have := h.1; omega)))]
    rw [this]
  · rw [vertexWeight_boundary (rowAdd g c fc ft) b hi, vertexWeight_boundary g b hi]

/-- At `ft`, the row operation multiplies the spider weight by the sign of the
    bit when `fc` and `ft` are joined. -/
lemma vertexWeight_rowAdd_ft (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (hft : g.isInterior ft) (b : Fin g.totalVertices → Fin 2) :
    vertexWeight (rowAdd g c fc ft) b ft
      = (if g.adj fc ft = true then (-1 : ℂ) ^ (b ft).val else 1) * vertexWeight g b ft := by
  have hge : ft.val ≥ n + n := hft
  rw [vertexWeight_interior (rowAdd g c fc ft) b hge, vertexWeight_interior g b hge]
  have hph : (rowAdd g c fc ft).phase (interiorIndex (rowAdd g c fc ft) ft hge)
      = if g.adj fc ft = true then g.phase (interiorIndex g ft hge) + Real.pi
        else g.phase (interiorIndex g ft hge) := by
    show (if n + n + (ft.val - (n + n)) = ft.val ∧ g.adj fc ft = true
      then g.phase (interiorIndex g ft hge) + Real.pi else g.phase (interiorIndex g ft hge)) = _
    by_cases ha : g.adj fc ft = true
    · rw [ite_eq_left ⟨by omega, ha⟩, ite_eq_left ha]
    · rw [ite_eq_right (fun h => ha h.2), ite_eq_right ha]
  rw [hph]
  by_cases ha : g.adj fc ft = true
  · rw [ite_eq_left ha, ite_eq_left ha]
    by_cases hb : b ft = 1
    · rw [ite_eq_left hb, ite_eq_left hb, hb, Fin.val_one, pow_one, Complex.ofReal_add, mul_add,
        Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      ring
    · rw [ite_eq_right hb, ite_eq_right hb, fin_two_eq_zero_of_ne_one _ hb, Fin.val_zero, pow_zero, one_mul]
  · rw [ite_eq_right ha, ite_eq_right ha, one_mul]

/-- The remainder at `ft` is unchanged by the row operation. -/
lemma restAt_rowAdd_ft (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    restAt (rowAdd g c fc ft) ft b = restAt g ft b := by
  unfold restAt
  refine congrArg₂ (· * ·) ?_ ?_
  · exact Finset.prod_congr rfl fun v hv =>
      vertexWeight_rowAdd_of_ne g c fc ft b v (Finset.ne_of_mem_erase hv)
  · exact edgeProdOff_congr_adj (rowAddAdj g c fc ft) (adjOf g) ft b
      fun i j hi hj => rowAddAdj_of_ne g c fc ft i j hi hj

/-- The weight of an assignment in `rowAdd g c fc ft`, over the vertex type of `g`. -/
noncomputable def rowAddW (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  assignWeight (rowAdd g c fc ft) b

lemma rowAddW_split_ft (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    rowAddW g c fc ft b
      = (vertexWeight (rowAdd g c fc ft) b ft * edgeProdAt (rowAddAdj g c fc ft) ft b) *
        restAt g ft b := by
  rw [← restAt_rowAdd_ft g c fc ft b]
  exact assignWeight_split_at (rowAdd g c fc ft) ft b

/-- The edges at `ft` after the row operation: each toggled vertex contributes
    a sign, at the constant `rowAddRatio`. -/
lemma edgeProdAt_rowAddAdj_ft (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    edgeProdAt (rowAddAdj g c fc ft) ft b
      = (rowAddRatio g c fc ft *
          ∏ z : Fin g.totalVertices, if rowAddToggled g c fc ft z then
            ((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix (b ft) (b z) else 1) *
        edgeProdAt (adjOf g) ft b := by
  rw [edgeProdAt, edgeProdAt, rowAddRatio, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [rowAddAdj_ft, adjOf_apply]
  by_cases hz : rowAddToggled g c fc ft z
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz]
    by_cases ha : g.adj ft z = true
    · rw [ite_eq_left ha, ite_eq_left ha, ha, Bool.not_true, ite_eq_right Bool.false_ne_true]
      linear_combination (-(hadamardMatrix (b ft) (b z) * hadamardMatrix (b ft) (b z)))
        * sqrt_two_mul_self - 2 * hadamardMatrix_mul_self (b ft) (b z)
    · have ha' : g.adj ft z = false := by simpa using ha
      rw [ite_eq_right ha, ite_eq_right ha, ha', Bool.not_false, ite_eq_left rfl, mul_one, ← mul_assoc,
        inv_mul_cancel₀ sqrt_two_ne_zero', one_mul]
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz, one_mul, one_mul]

/-- **The weight after the row operation.** -/
lemma rowAddW_eq (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (hft : g.isInterior ft) (b : Fin g.totalVertices → Fin 2) :
    rowAddW g c fc ft b
      = ((if g.adj fc ft = true then (-1 : ℂ) ^ (b ft).val else 1) *
          (rowAddRatio g c fc ft *
            ∏ z : Fin g.totalVertices, if rowAddToggled g c fc ft z then
              ((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix (b ft) (b z) else 1)) *
        assignWeight g b := by
  rw [rowAddW_split_ft, vertexWeight_rowAdd_ft g c fc ft hft b, edgeProdAt_rowAddAdj_ft,
    assignWeight_split_at g ft b]
  ring

/-! ## The row operation at the output of `t` -/

/-- After the row operation, the output of `t` is still joined to `ft` alone. -/
lemma rowAddAdj_outV_t (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) (z : Fin g.totalVertices) :
    rowAddAdj g c fc ft (outV g t) z = true ↔ z = ft := by
  have hot : outV g t ≠ ft := outV_ne_of_isInterior g t ft hft
  have hoc : outV g t ≠ outV g c := fun h => hct (outV_injective g h).symm
  by_cases hz : z = ft
  · rw [hz]
    have hfo : g.adj fc (outV g t) = false := by
      rw [g.adj_symm]
      exact Bool.eq_false_iff.mpr (fun h => hne ((houtt fc).1 h))
    rw [rowAddAdj, ite_eq_right hot, ite_eq_right (fun h => hot h.1), ite_eq_left ⟨rfl, hoc, hot⟩,
      (houtt ft).2 rfl, hfo]
    simp
  · rw [rowAddAdj]
    by_cases hz' : outV g t = z
    · rw [ite_eq_left hz']
      exact iff_of_false Bool.false_ne_true hz
    · rw [ite_eq_right hz', ite_eq_right (fun h => hot h.1), ite_eq_right (fun h => hz h.1)]
      exact houtt z

lemma edgeProdAt_rowAddAdj_outV_t (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) (b : Fin g.totalVertices → Fin 2) :
    edgeProdAt (rowAddAdj g c fc ft) (outV g t) b = hadamardMatrix (b (outV g t)) (b ft) := by
  rw [edgeProdAt, Finset.prod_congr rfl (fun z _ =>
    if_congr (rowAddAdj_outV_t g c t hct fc ft hft hne houtt z) rfl rfl), Fintype.prod_ite_eq']

/-- Adding `y` to the bit pinned at the output of `t` multiplies the weight after
    the row operation by `√2 · H(y, b ft)`. -/
lemma rowAddW_update_outV (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) (b : Fin g.totalVertices → Fin 2)
    (x y : Fin 2) :
    rowAddW g c fc ft (Function.update b (outV g t) (y + x))
      = (((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix y (b ft)) *
        rowAddW g c fc ft (Function.update b (outV g t) x) := by
  have hot : outV g t ≠ ft := outV_ne_of_isInterior g t ft hft
  have key : ∀ w : Fin 2, rowAddW g c fc ft (Function.update b (outV g t) w)
      = hadamardMatrix w (b ft) * restAt (rowAdd g c fc ft) (outV g t) b := by
    intro w
    calc rowAddW g c fc ft (Function.update b (outV g t) w)
        = (vertexWeight (rowAdd g c fc ft) (Function.update b (outV g t) w) (outV g t)
            * edgeProdAt (rowAddAdj g c fc ft) (outV g t) (Function.update b (outV g t) w))
          * restAt (rowAdd g c fc ft) (outV g t) (Function.update b (outV g t) w) :=
          assignWeight_split_at (rowAdd g c fc ft) (outV g t) _
      _ = hadamardMatrix w (b ft) * restAt (rowAdd g c fc ft) (outV g t) b := by
          rw [vertexWeight_boundary (rowAdd g c fc ft) _
              (show ¬ (rowAdd g c fc ft).isInterior (outV g t) from not_isInterior_outV g t),
            one_mul, edgeProdAt_rowAddAdj_outV_t g c t hct fc ft hft hne houtt,
            Function.update_self, Function.update_of_ne hot.symm, restAt_update]
  rw [key, key, hadamard_add_left]
  ring

/-! ## Adding the bit of `ft` to the bit of `fc` -/

/-- Adding the bit of `ft` to the bit of `fc`, as an involution on assignments. -/
def condFlip (g : ZXGraph n n) (fc ft : Fin g.totalVertices) (hne : fc ≠ ft) :
    (Fin g.totalVertices → Fin 2) ≃ (Fin g.totalVertices → Fin 2) where
  toFun b := Function.update b fc (b fc + b ft)
  invFun b := Function.update b fc (b fc + b ft)
  left_inv b := by
    simp only [Function.update_self, Function.update_of_ne hne.symm, Function.update_idem,
      fin_two_add_add_self, Function.update_eq_self]
  right_inv b := by
    simp only [Function.update_self, Function.update_of_ne hne.symm, Function.update_idem,
      fin_two_add_add_self, Function.update_eq_self]

lemma condFlip_apply (g : ZXGraph n n) (fc ft : Fin g.totalVertices) (hne : fc ≠ ft)
    (b : Fin g.totalVertices → Fin 2) :
    condFlip g fc ft hne b = Function.update b fc (b fc + b ft) := rfl

/-- With `fc` at phase `0`, adding the bit of `ft` to its bit multiplies the
    weight by a sign over the neighbours of `fc`. -/
lemma assignWeight_condFlip (g : ZXGraph n n) (fc ft : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hphc : g.phase (interiorIndex g fc hfc) = 0)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight g (Function.update b fc (b fc + b ft))
      = (∏ z : Fin g.totalVertices, if g.adj fc z = true then
          ((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix (b ft) (b z) else 1) *
        assignWeight g b := by
  rw [assignWeight_split_at g fc (Function.update b fc (b fc + b ft)),
    assignWeight_split_at g fc b, vertexWeight_phase_zero g fc hfc hphc,
    vertexWeight_phase_zero g fc hfc hphc, restAt_update, one_mul, one_mul, ← mul_assoc]
  congr 1
  rw [edgeProdAt, edgeProdAt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  rw [adjOf_apply]
  by_cases ha : g.adj fc z = true
  · have hz : z ≠ fc := fun h => by
      rw [h, g.adj_irrefl] at ha
      exact Bool.false_ne_true ha
    rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left ha, Function.update_self, Function.update_of_ne hz,
      hadamard_add_left]
    ring
  · rw [ite_eq_right ha, ite_eq_right ha, ite_eq_right ha, one_mul]

/-- The neighbours of `fc`: the output of `c`, `ft` when joined, and the
    toggled vertices. -/
lemma prod_nbr_fc_split (g : ZXGraph n n) (c : Fin n) (fc ft : Fin g.totalVertices)
    (hft : g.isInterior ft) (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (f : Fin g.totalVertices → ℂ) :
    (∏ z : Fin g.totalVertices, if g.adj fc z = true then f z else 1)
      = f (outV g c) * ((if g.adj fc ft = true then f ft else 1) *
          ∏ z : Fin g.totalVertices, if rowAddToggled g c fc ft z then f z else 1) := by
  have hoc : g.adj fc (outV g c) = true := by
    rw [g.adj_symm]
    exact (houtc fc).2 rfl
  have hof : outV g c ≠ ft := outV_ne_of_isInterior g c ft hft
  have hpt : ∀ z : Fin g.totalVertices, (if g.adj fc z = true then f z else 1)
      = (if z = outV g c then f z else 1) *
        ((if z = ft ∧ g.adj fc ft = true then f z else 1) *
          (if rowAddToggled g c fc ft z then f z else 1)) := by
    intro z
    by_cases ho : z = outV g c
    · rw [ho, ite_eq_left hoc, ite_eq_left rfl,
        ite_eq_right (show ¬ (outV g c = ft ∧ g.adj fc ft = true) from fun h => hof h.1),
        ite_eq_right (show ¬ rowAddToggled g c fc ft (outV g c) from fun h => h.2.1 rfl),
        mul_one, mul_one]
    · rw [ite_eq_right ho]
      by_cases hz : z = ft
      · rw [hz, ite_eq_right (show ¬ rowAddToggled g c fc ft ft from fun h => h.2.2 rfl), mul_one,
          one_mul]
        by_cases ha : g.adj fc ft = true
        · rw [ite_eq_left ha, ite_eq_left ⟨rfl, ha⟩]
        · rw [ite_eq_right ha, ite_eq_right (show ¬ (ft = ft ∧ g.adj fc ft = true) from fun h => ha h.2)]
      · rw [ite_eq_right (show ¬ (z = ft ∧ g.adj fc ft = true) from fun h => hz h.1), one_mul, one_mul]
        by_cases ha : g.adj fc z = true
        · rw [ite_eq_left ha, ite_eq_left ⟨ha, ho, hz⟩]
        · rw [ite_eq_right ha, ite_eq_right (show ¬ rowAddToggled g c fc ft z from fun h => ha h.1)]
  rw [Finset.prod_congr rfl (fun z _ => hpt z), Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Fintype.prod_ite_eq', prod_ite_and_const]

/-- **The pointwise identity.** Re-pinning the output of `t` by the bit of the
    output of `c` in `rowAdd` is, up to `rowAddRatio`, adding the bit of `ft`
    to the bit of `fc` in `g`. -/
lemma rowAddW_update_eq (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (hphc : g.phase (interiorIndex g fc hfc) = 0)
    (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) (b : Fin g.totalVertices → Fin 2) :
    rowAddW g c fc ft (Function.update b (outV g t) (b (outV g c) + b (outV g t)))
      = rowAddRatio g c fc ft * assignWeight g (Function.update b fc (b fc + b ft)) := by
  rw [rowAddW_update_outV g c t hct fc ft hft hne houtt b (b (outV g t)) (b (outV g c)),
    Function.update_eq_self, rowAddW_eq g c fc ft hft b, assignWeight_condFlip g fc ft hfc hphc b,
    prod_nbr_fc_split g c fc ft hft houtc
      (fun z => ((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix (b ft) (b z)),
    hadamardMatrix_symm (b (outV g c)) (b ft)]
  have hρ : (if g.adj fc ft = true then (-1 : ℂ) ^ (b ft).val else 1)
      = (if g.adj fc ft = true then ((Real.sqrt 2 : ℝ) : ℂ) * hadamardMatrix (b ft) (b ft)
        else 1) := by
    by_cases ha : g.adj fc ft = true
    · rw [ite_eq_left ha, ite_eq_left ha, sqrt_two_mul_hadamard_self]
    · rw [ite_eq_right ha, ite_eq_right ha]
  rw [hρ]
  ring

/-! ## The entries -/

/-- **The entries of `rowAdd`, with the output of `t` re-pinned.** The row index
    has its bit at wire `t` replaced by the sum of the bits at wires `c` and
    `t`. -/
lemma graphDenote_rowAdd_setBit (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (hphc : g.phase (interiorIndex g fc hfc) = 0)
    (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) (i j : Fin (2 ^ n)) :
    graphDenote (rowAdd g c fc ft)
        (setBit n i ⟨inVtx t, inVtx_lt t⟩ (bitOf i.val (inVtx c) + bitOf i.val (inVtx t))) j
      = rowAddRatio g c fc ft * graphDenote g i j := by
  show (∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g (setBit n i ⟨inVtx t, inVtx_lt t⟩
          (bitOf i.val (inVtx c) + bitOf i.val (inVtx t))) j b then (1 : ℂ) else 0) *
        rowAddW g c fc ft b) = _
  rw [sum_compatible_setBit_out g t i j _ (rowAddW g c fc ft), graphDenote, Matrix.of_apply,
    Finset.mul_sum]
  have hre : (∑ b : Fin g.totalVertices → Fin 2, rowAddRatio g c fc ft *
        ((if compatible g i j (condFlip g fc ft hne b) then (1 : ℂ) else 0) *
          assignWeight g (condFlip g fc ft hne b)))
      = ∑ b : Fin g.totalVertices → Fin 2, rowAddRatio g c fc ft *
          ((if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b) :=
    Equiv.sum_comp (condFlip g fc ft hne) (fun b => rowAddRatio g c fc ft *
      ((if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b))
  rw [← hre]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcf : compatible g i j (condFlip g fc ft hne b) ↔ compatible g i j b :=
    compatible_update g fc hfc i j b _
  by_cases hc : compatible g i j b
  · rw [ite_eq_left hc, ite_eq_left (hcf.2 hc), ← compatible_outV g c i j b hc,
      ← compatible_outV g t i j b hc, condFlip_apply,
      rowAddW_update_eq g c t hct fc ft hfc hft hne hphc houtc houtt b]
    ring
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcf.1 h))]
    ring

open CatCrypt.Quantum.Programs.Qubit in
/-- The `CNOT` row: the only column reached from `(a, b)` is `(a, a + b)`. -/
lemma sum_cnot_mul (a b : Fin 2) (F : Fin 2 → Fin 2 → ℂ) :
    (∑ x : Fin 2, ∑ y : Fin 2,
        cnot ⟨a.val * 2 + b.val, by omega⟩ ⟨x.val * 2 + y.val, by omega⟩ * F x y)
      = F a (a + b) := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, cnot, Matrix.of_apply]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- **The row operation is `CNOT` on its two wires.** `fc`, `ft` are the frontier
    spiders of wires `c`, `t`, each the only neighbour of its output, and `fc` is
    at phase `0`. The graph before the operation denotes `CNOT` with control `c`
    and target `t` applied to the graph after it, up to the scalar
    `rowAddScalar g c fc ft`. -/
theorem graphDenote_rowAdd (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (hphc : g.phase (interiorIndex g fc hfc) = 0)
    (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) :
    ∃ k : ℂ, k ≠ 0 ∧
      graphDenote g = k • (embedGate2 n c t cnot hct * graphDenote (rowAdd g c fc ft)) := by
  refine ⟨rowAddScalar g c fc ft, rowAddScalar_ne_zero g c fc ft, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Builder.embedGate2_mul_apply, sum_cnot_mul,
    setBit_bitOf n i ⟨inVtx c, inVtx_lt c⟩,
    graphDenote_rowAdd_setBit g c t hct fc ft hfc hft hne hphc houtc houtt i j,
    ← mul_assoc, rowAddScalar_mul_ratio, one_mul]

end CatCrypt.Quantum.ZXGraph
