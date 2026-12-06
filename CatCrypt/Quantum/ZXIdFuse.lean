/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXIsolated

/-!
# Identity removal with spider fusion

Local complementation fires at a `±π/2` vertex and the pivot at an edge between
two phase-`0` vertices. A chain `v(α) — v(0) — v(β)` has neither, so a circuit's
graph is a fixpoint of both whenever a non-Clifford phase sits between the
zeros. That is measured: the reduction leaves `T;T†` alone, and it leaves the
T-count of every arithmetic circuit where it found it.

The rule those two are missing is the one Duncan–Kissinger–Perdrix–van de
Wetering assume `to_graph_like` has already applied: a phase-`0` vertex of
degree two is an identity, and removing it fuses its two neighbours.

`Σ_{x_u} (-1)^{x_u (x_a + x_b)} = 2 · [x_a = x_b]` is the whole content. Summing
the removed vertex out forces its neighbours to agree, and the diagram with them
identified is the diagram with `a` carrying `φa + φb`, an edge to
`N(a) Δ N(b)`, and `π` more phase when `a` and `b` were adjacent — the doubled
edge `(-1)^{y·y}` that identification creates.

Vertices are isolated rather than deleted, as every other rewrite here does, so
the index type never changes.

## Main definitions

* `IsIdFuseSite` — a phase-`0` interior vertex of degree exactly two.
* `idFuse` — the rewrite.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-! ## The site -/

/-- The vertices adjacent to `v`. -/
def nbrsOf (g : ZXGraph m n) (v : Fin g.totalVertices) : Finset (Fin g.totalVertices) :=
  Finset.univ.filter (fun w => g.adj v w = true)

@[simp] lemma mem_nbrsOf (g : ZXGraph m n) (v w : Fin g.totalVertices) :
    w ∈ nbrsOf g v ↔ g.adj v w = true := by
  rw [nbrsOf, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A vertex the identity rule applies at: interior, phase `0`, and adjacent to
    exactly the two vertices `a` and `b`. -/
structure IsIdFuseSite (g : ZXGraph m n) (u a b : Fin g.totalVertices) : Prop where
  /-- The removed vertex is interior. -/
  interior : g.isInterior u
  /-- Its phase is `0`. -/
  phase_zero : g.phase (interiorIndex g u interior) = 0
  /-- Its neighbours are exactly `a` and `b`. -/
  nbrs : nbrsOf g u = {a, b}
  /-- Which are distinct. -/
  ne : a ≠ b

/-! ## The rewrite -/

/-- The phase `a` carries after the fusion: the two phases added, and `π` more
    when `a` and `b` were adjacent, which the identification turns into a
    self-loop `(-1)^{y · y}`. -/
noncomputable def fusedPhase (g : ZXGraph m n) (u a b : Fin g.totalVertices)
    (hu : g.isInterior u) (ha : g.isInterior a) (hb : g.isInterior b) : ℝ :=
  let _ := hu
  g.phase (interiorIndex g a ha) + g.phase (interiorIndex g b hb)
    + (if g.adj a b then Real.pi else 0)
/-- The adjacency after the fusion: `u` and `b` isolated, `a` joined to the
    symmetric difference of the two neighbourhoods, everything else unchanged.
    The `i = j` case is folded into the first test, so irreflexivity is
    immediate and the two branches below never overlap. -/
def fusedAdj (g : ZXGraph m n) (u a b : Fin g.totalVertices) :
    Fin g.totalVertices → Fin g.totalVertices → Bool :=
  fun i j =>
    if i = u ∨ j = u ∨ i = b ∨ j = b ∨ i = j then false
    else if i = a then xor (g.adj a j) (g.adj b j)
    else if j = a then xor (g.adj a i) (g.adj b i)
    else g.adj i j

lemma fusedAdj_symm (g : ZXGraph m n) (u a b : Fin g.totalVertices) (i j) :
    fusedAdj g u a b i j = fusedAdj g u a b j i := by
  simp only [fusedAdj]
  by_cases h1 : i = u ∨ j = u ∨ i = b ∨ j = b ∨ i = j
  · rw [ite_eq_left h1, ite_eq_left (by tauto : j = u ∨ i = u ∨ j = b ∨ i = b ∨ j = i)]
  · have h2 : ¬(j = u ∨ i = u ∨ j = b ∨ i = b ∨ j = i) := by
      intro h; exact h1 (by tauto)
    have hij : i ≠ j := fun h => h1 (Or.inr (Or.inr (Or.inr (Or.inr h))))
    rw [ite_eq_right h1, ite_eq_right h2]
    by_cases hia : i = a
    · rw [ite_eq_left hia, ite_eq_right (fun h => hij (hia.trans h.symm)), ite_eq_left hia]
    · by_cases hja : j = a
      · rw [ite_eq_right hia, ite_eq_left hja, ite_eq_left hja]
      · rw [ite_eq_right hia, ite_eq_right hja, ite_eq_right hja, ite_eq_right hia, g.adj_symm]

lemma fusedAdj_irrefl (g : ZXGraph m n) (u a b : Fin g.totalVertices) (i) :
    fusedAdj g u a b i i = false := by
  simp only [fusedAdj]
  simp

/-! ## The rewrite -/

/-- **Identity removal with spider fusion.** `u` and `b` are isolated, `a`
    carries both phases, and `a`'s neighbourhood becomes the symmetric
    difference of the two. Interior indices are compared by value against the
    three vertices the rule touches. -/
noncomputable def idFuse (g : ZXGraph m n) (u a b : Fin g.totalVertices)
    (ha : g.isInterior a) (hb : g.isInterior b) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    if m + n + i.val = a.val then
      g.phase (interiorIndex g a ha) + g.phase (interiorIndex g b hb)
        + (if g.adj a b then Real.pi else 0)
    else if m + n + i.val = u.val ∨ m + n + i.val = b.val then 0
    else g.phase i
  adj := fusedAdj g u a b
  adj_symm := fusedAdj_symm g u a b
  adj_irrefl := fusedAdj_irrefl g u a b

@[simp] lemma idFuse_numInterior (g : ZXGraph m n) (u a b : Fin g.totalVertices)
    (ha : g.isInterior a) (hb : g.isInterior b) :
    (idFuse g u a b ha hb).numInterior = g.numInterior := rfl

@[simp] lemma idFuse_totalVertices (g : ZXGraph m n) (u a b : Fin g.totalVertices)
    (ha : g.isInterior a) (hb : g.isInterior b) :
    (idFuse g u a b ha hb).totalVertices = g.totalVertices := rfl

@[simp] lemma idFuse_adj (g : ZXGraph m n) (u a b : Fin g.totalVertices)
    (ha : g.isInterior a) (hb : g.isInterior b) (i j : Fin g.totalVertices) :
    (idFuse g u a b ha hb).adj i j = fusedAdj g u a b i j := rfl

/-- **The removed vertex is isolated.** -/
lemma fusedAdj_removed (g : ZXGraph m n) (u a b j : Fin g.totalVertices) :
    fusedAdj g u a b u j = false := by
  simp only [fusedAdj]; simp

/-- **And so is the fused-away neighbour.** -/
lemma fusedAdj_merged (g : ZXGraph m n) (u a b j : Fin g.totalVertices) :
    fusedAdj g u a b b j = false := by
  simp only [fusedAdj]; simp

/-- **`a` is joined to exactly the symmetric difference**, away from the three
    vertices the rule touches. -/
lemma fusedAdj_fused (g : ZXGraph m n) (u a b j : Fin g.totalVertices)
    (hju : j ≠ u) (hjb : j ≠ b) (hja : j ≠ a) (hau : a ≠ u) (hab : a ≠ b) :
    fusedAdj g u a b a j = xor (g.adj a j) (g.adj b j) := by
  simp only [fusedAdj]
  rw [ite_eq_right (by rintro (h | h | h | h | h) <;> simp_all)]
  simp

/-- **Every other pair keeps its edge.** -/
lemma fusedAdj_other (g : ZXGraph m n) (u a b i j : Fin g.totalVertices)
    (hiu : i ≠ u) (hju : j ≠ u) (hib : i ≠ b) (hjb : j ≠ b)
    (hia : i ≠ a) (hja : j ≠ a) (hij : i ≠ j) :
    fusedAdj g u a b i j = g.adj i j := by
  simp only [fusedAdj]
  rw [ite_eq_right (by rintro (h | h | h | h | h) <;> simp_all), ite_eq_right hia, ite_eq_right hja]

/-! ## The scalar the rule rests on

`u` carries phase `0`, so its own weight is `1` whatever bit it takes, and its
only contribution is the two Hadamard edges to `a` and `b`. Summing its bit out
gives `1` when `a` and `b` agree and `0` when they differ — the constraint the
fusion imposes. -/

/-- The two edges the removed vertex contributes, at a given assignment of its
    own bit and its two neighbours'. -/
noncomputable def removedEdges (x y z : Fin 2) : ℂ :=
  hadamardMatrix x y * hadamardMatrix x z

/-- **Summing the removed vertex's bit forces its neighbours to agree.**
    `Σ_x H(x,y) · H(x,z) = [y = z]`, which is `2 · (1/2)` when they agree and
    `(1/2) - (1/2)` when they do not. -/
theorem sum_removedEdges (y z : Fin 2) :
    (∑ x : Fin 2, removedEdges x y z) = if y = z then 1 else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    positivity
  fin_cases y <;> fin_cases z <;>
    simp [removedEdges, hadamardMatrix, Fin.sum_univ_two, Matrix.of_apply, one_div] <;>
    field_simp <;>
    rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 from by rw [sq]; exact hs] <;>
    ring

/-! ## Separating the removed vertex

The vertex side is the easy half: a phase-`0` interior vertex weighs `1` at
either bit, so the product over all vertices is the product over the rest. -/

/-- **The vertex product forgets the removed vertex.** -/
lemma prod_vertexWeight_erase (g : ZXGraph m n) (u : Fin g.totalVertices)
    (hu : g.isInterior u) (hph : g.phase (interiorIndex g u hu) = 0)
    (f : Fin g.totalVertices → Fin 2) :
    (∏ v, vertexWeight g f v)
      = ∏ v ∈ Finset.univ.erase u, vertexWeight g f v := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
    vertexWeight_phase_zero g u hu hph f, one_mul]


/-! ## The Hadamard-edge product

Both sides run over the same pair type with the same assignment, so the two
edge products are compared pair by pair. The ratio splits into a `b`-independent
`√2`-magnitude and a sign `(-1)^{b_i · b_j}` carried by exactly the pairs whose
edge the rewrite changed. -/

/-- `edgeFactor` of the fused graph, stated without the interiority hypotheses
    `idFuse` carries. -/
noncomputable def fusedEdgeFactor (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  if p.1.val < p.2.val ∧ fusedAdj g u a w p.1 p.2 = true then
    hadamardMatrix (b p.1) (b p.2) else 1

lemma edgeFactor_idFuse (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeFactor (idFuse g u a w ha hw) b p = fusedEdgeFactor g u a w b p := rfl

lemma fusedEdgeFactor_ne_zero (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    fusedEdgeFactor g u a w b p ≠ 0 := by
  rw [fusedEdgeFactor]
  split
  · exact hadamard_ne_zero _ _
  · exact one_ne_zero

/-- The per-pair edge ratio, well defined since `edgeFactor g ≠ 0`. -/
noncomputable def fuseRatio (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  fusedEdgeFactor g u a w b p / edgeFactor g b p

/-- The fused edge product factors as the ratio product times `g`'s. -/
lemma fusedEdgeProd (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p, fusedEdgeFactor g u a w b p)
      = (∏ p, fuseRatio g u a w b p) * (∏ p, edgeFactor g b p) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  rw [fuseRatio, div_mul_cancel₀ _ (edgeFactor_ne_zero g b p)]

/-- The `b`-independent magnitude of the per-pair ratio: `√2` on a pair the
    rewrite deletes, `1/√2` on one it creates, `1` otherwise. -/
noncomputable def fuseMag (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℂ :=
  if p.1.val < p.2.val ∧ fusedAdj g u a w p.1 p.2 = true then
    (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (1 : ℂ)
      else (↑(1 / Real.sqrt 2) : ℂ))
  else
    (if p.1.val < p.2.val ∧ g.adj p.1 p.2 = true then (↑(Real.sqrt 2) : ℂ) else 1)

/-- The per-pair sign exponent: `b_i · b_j` on a pair whose edge the rewrite
    changed, `0` elsewhere. -/
def fuseExp (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) : ℕ :=
  if (p.1.val < p.2.val ∧ fusedAdj g u a w p.1 p.2 = true) ↔
      (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) then 0
  else (b p.1).val * (b p.2).val

lemma fuseRatio_eq_mag_mul (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    fuseRatio g u a w b p = fuseMag g u a w p * (-1) ^ (fuseExp g u a w b p) := by
  rw [fuseRatio, fusedEdgeFactor, edgeFactor, fuseMag, fuseExp]
  by_cases hf : p.1.val < p.2.val ∧ fusedAdj g u a w p.1 p.2 = true <;>
    by_cases hg : p.1.val < p.2.val ∧ g.adj p.1 p.2 = true
  · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_left hg, ite_eq_left hg, ite_eq_left (by tauto),
      div_self (hadamard_ne_zero _ _)]
    ring
  · rw [ite_eq_left hf, ite_eq_left hf, ite_eq_right hg, ite_eq_right hg, ite_eq_right (by tauto), div_one,
      hadamardMatrix_apply]
  · rw [ite_eq_right hf, ite_eq_right hf, ite_eq_left hg, ite_eq_left hg, ite_eq_right (by tauto),
      one_div_hadamard]
  · rw [ite_eq_right hf, ite_eq_right hf, ite_eq_right hg, ite_eq_right hg, ite_eq_left (by tauto), div_one]
    ring

/-- The ratio product splits into the magnitude product and one sign. -/
lemma fuseRatio_prod_split (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    (∏ p, fuseRatio g u a w b p)
      = (∏ p, fuseMag g u a w p) * (-1) ^ (∑ p, fuseExp g u a w b p) := by
  rw [← Finset.prod_pow_eq_pow_sum Finset.univ (fuseExp g u a w b) (-1 : ℂ),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun p _ => fuseRatio_eq_mag_mul g u a w b p)

lemma fuseMag_ne_zero (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    fuseMag g u a w p ≠ 0 := by
  have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [fuseMag]
  split <;> split <;> simp [h2]

lemma fuseMag_prod_ne_zero (g : ZXGraph m n) (u a w : Fin g.totalVertices) :
    (∏ p, fuseMag g u a w p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => fuseMag_ne_zero g u a w p)


/-! ## Which pairs the rewrite changes

The sign a pair carries is `(-1)^{b_i · b_j}` exactly when the rewrite changes
that pair's edge. Those pairs are the two at `u` and the edges at `w`, which the
rewrite moves to `a`; the description is symmetric in `a` and `w`, which is what
makes the signs cancel in pairs. -/

/-- The rewrite changes the pair `(i, j)`'s Hadamard edge. -/
def fuseChanged (g : ZXGraph m n) (u a w i j : Fin g.totalVertices) : Prop :=
  fusedAdj g u a w i j ≠ g.adj i j

instance (g : ZXGraph m n) (u a w i j : Fin g.totalVertices) :
    Decidable (fuseChanged g u a w i j) :=
  inferInstanceAs (Decidable (_ ≠ _))

/-- The changed pairs, named: the two edges at `u`, and every edge at `w` or the
    corresponding one at `a`. Swapping `a` and `w` leaves this description
    fixed. -/
def fuseTouched (g : ZXGraph m n) (u a w i j : Fin g.totalVertices) : Prop :=
  (i = u ∧ (j = a ∨ j = w)) ∨ (j = u ∧ (i = a ∨ i = w)) ∨
    ((i = a ∨ i = w) ∧ j ≠ u ∧ j ≠ a ∧ j ≠ w ∧ g.adj w j = true) ∨
    ((j = a ∨ j = w) ∧ i ≠ u ∧ i ≠ a ∧ i ≠ w ∧ g.adj w i = true)

/-- The unordered pair `{i, j}` is `{a, w}`. -/
def fusePair {N : ℕ} (a w i j : Fin N) : Prop := (i = a ∧ j = w) ∨ (i = w ∧ j = a)

lemma fusePair_swap {N : ℕ} (a w i j : Fin N) :
    fusePair a w (Equiv.swap a w i) (Equiv.swap a w j) ↔ fusePair a w i j := by
  simp only [fusePair, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact or_comm

/-- The pair `{a, w}` changes exactly when it carried an edge: the rewrite
    removes it. -/
lemma fuseChanged_aw (g : ZXGraph m n) (u a w : Fin g.totalVertices) :
    fuseChanged g u a w a w ↔ g.adj a w = true := by
  rw [fuseChanged, fusedAdj, ite_eq_left (by tauto)]
  cases g.adj a w <;> simp

lemma fuseChanged_wa (g : ZXGraph m n) (u a w : Fin g.totalVertices) :
    fuseChanged g u a w w a ↔ g.adj a w = true := by
  rw [fuseChanged, fusedAdj, ite_eq_left (by tauto), g.adj_symm w a]
  cases g.adj a w <;> simp

lemma not_fuseTouched_aw (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) : ¬ fuseTouched g u a w a w := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, h, -⟩ | ⟨-, -, h, -, -⟩)
  · exact hau h
  · exact hwu h
  · exact h rfl
  · exact h rfl

lemma not_fuseTouched_wa (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) : ¬ fuseTouched g u a w w a := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h, -, -⟩ | ⟨-, -, -, h, -⟩)
  · exact hwu h
  · exact hau h
  · exact h rfl
  · exact h rfl

/-- **The changed pairs are exactly the named ones**, together with the pair
    `{a, w}` when its edge is present. -/
lemma fuseChanged_iff (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w)) (i j : Fin g.totalVertices) :
    fuseChanged g u a w i j ↔
      fuseTouched g u a w i j ∨ (fusePair a w i j ∧ g.adj a w = true) := by
  have hxor : ∀ x y : Bool, (xor x y ≠ x) ↔ y = true := by
    intro x y; cases x <;> cases y <;> simp
  have hua : g.adj u a = true := (hNu a).mpr (Or.inl rfl)
  have huw : g.adj u w = true := (hNu w).mpr (Or.inr rfl)
  by_cases hpair : fusePair a w i j
  · have hL : fuseChanged g u a w i j ↔ g.adj a w = true := by
      rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]; exact fuseChanged_aw g u a w
      · rw [hi, hj]; exact fuseChanged_wa g u a w
    have hR : ¬ fuseTouched g u a w i j := by
      rcases hpair with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]; exact not_fuseTouched_aw g u a w hau hwu
      · rw [hi, hj]; exact not_fuseTouched_wa g u a w hau hwu
    rw [hL]
    exact ⟨fun h => Or.inr ⟨hpair, h⟩, fun h => h.elim (fun h' => absurd h' hR) And.right⟩
  refine Iff.trans ?_ (or_iff_left (fun h => hpair h.1)).symm
  by_cases hfirst : i = u ∨ j = u ∨ i = w ∨ j = w ∨ i = j
  · have hchg : fuseChanged g u a w i j ↔ g.adj i j = true := by
      rw [fuseChanged, fusedAdj, ite_eq_left hfirst]
      cases h : g.adj i j <;> simp
    rw [hchg, fuseTouched]
    by_cases hiu : i = u
    · subst i
      rw [hNu j]
      constructor
      · exact fun h => Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨-, h | h⟩ | ⟨h | h, -, -, -, -⟩ | ⟨-, hne, -, -, -⟩)
        · exact h
        · exact absurd h.symm hau
        · exact absurd h.symm hwu
        · exact absurd h.symm hau
        · exact absurd h.symm hwu
        · exact absurd rfl hne
    · by_cases hju : j = u
      · subst j
        rw [g.adj_symm i u, hNu i]
        constructor
        · exact fun h => Or.inr (Or.inl ⟨rfl, h⟩)
        · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨-, hne, -, -, -⟩ | ⟨h | h, -, -, -, -⟩)
          · exact absurd h hiu
          · exact h
          · exact absurd rfl hne
          · exact absurd h.symm hau
          · exact absurd h.symm hwu
      · by_cases hiw : i = w
        · subst i
          constructor
          · intro h
            refine Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hju, ?_, ?_, h⟩))
            · rintro rfl; exact hpair (Or.inr ⟨rfl, rfl⟩)
            · rintro rfl; rw [g.adj_irrefl] at h; exact Bool.noConfusion h
          · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, hne, -⟩)
            · exact absurd h hwu
            · exact absurd h hju
            · exact h
            · exact absurd rfl hne
        · by_cases hjw : j = w
          · subst j
            constructor
            · intro h
              have h' : g.adj w i = true := by rw [g.adj_symm]; exact h
              refine Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hiu, ?_, hiw, h'⟩))
              rintro rfl; exact hpair (Or.inl ⟨rfl, rfl⟩)
            · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, hne, -⟩ | ⟨-, -, -, -, h⟩)
              · exact absurd h hiu
              · exact absurd h hwu
              · exact absurd rfl hne
              · rw [g.adj_symm]; exact h
          · have hij : i = j := by
              rcases hfirst with h | h | h | h | h
              · exact absurd h hiu
              · exact absurd h hju
              · exact absurd h hiw
              · exact absurd h hjw
              · exact h
            subst i
            rw [g.adj_irrefl]
            constructor
            · intro h; exact Bool.noConfusion h
            · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -, hna, hnw, -⟩ | ⟨h | h, -, hna, hnw, -⟩)
              · exact absurd h hju
              · exact absurd h hju
              · exact absurd h hna
              · exact absurd h hnw
              · exact absurd h hna
              · exact absurd h hnw
  · push Not at hfirst
    obtain ⟨hiu, hju, hiw, hjw, hij⟩ := hfirst
    rw [fuseChanged, fusedAdj, ite_eq_right (by tauto), fuseTouched]
    by_cases hia : i = a
    · subst i
      rw [ite_eq_left rfl, hxor]
      constructor
      · exact fun h =>
          Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hju, fun hj => hij hj.symm, hjw, h⟩))
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, hne, -, -⟩)
        · exact absurd h hiu
        · exact absurd h hju
        · exact h
        · exact absurd rfl hne
    · rw [ite_eq_right hia]
      by_cases hja : j = a
      · subst j
        rw [ite_eq_left rfl, g.adj_symm i a, hxor]
        constructor
        · exact fun h => Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hiu, hia, hiw, h⟩))
        · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -, -, -, -⟩ | ⟨-, -, -, -, h⟩)
          · exact absurd h hiu
          · exact absurd h hju
          · exact absurd h hia
          · exact absurd h hiw
          · exact h
      · rw [ite_eq_right hja]
        constructor
        · intro h; exact absurd rfl h
        · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h | h, -, -, -, -⟩ | ⟨h | h, -, -, -, -⟩)
          · exact absurd h hiu
          · exact absurd h hju
          · exact absurd h hia
          · exact absurd h hiw
          · exact absurd h hja
          · exact absurd h hjw

/-! ## The signs cancel in pairs

Swapping `a` and `w` fixes the set of changed pairs, and — once the removed
vertex's bit has forced `b w = b a` — fixes the assignment too. So the changed
pairs come in couples carrying the same sign, and their product is `1`, except
for the one pair the swap fixes: `{a, w}` itself, which carries `(-1)^{b a}`
when its edge is present. -/

lemma fuseChanged_symm (g : ZXGraph m n) (u a w i j : Fin g.totalVertices) :
    fuseChanged g u a w i j ↔ fuseChanged g u a w j i := by
  rw [fuseChanged, fuseChanged, fusedAdj_symm g u a w i j, g.adj_symm i j]

/-- Swapping `a` and `w` fixes the changed pairs. -/
lemma fuseTouched_swap (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) (i j : Fin g.totalVertices) :
    fuseTouched g u a w (Equiv.swap a w i) (Equiv.swap a w j)
      ↔ fuseTouched g u a w i j := by
  have hea : ∀ x : Fin g.totalVertices, Equiv.swap a w x = a ↔ x = w := by
    intro x
    rw [Equiv.apply_eq_iff_eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_left]
  have hew : ∀ x : Fin g.totalVertices, Equiv.swap a w x = w ↔ x = a := by
    intro x
    rw [Equiv.apply_eq_iff_eq_symm_apply, Equiv.symm_swap, Equiv.swap_apply_right]
  have hu : ∀ x : Fin g.totalVertices, Equiv.swap a w x = u ↔ x = u := by
    intro x
    rw [Equiv.apply_eq_iff_eq_symm_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (fun h => hau h.symm) (fun h => hwu h.symm)]
  simp only [fuseTouched, hu, hea, hew, ne_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · rw [Equiv.swap_apply_of_ne_of_ne h4 h3] at h5
      exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2, h4, h3, h5⟩))
    · rw [Equiv.swap_apply_of_ne_of_ne h4 h3] at h5
      exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2, h4, h3, h5⟩))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨h1.symm, h2, h4, h3, ?_⟩))
      rwa [Equiv.swap_apply_of_ne_of_ne h3 h4]
    · refine Or.inr (Or.inr (Or.inr ⟨h1.symm, h2, h4, h3, ?_⟩))
      rwa [Equiv.swap_apply_of_ne_of_ne h3 h4]

lemma fuseChanged_swap (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w)) (i j : Fin g.totalVertices) :
    fuseChanged g u a w (Equiv.swap a w i) (Equiv.swap a w j)
      ↔ fuseChanged g u a w i j := by
  rw [fuseChanged_iff g u a w hau hwu haw hNu, fuseChanged_iff g u a w hau hwu haw hNu,
    fuseTouched_swap g u a w hau hwu, fusePair_swap]

/-- A pair with neither endpoint at `a` or `w` is unchanged. -/
lemma not_fuseChanged_of_ne (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w)) {i j : Fin g.totalVertices}
    (hia : i ≠ a) (hiw : i ≠ w) (hja : j ≠ a) (hjw : j ≠ w) :
    ¬ fuseChanged g u a w i j := by
  rw [fuseChanged_iff g u a w hau hwu haw hNu]
  rintro ((⟨-, h | h⟩ | ⟨-, h | h⟩ | ⟨h | h, -, -, -, -⟩ | ⟨h | h, -, -, -, -⟩)
    | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩)
  · exact hja h
  · exact hjw h
  · exact hia h
  · exact hiw h
  · exact hia h
  · exact hiw h
  · exact hja h
  · exact hjw h
  · exact hia h
  · exact hiw h

/-- The canonical ordering of an unordered pair. -/
def ordPair {N : ℕ} (x y : Fin N) : Fin N × Fin N :=
  if x.val < y.val then (x, y) else (y, x)

lemma ordPair_lt {N : ℕ} {x y : Fin N} (h : x ≠ y) :
    (ordPair x y).1.val < (ordPair x y).2.val := by
  have hne : y.val ≠ x.val := fun hh => h (Fin.ext hh).symm
  by_cases hlt : x.val < y.val
  · rw [ordPair, ite_eq_left hlt]; exact hlt
  · rw [ordPair, ite_eq_right hlt]; show y.val < x.val; omega

lemma ordPair_of_lt {N : ℕ} {x y : Fin N} (h : x.val < y.val) : ordPair x y = (x, y) :=
  ite_eq_left h

lemma ordPair_of_gt {N : ℕ} {x y : Fin N} (h : y.val < x.val) : ordPair x y = (y, x) :=
  ite_eq_right (by omega)


/-- The involution on pairs: swap `a` and `w`, then reorder. -/
def fuseSwapPair (g : ZXGraph m n) (a w : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    Fin g.totalVertices × Fin g.totalVertices :=
  ordPair (Equiv.swap a w p.1) (Equiv.swap a w p.2)

lemma fuseExp_eq (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    fuseExp g u a w b p =
      if p.1.val < p.2.val ∧ fuseChanged g u a w p.1 p.2 then
        (b p.1).val * (b p.2).val else 0 := by
  have hcdef : fuseChanged g u a w p.1 p.2
      ↔ fusedAdj g u a w p.1 p.2 ≠ g.adj p.1 p.2 := Iff.rfl
  rw [fuseExp]
  by_cases hlt : p.1.val < p.2.val
  · by_cases hc : fusedAdj g u a w p.1 p.2 = g.adj p.1 p.2
    · rw [ite_eq_left (by rw [hc]), ite_eq_right (fun h => (hcdef.mp h.2) hc)]
    · refine (ite_eq_right ?_).trans (ite_eq_left ⟨hlt, hcdef.mpr hc⟩).symm
      intro h
      apply hc
      cases hf : fusedAdj g u a w p.1 p.2 <;> cases hg : g.adj p.1 p.2 <;> simp_all
  · rw [ite_eq_left (by constructor <;> rintro ⟨h, -⟩ <;> exact absurd h hlt),
      ite_eq_right (fun h => hlt h.1)]

lemma fuseExp_ordPair (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) {x y : Fin g.totalVertices} (hxy : x ≠ y) :
    fuseExp g u a w b (ordPair x y)
      = if fuseChanged g u a w x y then (b x).val * (b y).val else 0 := by
  by_cases hlt : x.val < y.val
  · rw [ordPair_of_lt hlt, fuseExp_eq]
    by_cases hc : fuseChanged g u a w x y
    · rw [ite_eq_left (show x.val < y.val ∧ fuseChanged g u a w x y from ⟨hlt, hc⟩), ite_eq_left hc]
    · rw [ite_eq_right (fun h : x.val < y.val ∧ _ => hc h.2), ite_eq_right hc]
  · have hgt : y.val < x.val := by
      have hne : y.val ≠ x.val := fun hh => hxy (Fin.ext hh).symm
      omega
    rw [ordPair_of_gt hgt, fuseExp_eq]
    by_cases hc : fuseChanged g u a w x y
    · have hc' : fuseChanged g u a w y x := (fuseChanged_symm g u a w x y).mp hc
      rw [ite_eq_left (show y.val < x.val ∧ fuseChanged g u a w y x from ⟨hgt, hc'⟩), ite_eq_left hc,
        Nat.mul_comm]
    · have hc' : ¬ fuseChanged g u a w y x :=
        fun h => hc ((fuseChanged_symm g u a w y x).mp h)
      rw [ite_eq_right (fun h : y.val < x.val ∧ _ => hc' h.2), ite_eq_right hc]

/-- The sign the edge `a—w` contributes when present: `(-1)^{b a}`, the
    self-loop the identification of `a` and `w` makes of it; `1` when absent. -/
noncomputable def fuseAdjSign (g : ZXGraph m n) (a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  if g.adj a w = true then (-1) ^ (b a).val else 1

lemma fuseAdjSign_mul_self (g : ZXGraph m n) (a w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) :
    fuseAdjSign g a w b * fuseAdjSign g a w b = 1 := by
  rw [fuseAdjSign]
  split
  · rw [← pow_add, ← two_mul, pow_mul]; simp
  · exact one_mul 1

lemma fin_two_val_mul_self (x : Fin 2) : x.val * x.val = x.val := by revert x; decide

/-- Swapping `a` and `w` fixes the pair `{a, w}`. -/
lemma fuseSwapPair_ordPair (g : ZXGraph m n) (a w : Fin g.totalVertices) (haw : a ≠ w) :
    fuseSwapPair g a w (ordPair a w) = ordPair a w := by
  rw [fuseSwapPair]
  by_cases hlt : a.val < w.val
  · rw [ordPair_of_lt hlt]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ordPair_of_gt hlt
  · have hgt : w.val < a.val := by
      have hne : a.val ≠ w.val := fun h => haw (Fin.ext h)
      omega
    rw [ordPair_of_gt hgt]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact ordPair_of_gt hgt

/-- **The signs cancel**, up to the pair `{a, w}`. Once the removed vertex's
    bit has forced `b w = b a`, swapping `a` and `w` pairs each changed edge
    with one carrying the same sign; the pairs it fixes are unchanged edges,
    and `{a, w}`, whose edge, when present, carries `(-1)^{b a}`. -/
theorem prod_fuseSign (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w))
    (b : Fin g.totalVertices → Fin 2) (hb : b w = b a) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        ((-1 : ℂ) ^ fuseExp g u a w b p)) = fuseAdjSign g a w b := by
  classical
  have hbswap : ∀ x : Fin g.totalVertices, b (Equiv.swap a w x) = b x := by
    intro x
    by_cases h1 : x = a
    · subst h1; rw [Equiv.swap_apply_left]; exact hb
    · by_cases h2 : x = w
      · subst h2; rw [Equiv.swap_apply_right]; exact hb.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hmoved : ∀ x : Fin g.totalVertices, Equiv.swap a w x ≠ x → x = a ∨ x = w := by
    intro x hx
    by_contra h
    push Not at h
    exact hx (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  have hfixed : ∀ x : Fin g.totalVertices, Equiv.swap a w x = x → x ≠ a ∧ x ≠ w := by
    intro x hx
    constructor
    · rintro rfl; rw [Equiv.swap_apply_left] at hx; exact haw hx.symm
    · rintro rfl; rw [Equiv.swap_apply_right] at hx; exact haw hx
  set s : Finset (Fin g.totalVertices × Fin g.totalVertices) :=
    Finset.univ.filter (fun p => p.1.val < p.2.val) with hs
  have hmem : ∀ p : Fin g.totalVertices × Fin g.totalVertices,
      p ∈ s ↔ p.1.val < p.2.val := by
    intro p; rw [hs, Finset.mem_filter]; simp
  have hoff : ∀ p ∈ (Finset.univ : Finset (Fin g.totalVertices × Fin g.totalVertices)),
      p ∉ s → ((-1 : ℂ) ^ fuseExp g u a w b p) = 1 := by
    intro p _ hp
    have hz : fuseExp g u a w b p = 0 := by
      rw [fuseExp_eq, ite_eq_right (fun h => hp ((hmem p).mpr h.1))]
    rw [hz, pow_zero]
  have hpne : ∀ p ∈ s, p.1 ≠ p.2 := by
    intro p hp h
    have := (hmem p).mp hp
    rw [h] at this
    omega
  have hsne : ∀ p ∈ s, Equiv.swap a w p.1 ≠ Equiv.swap a w p.2 := by
    intro p hp h
    exact hpne p hp ((Equiv.swap a w).injective h)
  have hexp : ∀ p ∈ s, fuseExp g u a w b (fuseSwapPair g a w p) = fuseExp g u a w b p := by
    intro p hp
    have hlt := (hmem p).mp hp
    rw [fuseSwapPair, fuseExp_ordPair g u a w b (hsne p hp), fuseExp_eq, hbswap, hbswap]
    by_cases hc : fuseChanged g u a w p.1 p.2
    · rw [ite_eq_left ((fuseChanged_swap g u a w hau hwu haw hNu p.1 p.2).mpr hc),
        ite_eq_left ⟨hlt, hc⟩]
    · rw [ite_eq_right (fun h =>
        hc ((fuseChanged_swap g u a w hau hwu haw hNu p.1 p.2).mp h)),
        ite_eq_right (fun h => hc h.2)]
  have hinv : ∀ p ∈ s, fuseSwapPair g a w (fuseSwapPair g a w p) = p := by
    intro p hp
    have hlt := (hmem p).mp hp
    rw [fuseSwapPair, fuseSwapPair]
    by_cases hd : (Equiv.swap a w p.1).val < (Equiv.swap a w p.2).val
    · rw [ordPair_of_lt hd]
      simp only [Equiv.swap_apply_self]
      exact ordPair_of_lt hlt
    · have hd' : (Equiv.swap a w p.2).val < (Equiv.swap a w p.1).val := by
        have hne := hsne p hp
        have hv : (Equiv.swap a w p.1).val ≠ (Equiv.swap a w p.2).val :=
          fun hh => hne (Fin.ext hh)
        omega
      rw [ordPair_of_gt hd']
      simp only [Equiv.swap_apply_self]
      exact ordPair_of_gt hlt
  have hqs : ordPair a w ∈ s := (hmem _).mpr (ordPair_lt haw)
  have hqval : (-1 : ℂ) ^ fuseExp g u a w b (ordPair a w) = fuseAdjSign g a w b := by
    rw [fuseExp_ordPair g u a w b haw, fuseAdjSign, hb, fin_two_val_mul_self]
    by_cases hadj : g.adj a w = true
    · rw [ite_eq_left ((fuseChanged_aw g u a w).mpr hadj), ite_eq_left hadj]
    · rw [ite_eq_right (fun h => hadj ((fuseChanged_aw g u a w).mp h)), ite_eq_right hadj, pow_zero]
  have herase : (∏ p ∈ s.erase (ordPair a w), (-1 : ℂ) ^ fuseExp g u a w b p) = 1 := by
    refine Finset.prod_involution (fun p _ => fuseSwapPair g a w p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [hexp p (Finset.mem_of_mem_erase hp), ← pow_add, ← two_mul, pow_mul]
      simp
    · intro p hp hf heq
      apply hf
      obtain ⟨hpq, hps⟩ := Finset.mem_erase.mp hp
      have hlt := (hmem p).mp hps
      have hnc : ¬ fuseChanged g u a w p.1 p.2 := by
        rw [fuseSwapPair] at heq
        by_cases hd : (Equiv.swap a w p.1).val < (Equiv.swap a w p.2).val
        · rw [ordPair_of_lt hd] at heq
          have e1 : Equiv.swap a w p.1 = p.1 := congrArg Prod.fst heq
          have e2 : Equiv.swap a w p.2 = p.2 := congrArg Prod.snd heq
          obtain ⟨h1a, h1w⟩ := hfixed _ e1
          obtain ⟨h2a, h2w⟩ := hfixed _ e2
          exact not_fuseChanged_of_ne g u a w hau hwu haw hNu h1a h1w h2a h2w
        · have hd' : (Equiv.swap a w p.2).val < (Equiv.swap a w p.1).val := by
            have := hsne p hps
            have hv : (Equiv.swap a w p.1).val ≠ (Equiv.swap a w p.2).val :=
              fun hh => this (Fin.ext hh)
            omega
          rw [ordPair_of_gt hd'] at heq
          have e1 : Equiv.swap a w p.2 = p.1 := congrArg Prod.fst heq
          have e2 : Equiv.swap a w p.1 = p.2 := congrArg Prod.snd heq
          have hm1 : p.1 = a ∨ p.1 = w := by
            refine hmoved p.1 ?_
            rw [e2]
            exact fun h => hpne p hps h.symm
          have hm2 : p.2 = a ∨ p.2 = w := by
            refine hmoved p.2 ?_
            rw [e1]
            exact fun h => hpne p hps h
          rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
          · exact fun _ => hpne p hps (h1.trans h2.symm)
          · exfalso
            apply hpq
            rw [ordPair_of_lt (show a.val < w.val by rw [← h1, ← h2]; exact hlt)]
            exact Prod.ext h1 h2
          · exfalso
            apply hpq
            rw [ordPair_of_gt (show w.val < a.val by rw [← h1, ← h2]; exact hlt)]
            exact Prod.ext h1 h2
          · exact fun _ => hpne p hps (h1.trans h2.symm)
      rw [fuseExp_eq, ite_eq_right (fun h => hnc h.2), pow_zero]
    · intro p hp
      obtain ⟨hpq, hps⟩ := Finset.mem_erase.mp hp
      refine Finset.mem_erase.mpr ⟨fun heq => hpq ?_, (hmem _).mpr (ordPair_lt (hsne p hps))⟩
      rw [← hinv p hps, heq, fuseSwapPair_ordPair g a w haw]
    · intro p hp
      exact hinv p (Finset.mem_of_mem_erase hp)
  rw [← Finset.prod_subset (Finset.subset_univ s) hoff, ← Finset.mul_prod_erase s _ hqs,
    hqval, herase, mul_one]

/-! ## The spider product

Only three vertices change phase. `u` had phase `0` and keeps it, `w` is set to
`0`, and `a` carries both phases; with `b w = b a` the factor `w` gives up is
exactly the one `a` gains, up to the `π` the edge `a—w` adds when present,
which is the sign `(-1)^{b a}`. -/

lemma idFuse_phase (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (i : Fin g.numInterior) :
    (idFuse g u a w ha hw).phase i =
      if m + n + i.val = a.val then
        g.phase (interiorIndex g a ha) + g.phase (interiorIndex g w hw)
          + (if g.adj a w then Real.pi else 0)
      else if m + n + i.val = u.val ∨ m + n + i.val = w.val then 0
      else g.phase i := rfl

lemma vertexWeight_interior (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv : g.isInterior v) :
    vertexWeight g b v =
      if b v = 1 then Complex.exp (Complex.I * (g.phase (interiorIndex g v hv) : ℂ))
      else 1 := by
  have hge : v.val ≥ m + n := hv
  simp only [vertexWeight, dite_eq_left hge]
  rfl

lemma vertexWeight_idFuse_interior (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (b : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv : g.isInterior v) :
    vertexWeight (idFuse g u a w ha hw) b v =
      if b v = 1 then
        Complex.exp (Complex.I * ((idFuse g u a w ha hw).phase (interiorIndex g v hv) : ℂ))
      else 1 := by
  have hge : v.val ≥ m + n := hv
  simp only [vertexWeight, idFuse_numInterior, dite_eq_left hge]
  rfl

lemma vertexWeight_idFuse_boundary (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (b : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv : ¬ g.isInterior v) :
    vertexWeight (idFuse g u a w ha hw) b v = 1 := by
  have hge : ¬ v.val ≥ m + n := hv
  simp only [vertexWeight, idFuse_numInterior, dite_eq_right hge]

lemma vertexWeight_boundary (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv : ¬ g.isInterior v) :
    vertexWeight g b v = 1 := by
  have hge : ¬ v.val ≥ m + n := hv
  simp only [vertexWeight, dite_eq_right hge]

lemma interiorIndex_val (g : ZXGraph m n) {v : Fin g.totalVertices} (hv : g.isInterior v) :
    m + n + (interiorIndex g v hv).val = v.val := by
  have : v.val ≥ m + n := hv
  simp only [interiorIndex]
  omega

/-- Away from `a` and `w` the spider weight is unchanged; at `u` because the
    rule fires only at a phase-`0` vertex. -/
lemma vertexWeight_idFuse_of_ne (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (hu : g.isInterior u)
    (hph : g.phase (interiorIndex g u hu) = 0)
    (b : Fin g.totalVertices → Fin 2) {v : Fin g.totalVertices}
    (hva : v ≠ a) (hvw : v ≠ w) :
    vertexWeight (idFuse g u a w ha hw) b v = vertexWeight g b v := by
  by_cases hv : g.isInterior v
  · rw [vertexWeight_idFuse_interior g u a w ha hw b hv, vertexWeight_interior g b hv,
      idFuse_phase, interiorIndex_val g hv,
      ite_eq_right (show ¬ (v.val = a.val) from fun h => hva (Fin.ext h))]
    by_cases hvu : v.val = u.val
    · rw [ite_eq_left (show v.val = u.val ∨ v.val = w.val from Or.inl hvu)]
      have heq : interiorIndex g v hv = interiorIndex g u hu := by
        apply Fin.ext
        simp only [interiorIndex]
        omega
      rw [heq, hph]
    · rw [ite_eq_right (show ¬ (v.val = u.val ∨ v.val = w.val) from by
        rintro (h | h)
        · exact hvu h
        · exact hvw (Fin.ext h))]
  · rw [vertexWeight_idFuse_boundary g u a w ha hw b hv, vertexWeight_boundary g b hv]

lemma vertexWeight_idFuse_w (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (haw : a ≠ w)
    (b : Fin g.totalVertices → Fin 2) :
    vertexWeight (idFuse g u a w ha hw) b w = 1 := by
  rw [vertexWeight_idFuse_interior g u a w ha hw b hw, idFuse_phase, interiorIndex_val g hw,
    ite_eq_right (show ¬ (w.val = a.val) from fun h => haw (Fin.ext h).symm),
    ite_eq_left (show w.val = u.val ∨ w.val = w.val from Or.inr rfl)]
  simp

lemma vertexWeight_idFuse_a (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (b : Fin g.totalVertices → Fin 2) :
    vertexWeight (idFuse g u a w ha hw) b a =
      if b a = 1 then
        Complex.exp (Complex.I * ((g.phase (interiorIndex g a ha)
          + g.phase (interiorIndex g w hw) + (if g.adj a w then Real.pi else 0) : ℝ) : ℂ))
      else 1 := by
  rw [vertexWeight_idFuse_interior g u a w ha hw b ha, idFuse_phase,
    interiorIndex_val g ha, ite_eq_left (show a.val = a.val from rfl)]

/-- **The spider product is unchanged**, up to the sign of the edge `a—w`. -/
lemma vertexProd_idFuse (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (hu : g.isInterior u)
    (hph : g.phase (interiorIndex g u hu) = 0) (haw : a ≠ w)
    (b : Fin g.totalVertices → Fin 2) (hbw : b w = b a) :
    (∏ v : Fin g.totalVertices, vertexWeight (idFuse g u a w ha hw) b v)
      = fuseAdjSign g a w b * ∏ v : Fin g.totalVertices, vertexWeight g b v := by
  classical
  have hwmem : w ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨fun h => haw h.symm, Finset.mem_univ w⟩
  have hpt : ∀ v : Fin g.totalVertices,
      vertexWeight (idFuse g u a w ha hw) b v
        = (if v = a then fuseAdjSign g a w b * (vertexWeight g b a * vertexWeight g b w)
            else if v = w then 1 else vertexWeight g b v) := by
    intro v
    by_cases hva : v = a
    · rw [ite_eq_left hva, hva, vertexWeight_idFuse_a g u a w ha hw b,
        vertexWeight_interior g b ha, vertexWeight_interior g b hw, hbw, fuseAdjSign]
      by_cases hb : b a = 1
      · have hv1 : (b a).val = 1 := by rw [hb]; rfl
        rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left hb, hv1, pow_one]
        by_cases hadj : g.adj a w = true
        · rw [ite_eq_left hadj, ite_eq_left hadj, Complex.ofReal_add, Complex.ofReal_add, mul_add,
            mul_add, Complex.exp_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
            Complex.exp_pi_mul_I]
          ring
        · rw [ite_eq_right hadj, ite_eq_right hadj, add_zero, one_mul, Complex.ofReal_add, mul_add,
            Complex.exp_add]
      · have hv0 : (b a).val = 0 := by
          have hlt := (b a).isLt
          have hne : (b a).val ≠ 1 := fun h => hb (Fin.ext h)
          omega
        rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb, hv0, pow_zero, ite_self, one_mul, one_mul]
    · by_cases hvw : v = w
      · rw [ite_eq_right hva, ite_eq_left hvw, hvw, vertexWeight_idFuse_w g u a w ha hw haw b]
      · rw [ite_eq_right hva, ite_eq_right hvw]
        exact vertexWeight_idFuse_of_ne g u a w ha hw hu hph b hva hvw
  rw [Finset.prod_congr rfl (fun v _ => hpt v),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ite_eq_left (show a = a from rfl),
    ← Finset.mul_prod_erase _ _ hwmem,
    ite_eq_right (show ¬ (w = a) from fun h => haw h.symm), ite_eq_left (show w = w from rfl),
    Finset.prod_congr rfl (fun v hv =>
      show (if v = a then fuseAdjSign g a w b * (vertexWeight g b a * vertexWeight g b w)
              else if v = w then 1 else vertexWeight g b v) = vertexWeight g b v from by
        rw [ite_eq_right (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)),
          ite_eq_right (Finset.ne_of_mem_erase hv)]),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ hwmem]
  ring


/-! ## The whole-assignment weight -/

/-- **The fused weight is the original one, scaled.** Once `b w = b a` the two
    diagrams agree pair by pair up to the magnitude the deleted and created
    Hadamard edges carry: the sign of the edge `a—w` appears once in the spider
    product and once in the edge product, and the two cancel. -/
lemma assignWeight_idFuse (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (hu : g.isInterior u)
    (hph : g.phase (interiorIndex g u hu) = 0)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w))
    (b : Fin g.totalVertices → Fin 2) (hbw : b w = b a) :
    assignWeight (idFuse g u a w ha hw) b
      = (∏ p, fuseMag g u a w p) * assignWeight g b := by
  show (∏ v : Fin g.totalVertices, vertexWeight (idFuse g u a w ha hw) b v) *
      (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (idFuse g u a w ha hw) b p)
    = (∏ p, fuseMag g u a w p) *
        ((∏ v, vertexWeight g b v) * (∏ p, edgeFactor g b p))
  rw [vertexProd_idFuse g u a w ha hw hu hph haw b hbw,
    Finset.prod_congr rfl (fun p _ => edgeFactor_idFuse g u a w ha hw b p),
    fusedEdgeProd, fuseRatio_prod_split,
    ← Finset.prod_pow_eq_pow_sum Finset.univ (fuseExp g u a w b) (-1 : ℂ),
    prod_fuseSign g u a w hau hwu haw hNu b hbw]
  linear_combination
    ((∏ v, vertexWeight g b v) * (∏ p, fuseMag g u a w p) * (∏ p, edgeFactor g b p))
      * fuseAdjSign_mul_self g a w b

/-! ## Summing the removed vertex out

Two bit-flips do the whole assembly. Flipping `u`'s bit doubles the `g`-side sum
and inserts the constraint `b a = b w`; flipping `w`'s bit halves the fused sum,
whose weight cannot see that bit. Between them the two sums differ by the
magnitude alone. -/

/-- The other bit. -/
def bitFlip : Fin 2 → Fin 2 := fun x => if x = 0 then 1 else 0

lemma bitFlip_bitFlip (x : Fin 2) : bitFlip (bitFlip x) = x := by revert x; decide

lemma bitFlip_ne (x : Fin 2) : bitFlip x ≠ x := by revert x; decide

lemma eq_bitFlip_of_ne (x y : Fin 2) (h : x ≠ y) : x = bitFlip y := by
  revert h; revert x; revert y; decide

/-- Flipping the bit at one vertex, as an involution on assignments. -/
def flipAt (g : ZXGraph m n) (v : Fin g.totalVertices) :
    (Fin g.totalVertices → Fin 2) ≃ (Fin g.totalVertices → Fin 2) where
  toFun c := Function.update c v (bitFlip (c v))
  invFun c := Function.update c v (bitFlip (c v))
  left_inv c := by
    funext x
    by_cases h : x = v
    · subst h; simp [bitFlip_bitFlip]
    · simp [Function.update_of_ne h]
  right_inv c := by
    funext x
    by_cases h : x = v
    · subst h; simp [bitFlip_bitFlip]
    · simp [Function.update_of_ne h]

lemma flipAt_apply (g : ZXGraph m n) (v : Fin g.totalVertices)
    (c : Fin g.totalVertices → Fin 2) :
    flipAt g v c = Function.update c v (bitFlip (c v)) := rfl

lemma flipAt_self (g : ZXGraph m n) (v : Fin g.totalVertices)
    (c : Fin g.totalVertices → Fin 2) : flipAt g v c v = bitFlip (c v) :=
  Function.update_self _ _ _

lemma flipAt_of_ne (g : ZXGraph m n) (v : Fin g.totalVertices)
    (c : Fin g.totalVertices → Fin 2) {x : Fin g.totalVertices} (h : x ≠ v) :
    flipAt g v c x = c x :=
  Function.update_of_ne h _ _

/-- With exactly two neighbours, the toggle sign at the removed vertex is the
    constraint that its neighbours agree. -/
lemma negOnePow_nbrCount (g : ZXGraph m n) (u a w : Fin (m + n + g.numInterior))
    (ha : g.isInterior a) (hw : g.isInterior w) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w))
    (c : Fin (m + n + g.numInterior) → Fin 2) :
    (1 : ℂ) + (-1) ^ (nbrCount g u c) = if c a = c w then 2 else 0 := by
  have hcard : nbrCount g u c
      = (if c a = 1 then 1 else 0) + (if c w = 1 then 1 else 0) := by
    rw [nbrCount]
    by_cases h1 : c a = 1 <;> by_cases h2 : c w = 1
    · rw [ite_eq_left h1, ite_eq_left h2,
        show Finset.univ.filter
              (fun z => g.adj u z = true ∧ g.isInterior z ∧ c z = 1)
            = {a, w} from by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hz, -, -⟩
            exact (hNu z).mp hz
          · rintro (h | h)
            · rw [h]; exact ⟨(hNu a).mpr (Or.inl rfl), ha, h1⟩
            · rw [h]; exact ⟨(hNu w).mpr (Or.inr rfl), hw, h2⟩,
        Finset.card_insert_of_notMem (by simp [haw]), Finset.card_singleton]
    · rw [ite_eq_left h1, ite_eq_right h2,
        show Finset.univ.filter
              (fun z => g.adj u z = true ∧ g.isInterior z ∧ c z = 1)
            = {a} from by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, -, h3⟩
            rcases (hNu z).mp hz with h | h
            · exact h
            · rw [h] at h3; exact absurd h3 h2
          · intro h
            rw [h]
            exact ⟨(hNu a).mpr (Or.inl rfl), ha, h1⟩,
        Finset.card_singleton]
    · rw [ite_eq_right h1, ite_eq_left h2,
        show Finset.univ.filter
              (fun z => g.adj u z = true ∧ g.isInterior z ∧ c z = 1)
            = {w} from by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hz, -, h3⟩
            rcases (hNu z).mp hz with h | h
            · rw [h] at h3; exact absurd h3 h1
            · exact h
          · intro h
            rw [h]
            exact ⟨(hNu w).mpr (Or.inr rfl), hw, h2⟩,
        Finset.card_singleton]
    · rw [ite_eq_right h1, ite_eq_right h2,
        show Finset.univ.filter
              (fun z => g.adj u z = true ∧ g.isInterior z ∧ c z = 1)
            = ∅ from by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hz _
          rcases (hNu z).mp hz with h | h
          · rw [h]; exact h1
          · rw [h]; exact h2,
        Finset.card_empty]
  rw [hcard]
  have hbit : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hbit (c a) with hca | hca <;> rcases hbit (c w) with hcw | hcw <;> rw [hca, hcw] <;>
    norm_num


/-- **Summing the removed vertex's bit.** Its two Hadamard edges are all that
    depend on it, and they force its neighbours to agree. -/
lemma assignWeight_flip_u (g : ZXGraph m n) (u : Fin g.totalVertices)
    (hu : g.isInterior u) (hph : g.phase (interiorIndex g u hu) = 0)
    (hnb : allNeighboursInterior g u) (c : Fin g.totalVertices → Fin 2) :
    assignWeight g c + assignWeight g (flipAt g u c)
      = (1 + (-1) ^ (nbrCount g u c)) * assignWeight g c := by
  have hsq : ((-1 : ℂ) ^ (nbrCount g u c)) * ((-1) ^ (nbrCount g u c)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  have hbit : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hbit (c u) with h0 | h1
  · have hc : Function.update c u 0 = c := by rw [← h0, Function.update_eq_self]
    have hflip : flipAt g u c = Function.update c u 1 := by
      rw [flipAt_apply, h0]; rfl
    have hkey := assignWeight_update_ratio_phase_zero g u hu hph c hnb
    rw [hc] at hkey
    rw [hflip, hkey]
    ring
  · have hc : Function.update c u 1 = c := by rw [← h1, Function.update_eq_self]
    have hflip : flipAt g u c = Function.update c u 0 := by
      rw [flipAt_apply, h1]; rfl
    have hkey := assignWeight_update_ratio_phase_zero g u hu hph c hnb
    rw [hc] at hkey
    have hzero : assignWeight g (Function.update c u 0)
        = (-1) ^ (nbrCount g u c) * assignWeight g c := by
      rw [hkey, ← mul_assoc, hsq, one_mul]
    rw [hflip, hzero]
    ring

lemma fusedAdj_ne_of_true (g : ZXGraph m n) (u a w i j : Fin g.totalVertices)
    (h : fusedAdj g u a w i j = true) : i ≠ u ∧ j ≠ u ∧ i ≠ w ∧ j ≠ w := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;>
    rw [fusedAdj, ite_eq_left (by tauto)] at h <;> exact Bool.noConfusion h

lemma fusedEdgeFactor_congr (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (c1 c2 : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices)
    (h : ∀ v : Fin g.totalVertices, v ≠ w → c1 v = c2 v) :
    fusedEdgeFactor g u a w c1 p = fusedEdgeFactor g u a w c2 p := by
  rw [fusedEdgeFactor, fusedEdgeFactor]
  by_cases hcond : p.1.val < p.2.val ∧ fusedAdj g u a w p.1 p.2 = true
  · obtain ⟨-, -, h1, h2⟩ := fusedAdj_ne_of_true g u a w p.1 p.2 hcond.2
    rw [ite_eq_left hcond, ite_eq_left hcond, h _ h1, h _ h2]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

/-- **The fused weight cannot see the fused-away vertex's bit.** -/
lemma assignWeight_idFuse_flip_w (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (haw : a ≠ w)
    (c : Fin g.totalVertices → Fin 2) :
    assignWeight (idFuse g u a w ha hw) (flipAt g w c)
      = assignWeight (idFuse g u a w ha hw) c := by
  show (∏ v : Fin g.totalVertices, vertexWeight (idFuse g u a w ha hw) (flipAt g w c) v) *
      (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (idFuse g u a w ha hw) (flipAt g w c) p)
    = (∏ v : Fin g.totalVertices, vertexWeight (idFuse g u a w ha hw) c v) *
      (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (idFuse g u a w ha hw) c p)
  congr 1
  · refine Finset.prod_congr rfl (fun v _ => ?_)
    by_cases hv : v = w
    · rw [hv, vertexWeight_idFuse_w g u a w ha hw haw,
        vertexWeight_idFuse_w g u a w ha hw haw]
    · exact vertexWeight_congr (idFuse g u a w ha hw) _ _ v (flipAt_of_ne g w c hv)
  · refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [edgeFactor_idFuse, edgeFactor_idFuse]
    exact fusedEdgeFactor_congr g u a w _ _ p (fun v hv => flipAt_of_ne g w c hv)


/-! ## Soundness

Two reindexings by a bit-flip finish it. Flipping `u`'s bit turns the `g`-side
sum into one carrying the constraint `b a = b w`; flipping `w`'s bit halves the
fused sum, whose weight cannot see that bit. What is left between them is the
magnitude. -/

/-- **Identity removal with spider fusion preserves the denotation**, up to the
    magnitude the deleted and created Hadamard edges carry. -/
theorem graphDenote_idFuse_entry (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (hu : g.isInterior u)
    (hph : g.phase (interiorIndex g u hu) = 0)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w))
    (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    graphDenote (idFuse g u a w ha hw) i j
      = (2 * (∏ p, fuseMag g u a w p)) * graphDenote g i j := by
  classical
  have hnb : allNeighboursInterior g u := by
    intro z hz
    rcases (hNu z).mp hz with h | h
    · rw [h]; exact ha
    · rw [h]; exact hw
  have hKflip : ∀ (v : Fin g.totalVertices), g.isInterior v →
      ∀ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j (flipAt g v c) then (1 : ℂ) else 0)
          = (if compatible g i j c then (1 : ℂ) else 0) := by
    intro v hv c
    have hiff : compatible g i j (flipAt g v c) ↔ compatible g i j c :=
      compatible_update g v hv i j c (bitFlip (c v))
    by_cases h : compatible g i j c
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hiff.mp hh)), ite_eq_right h]
  have hstep : ∀ c : Fin g.totalVertices → Fin 2,
      assignWeight g c + assignWeight g (flipAt g u c)
        = 2 * ((if c a = c w then (1 : ℂ) else 0) * assignWeight g c) := by
    intro c
    rw [assignWeight_flip_u g u hu hph hnb c, negOnePow_nbrCount g u a w ha hw haw hNu c]
    by_cases h : c a = c w
    · rw [ite_eq_left h, ite_eq_left h]; ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  have hdouble : (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g (flipAt g u c))
      = ∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c := by
    rw [show (∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g (flipAt g u c))
        = ∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j (flipAt g u c) then (1 : ℂ) else 0)
            * assignWeight g (flipAt g u c) from
      Finset.sum_congr rfl (fun c _ => by rw [hKflip u hu c])]
    exact Equiv.sum_comp (flipAt g u)
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
  have hG : (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
      = ∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0)
          * ((if c a = c w then (1 : ℂ) else 0) * assignWeight g c) := by
    have h2 : (∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0)
            * (assignWeight g c + assignWeight g (flipAt g u c)))
        = 2 * ∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0)
            * ((if c a = c w then (1 : ℂ) else 0) * assignWeight g c) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun c _ => by rw [hstep c]; ring)
    have h3 : (∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0)
            * (assignWeight g c + assignWeight g (flipAt g u c)))
        = 2 * ∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c := by
      rw [show (∑ c : Fin g.totalVertices → Fin 2,
            (if compatible g i j c then (1 : ℂ) else 0)
              * (assignWeight g c + assignWeight g (flipAt g u c)))
          = (∑ c : Fin g.totalVertices → Fin 2,
              (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
            + ∑ c : Fin g.totalVertices → Fin 2,
              (if compatible g i j c then (1 : ℂ) else 0)
                * assignWeight g (flipAt g u c) from by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun c _ => by ring), hdouble]
      ring
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (h3 ▸ h2)
  have hchi : ∀ c : Fin g.totalVertices → Fin 2,
      (if c a = c w then (1 : ℂ) else 0)
        + (if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0) = 1 := by
    intro c
    rw [flipAt_of_ne g w c haw, flipAt_self g w c]
    by_cases h : c a = c w
    · rw [ite_eq_left h, ite_eq_right (fun hh => bitFlip_ne (c w) (by rw [← hh]; exact h))]
      norm_num
    · rw [ite_eq_right h, ite_eq_left (eq_bitFlip_of_ne (c a) (c w) h)]
      norm_num
  have hswap : (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0)
          * ((if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0)
            * assignWeight (idFuse g u a w ha hw) c))
      = ∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0)
          * ((if c a = c w then (1 : ℂ) else 0)
            * assignWeight (idFuse g u a w ha hw) c) := by
    rw [show (∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0)
            * ((if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0)
              * assignWeight (idFuse g u a w ha hw) c))
        = ∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j (flipAt g w c) then (1 : ℂ) else 0)
            * ((if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0)
              * assignWeight (idFuse g u a w ha hw) (flipAt g w c)) from
      Finset.sum_congr rfl (fun c _ => by
        rw [hKflip w hw c, assignWeight_idFuse_flip_w g u a w ha hw haw c])]
    exact Equiv.sum_comp (flipAt g w)
      (fun c => (if compatible g i j c then (1 : ℂ) else 0)
        * ((if c a = c w then (1 : ℂ) else 0)
          * assignWeight (idFuse g u a w ha hw) c))
  have hF : (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0)
          * assignWeight (idFuse g u a w ha hw) c)
      = 2 * ∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0)
          * ((if c a = c w then (1 : ℂ) else 0)
            * assignWeight (idFuse g u a w ha hw) c) := by
    rw [show (∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0)
            * assignWeight (idFuse g u a w ha hw) c)
        = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0)
              * ((if c a = c w then (1 : ℂ) else 0)
                * assignWeight (idFuse g u a w ha hw) c)
            + (if compatible g i j c then (1 : ℂ) else 0)
              * ((if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0)
                * assignWeight (idFuse g u a w ha hw) c)) from
      Finset.sum_congr rfl (fun c _ => by
        rw [show (if compatible g i j c then (1 : ℂ) else 0)
              * ((if c a = c w then (1 : ℂ) else 0)
                * assignWeight (idFuse g u a w ha hw) c)
            + (if compatible g i j c then (1 : ℂ) else 0)
              * ((if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0)
                * assignWeight (idFuse g u a w ha hw) c)
          = (if compatible g i j c then (1 : ℂ) else 0)
            * (((if c a = c w then (1 : ℂ) else 0)
                + (if (flipAt g w c) a = (flipAt g w c) w then (1 : ℂ) else 0))
              * assignWeight (idFuse g u a w ha hw) c) from by ring,
          hchi c, one_mul]),
      Finset.sum_add_distrib, hswap]
    ring
  have hpt : ∀ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j c then (1 : ℂ) else 0)
          * ((if c a = c w then (1 : ℂ) else 0)
            * assignWeight (idFuse g u a w ha hw) c)
        = (∏ p, fuseMag g u a w p) *
          ((if compatible g i j c then (1 : ℂ) else 0)
            * ((if c a = c w then (1 : ℂ) else 0) * assignWeight g c)) := by
    intro c
    by_cases h : c a = c w
    · rw [assignWeight_idFuse g u a w ha hw hu hph hau hwu haw hNu c h.symm]
      ring
    · rw [ite_eq_right h]
      ring
  show (∑ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j c then (1 : ℂ) else 0)
        * assignWeight (idFuse g u a w ha hw) c)
    = (2 * (∏ p, fuseMag g u a w p)) *
      ∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c
  rw [hF, Finset.sum_congr rfl (fun c _ => hpt c), ← Finset.mul_sum, ← hG]
  ring

/-- **Identity removal with spider fusion is sound**: the denotation is
    preserved up to a nonzero scalar, which is what the ZX rules preserve,
    whether or not the two neighbours of the removed vertex are adjacent. -/
theorem graphEquiv_idFuse (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (hu : g.isInterior u)
    (hph : g.phase (interiorIndex g u hu) = 0)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w)) :
    GraphEquiv (graphDenote (idFuse g u a w ha hw)) (graphDenote g) := by
  refine ⟨2 * (∏ p, fuseMag g u a w p),
    mul_ne_zero two_ne_zero (fuseMag_prod_ne_zero g u a w), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact graphDenote_idFuse_entry g u a w ha hw hu hph hau hwu haw hNu i j

/-- `graphEquiv_idFuse` at a site whose two neighbours are not adjacent. -/
theorem graphEquiv_idFuse_of_not_adj (g : ZXGraph m n) (u a w : Fin g.totalVertices)
    (ha : g.isInterior a) (hw : g.isInterior w) (hu : g.isInterior u)
    (hph : g.phase (interiorIndex g u hu) = 0)
    (hau : a ≠ u) (hwu : w ≠ u) (haw : a ≠ w)
    (hNu : ∀ z, g.adj u z = true ↔ (z = a ∨ z = w))
    (_hnonadj : g.adj a w = false) :
    GraphEquiv (graphDenote (idFuse g u a w ha hw)) (graphDenote g) :=
  graphEquiv_idFuse g u a w ha hw hu hph hau hwu haw hNu

end CatCrypt.Quantum.ZXGraph
