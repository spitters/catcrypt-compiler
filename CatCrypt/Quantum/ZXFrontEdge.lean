/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXUncross

/-!
# Removing an edge between two frontier spiders

`ZXGraph.removeEdge g fc ft` deletes the edge joining the frontier spiders `fc`
and `ft` of wires `c` and `t`. `graphDenote_removeEdge` states that the graph
before the deletion denotes `Builder.crossGate * hhGate` on the two wires
applied to the graph after it. In the standard gates that matrix is
`(√2)⁻¹ · (H ⊗ H) · CZ · (H ⊗ H)`, and the scalar is carried by `crossGate`, so
the identity holds with the scalar `1`. The phases of the two spiders and their
other neighbours are unconstrained.

## Proof shape

An assignment's weight splits into the part avoiding the two outputs
(`coreWeight`, taken over the adjacency with the edge removed), the two output
edges, and, on the graph before the deletion, the removed edge
(`edgeProdAvoiding_removeAdj`). The four-term sum `embedGate2_mul_apply`
produces has the output bits pinned to the gate's column bits;
`sum_pin_transfer` moves that pin to the row bits, since the summand does not
read the output bits, and the gate's columns then contract against the two
output edges (`sum_crossGate_mul_hhGate`) to the removed edge's factor.

## Main results

* `edgeProdAvoiding_removeAdj` — deleting an edge divides the edge product by
  its factor.
* `sum_pin_transfer` — moving the pin on two bits the summand does not read.
* `hhGate_mul_self` — `H ⊗ H` is an involution.
* `graphDenote_removeEdge` — the denotation identity.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

-- `removeEdge` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets `Fin g.totalVertices` and `Fin (g.removeEdge u v).totalVertices`
-- be identified.
attribute [local implicit_reducible] ZXGraph.removeEdge

/-! ## The adjacency with one edge removed -/

/-- The adjacency function `adj` with the edge `{u, v}` removed. -/
def removeAdj {N : ℕ} (adj : Fin N → Fin N → Bool) (u v : Fin N) (i j : Fin N) : Bool :=
  if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else adj i j

lemma removeEdge_adj (g : ZXGraph n n) (u v i j : Fin g.totalVertices) :
    (g.removeEdge u v).adj i j = removeAdj (N := g.totalVertices) g.adj u v i j := rfl

lemma removeAdj_symm {N : ℕ} (adj : Fin N → Fin N → Bool) (hsymm : ∀ i j, adj i j = adj j i)
    (u v i j : Fin N) : removeAdj adj u v i j = removeAdj adj u v j i := by
  unfold removeAdj
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · rw [ite_eq_left h, ite_eq_left (by tauto)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by tauto)), hsymm]

lemma removeAdj_of_ne {N : ℕ} (adj : Fin N → Fin N → Bool) (u v i j : Fin N)
    (h : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))) : removeAdj adj u v i j = adj i j :=
  ite_eq_right h

lemma removeAdj_self {N : ℕ} (adj : Fin N → Fin N → Bool) (u v : Fin N) :
    removeAdj adj u v u v = false :=
  ite_eq_left (Or.inl ⟨rfl, rfl⟩)

lemma removeAdj_self' {N : ℕ} (adj : Fin N → Fin N → Bool) (u v : Fin N) :
    removeAdj adj u v v u = false :=
  ite_eq_left (Or.inr ⟨rfl, rfl⟩)

/-- Deleting the edge `{u, v}` divides the edge product avoiding `S` by that
    edge's factor, when neither end is in `S`. -/
lemma edgeProdAvoiding_removeAdj {N : ℕ} (adj : Fin N → Fin N → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (S : Finset (Fin N)) (u v : Fin N)
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hadj : adj u v = true) (b : Fin N → Fin 2) :
    edgeProdAvoiding adj S b
      = edgeProdAvoiding (removeAdj adj u v) S b * hadamardMatrix (b u) (b v) := by
  have hpt : ∀ p : Fin N × Fin N,
      (if p.1 ∈ S ∨ p.2 ∈ S then (1 : ℂ) else pairFactor adj b p)
        = (if p.1 ∈ S ∨ p.2 ∈ S then 1 else pairFactor (removeAdj adj u v) b p) *
          (if p = (u, v) ∨ p = (v, u) then pairFactor adj b p else 1) := by
    intro p
    by_cases hS : p.1 ∈ S ∨ p.2 ∈ S
    · rw [ite_eq_left hS, ite_eq_left hS, ite_eq_right, mul_one]
      rintro (rfl | rfl)
      · exact hS.elim hu hv
      · exact hS.elim hv hu
    · rw [ite_eq_right hS, ite_eq_right hS]
      by_cases hp : p = (u, v) ∨ p = (v, u)
      · rw [ite_eq_left hp]
        have h1 : pairFactor (removeAdj adj u v) b p = 1 := by
          unfold pairFactor
          rw [ite_eq_right]
          rintro ⟨-, h⟩
          rcases hp with rfl | rfl
          · rw [removeAdj_self] at h
            exact Bool.false_ne_true h
          · rw [removeAdj_self'] at h
            exact Bool.false_ne_true h
        rw [h1, one_mul]
      · rw [ite_eq_right hp, mul_one]
        unfold pairFactor
        rw [removeAdj_of_ne adj u v p.1 p.2 (fun h => hp (by
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)))]
  rw [edgeProdAvoiding, edgeProdAvoiding, Finset.prod_congr rfl (fun p _ => hpt p),
    Finset.prod_mul_distrib,
    prod_ite_iff_two (fun p => p = (u, v) ∨ p = (v, u)) (pairFactor adj b) (u, v) (v, u)
      (fun h => huv (Prod.ext_iff.mp h).1) (fun _ => Iff.rfl),
    pairFactor_mul_pairFactor_swap adj hsymm b u v huv.symm, ite_eq_left hadj]

/-! ## The gate -/

/-- `H ⊗ H` on two qubits, indexed by `Builder.hiBit` and `Builder.loBit` as
    `Builder.crossGate` is. -/
noncomputable def hhGate : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun p q =>
  hadamardMatrix (Builder.hiBit p) (Builder.hiBit q) *
    hadamardMatrix (Builder.loBit p) (Builder.loBit q)

lemma hhGate_mk (a a' x y : Fin 2) :
    hhGate ⟨a.val * 2 + a'.val, by have := a.isLt; have := a'.isLt; omega⟩
        ⟨x.val * 2 + y.val, by have := x.isLt; have := y.isLt; omega⟩
      = hadamardMatrix a x * hadamardMatrix a' y := by
  rw [hhGate, Matrix.of_apply, Builder.hiBit_mk, Builder.loBit_mk, Builder.hiBit_mk,
    Builder.loBit_mk]

/-- A sum over `Fin 4` as a double sum over the high and low bits. -/
lemma sum_fin4 (f : Fin 4 → ℂ) :
    ∑ p, f p = ∑ x : Fin 2, ∑ y : Fin 2,
      f ⟨x.val * 2 + y.val, by have := x.isLt; have := y.isLt; omega⟩ := by
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, add_assoc]
  rfl

lemma fin4_eq_iff (p r : Fin 4) :
    p = r ↔ (Builder.hiBit p = Builder.hiBit r ∧ Builder.loBit p = Builder.loBit r) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have h1' := congrArg Fin.val h1
    have h2' := congrArg Fin.val h2
    simp only [Builder.hiBit, Builder.loBit] at h1' h2'
    exact Fin.ext (by omega)

/-- `H ⊗ H` is an involution. -/
lemma hhGate_mul_self : hhGate * hhGate = 1 := by
  ext p r
  rw [Matrix.mul_apply, sum_fin4]
  simp only [hhGate, Matrix.of_apply, Builder.hiBit_mk, Builder.loBit_mk]
  rw [show (∑ x : Fin 2, ∑ y : Fin 2,
        hadamardMatrix (Builder.hiBit p) x * hadamardMatrix (Builder.loBit p) y *
          (hadamardMatrix x (Builder.hiBit r) * hadamardMatrix y (Builder.loBit r)))
      = (∑ x : Fin 2, hadamardMatrix (Builder.hiBit p) x * hadamardMatrix x (Builder.hiBit r)) *
        ∑ y : Fin 2, hadamardMatrix (Builder.loBit p) y * hadamardMatrix y (Builder.loBit r) from by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring]
  rw [Builder.sum_hadamard_mul_hadamard', Builder.sum_hadamard_mul_hadamard', Matrix.one_apply]
  by_cases h1 : Builder.hiBit p = Builder.hiBit r <;>
    by_cases h2 : Builder.loBit p = Builder.loBit r <;>
    simp [h1, h2, fin4_eq_iff]

/-- Contracting the gate's columns against the two output edges recovers
    `crossGate`. -/
lemma sum_crossGate_mul_hhGate (a a' p q : Fin 2) :
    (∑ x : Fin 2, ∑ y : Fin 2,
        (Builder.crossGate * hhGate) ⟨a.val * 2 + a'.val, by have := a.isLt; have := a'.isLt; omega⟩
            ⟨x.val * 2 + y.val, by have := x.isLt; have := y.isLt; omega⟩ *
          (hadamardMatrix x p * hadamardMatrix y q))
      = hadamardMatrix p q * (hadamardMatrix a p * hadamardMatrix a' q) := by
  have h : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (r : Fin 4),
      (∑ x : Fin 2, ∑ y : Fin 2,
          M r ⟨x.val * 2 + y.val, by have := x.isLt; have := y.isLt; omega⟩ *
            (hadamardMatrix x p * hadamardMatrix y q))
        = (M * hhGate) r ⟨p.val * 2 + q.val, by have := p.isLt; have := q.isLt; omega⟩ := by
    intro M r
    rw [Matrix.mul_apply, sum_fin4]
    simp only [hhGate_mk]
  rw [h, Matrix.mul_assoc, hhGate_mul_self, Matrix.mul_one, crossGate_mk]

/-! ## Moving a pin -/

/-- Reordering the four-term sum of `embedGate2_mul_apply` under the sum over
    assignments. -/
lemma sum_sum_mul_sum {β : Type*} [Fintype β] (G : Fin 2 → Fin 2 → ℂ)
    (K : Fin 2 → Fin 2 → β → ℂ) :
    (∑ x, ∑ y, G x y * ∑ b, K x y b) = ∑ b, ∑ x, ∑ y, G x y * K x y b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]

/-- Pinning two bits the summand does not read to one pair of values or to
    another gives the same sum. -/
lemma sum_pin_transfer {m : ℕ} (g : ZXGraph m n) (u v : Fin g.totalVertices) (huv : u ≠ v)
    (T : (Fin g.totalVertices → Fin 2) → ℂ)
    (hu : ∀ b, T (flipAt g u b) = T b) (hv : ∀ b, T (flipAt g v b) = T b)
    (x y x' y' : Fin 2) :
    (∑ b, if b v = y ∧ b u = x then T b else 0)
      = ∑ b, if b v = y' ∧ b u = x' then T b else 0 := by
  have key : ∀ (w : Fin g.totalVertices) (S : (Fin g.totalVertices → Fin 2) → ℂ),
      (∀ b, S (flipAt g w b) = S b) → ∀ z z' : Fin 2,
      (∑ b, if b w = z then S b else 0) = ∑ b, if b w = z' then S b else 0 := by
    intro w S hS z z'
    have h1 := sum_eq_two_mul_sum_bit g w z S hS
    have h2 := sum_eq_two_mul_sum_bit g w z' S hS
    exact mul_left_cancel₀ two_ne_zero (h1.symm.trans h2)
  have hswap : ∀ (b : Fin g.totalVertices → Fin 2) (z z' : Fin 2),
      (if b v = z ∧ b u = z' then T b else 0)
        = if b u = z' then (if b v = z then T b else 0) else 0 := by
    intro b z z'
    by_cases h1 : b v = z <;> by_cases h2 : b u = z' <;> simp [h1, h2]
  have hswap' : ∀ (b : Fin g.totalVertices → Fin 2) (z z' : Fin 2),
      (if b u = z' then (if b v = z then T b else 0) else 0)
        = if b v = z then (if b u = z' then T b else 0) else 0 := by
    intro b z z'
    by_cases h1 : b v = z <;> by_cases h2 : b u = z' <;> simp [h1, h2]
  simp only [hswap]
  rw [key u (fun b => if b v = y then T b else 0)
    (fun b => by rw [flipAt_of_ne g u b huv.symm, hu]) x x']
  simp only [hswap']
  rw [key v (fun b => if b u = x' then T b else 0)
    (fun b => by rw [flipAt_of_ne g v b huv, hv]) y y']

/-! ## An edge site -/

/-- The shape `removeEdge` acts on: `fc` and `ft` are the frontier spiders of
    wires `c` and `t`, and they are joined. -/
structure IsEdgeSite (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices) : Prop where
  hct : c ≠ t
  interior_c : g.isInterior fc
  interior_t : g.isInterior ft
  ne : fc ≠ ft
  edge : g.adj fc ft = true
  out_c : ∀ z, g.adj (outV g c) z = true ↔ z = fc
  out_t : ∀ z, g.adj (outV g t) z = true ↔ z = ft

namespace IsEdgeSite

variable {g : ZXGraph n n} {c t : Fin n} {fc ft : Fin g.totalVertices}
  (hs : IsEdgeSite g c t fc ft)

include hs

lemma fc_ne_outV (q : Fin n) : fc ≠ outV g q :=
  fun h => not_isInterior_outV g q (h ▸ hs.interior_c)

lemma ft_ne_outV (q : Fin n) : ft ≠ outV g q :=
  fun h => not_isInterior_outV g q (h ▸ hs.interior_t)

lemma outV_ne_fc (q : Fin n) : outV g q ≠ fc := (hs.fc_ne_outV q).symm

lemma outV_ne_ft (q : Fin n) : outV g q ≠ ft := (hs.ft_ne_outV q).symm

lemma oc_ne_ot : outV g c ≠ outV g t := fun h => hs.hct (outV_injective g h)

lemma fc_val_ge : fc.val ≥ n + n := hs.interior_c

lemma ft_val_ge : ft.val ≥ n + n := hs.interior_t

end IsEdgeSite

/-! ## The weight away from the two outputs -/

/-- The two output vertices of wires `c` and `t`. -/
def outPair (g : ZXGraph n n) (c t : Fin n) : Finset (Fin g.totalVertices) :=
  insert (outV g t) {outV g c}

lemma mem_outPair (g : ZXGraph n n) (c t : Fin n) (z : Fin g.totalVertices) :
    z ∈ outPair g c t ↔ (z = outV g t ∨ z = outV g c) := by
  simp only [outPair, Finset.mem_insert, Finset.mem_singleton]

/-- The part of an assignment's weight that reads neither output: the spider
    weights and the edges avoiding both outputs, with the edge `{fc, ft}`
    removed. -/
noncomputable def coreWeight (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ v, vertexWeight g b v) *
    edgeProdAvoiding (N := g.totalVertices) (removeAdj (N := g.totalVertices) g.adj fc ft)
      (outPair g c t) b

/-- `coreWeight` reads neither output bit. -/
lemma coreWeight_congr (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices)
    (b b' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, z ≠ outV g c → z ≠ outV g t → b z = b' z) :
    coreWeight g c t fc ft b = coreWeight g c t fc ft b' := by
  unfold coreWeight
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h1 : v = outV g c
    · rw [h1, vertexWeight_boundary g b (not_isInterior_outV g c),
        vertexWeight_boundary g b' (not_isInterior_outV g c)]
    by_cases h2 : v = outV g t
    · rw [h2, vertexWeight_boundary g b (not_isInterior_outV g t),
        vertexWeight_boundary g b' (not_isInterior_outV g t)]
    exact vertexWeight_congr g b b' v (h v h1 h2)
  · refine edgeProdAvoiding_congr (N := g.totalVertices) _ _ b b' fun z hz => ?_
    rw [mem_outPair] at hz
    exact h z (fun e => hz (Or.inr e)) (fun e => hz (Or.inl e))

/-- Peeling the two output edges off an edge product, for any symmetric
    adjacency under which each output's only neighbour is its spider. -/
lemma edgeProdAvoiding_empty_eq_outPair (g : ZXGraph n n) (c t : Fin n)
    (fc ft : Fin g.totalVertices) (adj : Fin g.totalVertices → Fin g.totalVertices → Bool)
    (hsymm : ∀ i j, adj i j = adj j i)
    (hc : ∀ z, adj (outV g c) z = true ↔ z = fc)
    (ht : ∀ z, adj (outV g t) z = true ↔ z = ft)
    (hoc_ot : outV g c ≠ outV g t) (hfc : fc ≠ outV g c) (hft : ft ≠ outV g t)
    (hft_c : ft ≠ outV g c) (b : Fin g.totalVertices → Fin 2) :
    edgeProdAvoiding adj ∅ b
      = edgeProdAvoiding adj (outPair g c t) b *
        (hadamardMatrix (b (outV g c)) (b fc) * hadamardMatrix (b (outV g t)) (b ft)) := by
  have h0 : edgeProdAvoiding adj ∅ b
      = edgeProdAvoiding adj {outV g c} b * hadamardMatrix (b (outV g c)) (b fc) := by
    rw [edgeProdAvoiding_insert adj hsymm ∅ (outV g c) (Finset.notMem_empty _) b,
      Finset.insert_empty]
    congr 1
    refine prod_ite_iff_one _ _ fc fun z => ?_
    rw [Finset.mem_singleton, hc z]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact hfc
  have h1 : edgeProdAvoiding adj {outV g c} b
      = edgeProdAvoiding adj (outPair g c t) b * hadamardMatrix (b (outV g t)) (b ft) := by
    rw [outPair, edgeProdAvoiding_insert adj hsymm _ (outV g t)
      (by rw [Finset.mem_singleton]; exact hoc_ot.symm) b]
    congr 1
    refine prod_ite_iff_one _ _ ft fun z => ?_
    rw [Finset.mem_insert, Finset.mem_singleton, ht z]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      rintro (h' | h')
      · exact hft h'
      · exact hft_c h'
  rw [h0, h1]
  ring

section Site

variable {g : ZXGraph n n} {c t : Fin n} {fc ft : Fin g.totalVertices}
  (hs : IsEdgeSite g c t fc ft)

include hs

lemma fc_notMem_outPair : fc ∉ outPair g c t := by
  rw [mem_outPair]
  rintro (h | h)
  · exact hs.fc_ne_outV t h
  · exact hs.fc_ne_outV c h

lemma ft_notMem_outPair : ft ∉ outPair g c t := by
  rw [mem_outPair]
  rintro (h | h)
  · exact hs.ft_ne_outV t h
  · exact hs.ft_ne_outV c h

lemma removeAdj_outV_c (z : Fin g.totalVertices) :
    removeAdj (N := g.totalVertices) g.adj fc ft (outV g c) z = true ↔ z = fc := by
  rw [removeAdj_of_ne (N := g.totalVertices) g.adj fc ft (outV g c) z (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hs.outV_ne_fc c h
    · exact hs.outV_ne_ft c h)]
  exact hs.out_c z

lemma removeAdj_outV_t (z : Fin g.totalVertices) :
    removeAdj (N := g.totalVertices) g.adj fc ft (outV g t) z = true ↔ z = ft := by
  rw [removeAdj_of_ne (N := g.totalVertices) g.adj fc ft (outV g t) z (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hs.outV_ne_fc t h
    · exact hs.outV_ne_ft t h)]
  exact hs.out_t z

/-- The weight of an assignment on the graph before the deletion: the core,
    the two output edges, and the removed edge. -/
lemma assignWeight_eq_coreWeight (b : Fin g.totalVertices → Fin 2) :
    assignWeight g b = coreWeight g c t fc ft b *
      (hadamardMatrix (b (outV g c)) (b fc) * hadamardMatrix (b (outV g t)) (b ft) *
        hadamardMatrix (b fc) (b ft)) := by
  rw [assignWeight, Finset.prod_congr rfl (fun p _ => edgeFactor_eq_pairFactor g b p),
    ← edgeProdAvoiding_empty (N := g.totalVertices) g.adj b,
    edgeProdAvoiding_empty_eq_outPair g c t fc ft g.adj g.adj_symm hs.out_c hs.out_t hs.oc_ne_ot
      (hs.fc_ne_outV c) (hs.ft_ne_outV t) (hs.ft_ne_outV c) b,
    edgeProdAvoiding_removeAdj (N := g.totalVertices) g.adj g.adj_symm (outPair g c t) fc ft
      (fc_notMem_outPair hs) (ft_notMem_outPair hs) hs.ne hs.edge b,
    coreWeight]
  ring

omit hs in
/-- The edge product of the graph after the deletion, indexed by the original
    vertex type. -/
lemma edgeProd_removeEdge (b : Fin g.totalVertices → Fin 2) :
    (∏ p, edgeFactor (g.removeEdge fc ft) b p)
      = ∏ p : Fin g.totalVertices × Fin g.totalVertices,
          pairFactor (N := g.totalVertices) (removeAdj (N := g.totalVertices) g.adj fc ft) b p :=
  rfl

omit hs in
lemma vertexProd_removeEdge (b : Fin g.totalVertices → Fin 2) :
    (∏ v, vertexWeight (g.removeEdge fc ft) b v) = ∏ v, vertexWeight g b v := rfl

/-- The weight of an assignment on the graph after the deletion: the core and
    the two output edges. -/
lemma assignWeight_removeEdge_eq (b : Fin g.totalVertices → Fin 2) :
    assignWeight (g.removeEdge fc ft) b = coreWeight g c t fc ft b *
      (hadamardMatrix (b (outV g c)) (b fc) * hadamardMatrix (b (outV g t)) (b ft)) := by
  rw [assignWeight, vertexProd_removeEdge, edgeProd_removeEdge,
    ← edgeProdAvoiding_empty (N := g.totalVertices) (removeAdj (N := g.totalVertices) g.adj fc ft) b,
    edgeProdAvoiding_empty_eq_outPair g c t fc ft (removeAdj (N := g.totalVertices) g.adj fc ft)
      (removeAdj_symm (N := g.totalVertices) g.adj g.adj_symm fc ft) (removeAdj_outV_c hs)
      (removeAdj_outV_t hs)
      hs.oc_ne_ot (hs.fc_ne_outV c) (hs.ft_ne_outV t) (hs.ft_ne_outV c) b,
    coreWeight]
  ring

/-! ## The summand with the output bits explicit -/

omit hs in
/-- The summand of the entry identity with the output bits `x`, `y` explicit:
    the pinning away from the outputs, the core weight, and the two output
    edges read at `x` and `y`. -/
noncomputable def removeEdgeTerm (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices)
    (i j : Fin (2 ^ n)) (x y : Fin 2) (b : Fin g.totalVertices → Fin 2) : ℂ :=
  if compatAway g c t i j b then
    coreWeight g c t fc ft b * (hadamardMatrix x (b fc) * hadamardMatrix y (b ft))
  else 0

/-- `removeEdgeTerm` does not read the output bits. -/
lemma removeEdgeTerm_congr (i j : Fin (2 ^ n)) (x y : Fin 2)
    (b b' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, z ≠ outV g c → z ≠ outV g t → b z = b' z) :
    removeEdgeTerm g c t fc ft i j x y b = removeEdgeTerm g c t fc ft i j x y b' := by
  have hA : compatAway g c t i j b ↔ compatAway g c t i j b' :=
    compatAway_congr g c t i j b b' fun z _ h1 h2 => h z h1 h2
  unfold removeEdgeTerm
  rw [coreWeight_congr g c t fc ft b b' h, h fc (hs.fc_ne_outV c) (hs.fc_ne_outV t),
    h ft (hs.ft_ne_outV c) (hs.ft_ne_outV t)]
  by_cases hb : compatAway g c t i j b
  · rw [ite_eq_left hb, ite_eq_left (hA.mp hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (hA.mpr h'))]

lemma removeEdgeTerm_flip (i j : Fin (2 ^ n)) (x y : Fin 2) (v : Fin g.totalVertices)
    (hv : v = outV g c ∨ v = outV g t) (b : Fin g.totalVertices → Fin 2) :
    removeEdgeTerm g c t fc ft i j x y (flipAt g v b) = removeEdgeTerm g c t fc ft i j x y b :=
  removeEdgeTerm_congr hs i j x y _ b fun z h1 h2 =>
    flipAt_of_ne g v b (by rcases hv with rfl | rfl; exact h1; exact h2)

/-- The entries of the graph after the deletion with the two output bits
    pinned through the row index. -/
lemma graphDenote_removeEdge_setBit (i j : Fin (2 ^ n)) (x y : Fin 2) :
    graphDenote (g.removeEdge fc ft)
        (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j
      = ∑ b : Fin g.totalVertices → Fin 2,
          if b (outV g t) = y ∧ b (outV g c) = x then removeEdgeTerm g c t fc ft i j x y b
          else 0 := by
  show ∑ b : Fin g.totalVertices → Fin 2,
    (if compatible (g.removeEdge fc ft)
        (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j b
      then (1 : ℂ) else 0) * assignWeight (g.removeEdge fc ft) b = _
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [assignWeight_removeEdge_eq hs b]
  unfold removeEdgeTerm
  by_cases hc : compatible (g.removeEdge fc ft)
      (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j b
  · obtain ⟨hot, hoc, hA⟩ := (compatible_setBit_iff g c t hs.hct i j x y b).mp hc
    rw [ite_eq_left hc, one_mul, ite_eq_left ⟨hot, hoc⟩, ite_eq_left hA, hoc, hot]
  · rw [ite_eq_right hc, zero_mul]
    by_cases hp : b (outV g t) = y ∧ b (outV g c) = x
    · rw [ite_eq_left hp, ite_eq_right]
      intro hA
      exact hc ((compatible_setBit_iff g c t hs.hct i j x y b).mpr ⟨hp.1, hp.2, hA⟩)
    · rw [ite_eq_right hp]

/-! ## The entry identity -/

/-- The `(i, j)` entry: the graph before the deletion is the gate applied to the
    graph after it. -/
theorem graphDenote_removeEdge_entry (i j : Fin (2 ^ n)) :
    graphDenote g i j =
      (CatCrypt.Quantum.QCircuit.embedGate2 n c t (Builder.crossGate * hhGate) hs.hct
        * graphDenote (g.removeEdge fc ft)) i j := by
  have hpin : ∀ x y : Fin 2,
      (∑ b : Fin g.totalVertices → Fin 2,
          if b (outV g t) = y ∧ b (outV g c) = x then removeEdgeTerm g c t fc ft i j x y b
          else 0)
        = ∑ b : Fin g.totalVertices → Fin 2,
          if b (outV g t) = bitOf i.val (inVtx t) ∧ b (outV g c) = bitOf i.val (inVtx c) then
            removeEdgeTerm g c t fc ft i j x y b
          else 0 :=
    fun x y => sum_pin_transfer g (outV g c) (outV g t) hs.oc_ne_ot
      (removeEdgeTerm g c t fc ft i j x y)
      (fun b => removeEdgeTerm_flip hs i j x y _ (Or.inl rfl) b)
      (fun b => removeEdgeTerm_flip hs i j x y _ (Or.inr rfl) b) x y
      (bitOf i.val (inVtx c)) (bitOf i.val (inVtx t))
  have hcontr : ∀ (W : ℂ) (p q : Fin 2),
      (∑ x : Fin 2, ∑ y : Fin 2,
          (Builder.crossGate * hhGate)
              ⟨(bitOf i.val (inVtx c)).val * 2 + (bitOf i.val (inVtx t)).val, by omega⟩
              ⟨x.val * 2 + y.val, by omega⟩ *
            (W * (hadamardMatrix x p * hadamardMatrix y q)))
        = W * (hadamardMatrix p q *
            (hadamardMatrix (bitOf i.val (inVtx c)) p * hadamardMatrix (bitOf i.val (inVtx t)) q)) := by
    intro W p q
    rw [← sum_crossGate_mul_hhGate (bitOf i.val (inVtx c)) (bitOf i.val (inVtx t)) p q]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [Builder.embedGate2_mul_apply]
  simp only [graphDenote_removeEdge_setBit hs i j, hpin]
  rw [sum_sum_mul_sum]
  show ∑ b : Fin g.totalVertices → Fin 2,
    (if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b = _
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : compatible g i j b
  · obtain ⟨hA, hoc, hot⟩ := (compatible_iff_away g c t i j b).mp hc
    rw [ite_eq_left hc, one_mul, assignWeight_eq_coreWeight hs b]
    simp only [removeEdgeTerm, ite_eq_left (And.intro hot hoc), ite_eq_left hA, hcontr]
    rw [hoc, hot]
    ring
  · rw [ite_eq_right hc, zero_mul]
    symm
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hp : b (outV g t) = bitOf i.val (inVtx t) ∧ b (outV g c) = bitOf i.val (inVtx c)
    · rw [ite_eq_left hp]
      unfold removeEdgeTerm
      rw [ite_eq_right (fun hA => hc ((compatible_iff_away g c t i j b).mpr ⟨hA, hp.2, hp.1⟩)),
        mul_zero]
    · rw [ite_eq_right hp, mul_zero]

end Site

/-- **Removing the edge between two frontier spiders.** `fc`, `ft` are the
    frontier spiders of wires `c`, `t`, joined by an edge; `removeEdge` deletes
    that edge. The graph before denotes `crossGate * hhGate` on the two wires
    applied to the graph after; the matrix is `(√2)⁻¹ · (H ⊗ H) · CZ · (H ⊗ H)`. -/
theorem graphDenote_removeEdge_eq (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (hadj : g.adj fc ft = true)
    (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) :
    graphDenote g = CatCrypt.Quantum.QCircuit.embedGate2 n c t (Builder.crossGate * hhGate) hct
      * graphDenote (g.removeEdge fc ft) := by
  have hs : IsEdgeSite g c t fc ft := ⟨hct, hfc, hft, hne, hadj, houtc, houtt⟩
  ext i j
  exact graphDenote_removeEdge_entry hs i j

/-- `graphDenote_removeEdge_eq` in the scalar-existential form the other frontier
    rewrites take; the scalar is `1`. -/
theorem graphDenote_removeEdge (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hft : g.isInterior ft) (hne : fc ≠ ft)
    (hadj : g.adj fc ft = true)
    (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft) :
    ∃ k : ℂ, k ≠ 0 ∧
      graphDenote g = k • (CatCrypt.Quantum.QCircuit.embedGate2 n c t (Builder.crossGate * hhGate) hct
        * graphDenote (g.removeEdge fc ft)) :=
  ⟨1, one_ne_zero, by
    rw [one_smul]
    exact graphDenote_removeEdge_eq g c t hct fc ft hfc hft hne hadj houtc houtt⟩

end CatCrypt.Quantum.ZXGraph
