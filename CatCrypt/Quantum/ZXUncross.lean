/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtractDefs

/-!
# Removing two joined frontier spiders

`uncross g c t fc ft wc wt` isolates the frontier spiders `fc`, `ft` of wires
`c`, `t` and joins each output to its spider's remaining neighbour. When the
two spiders are joined, at phase `0`, and each has exactly that one further
neighbour, the graph before the rewrite denotes `crossGate` on the two wires
applied to the graph after it, up to the scalar `4⁻¹`: this is the converse of
`Builder.graphDenote_appendCross` for spiders at arbitrary indices.

## Proof shape

An assignment's weight splits into the part away from the four vertices
`outV c`, `outV t`, `fc`, `ft` (`crossRest`) and the Hadamard factors of the
edges at them; `edgeProdAvoiding_insert` peels one vertex's edges off the edge
product. The output bits are pinned by the row index and the two spider bits
are free; exchanging each spider's bit with its output's (`crossSwap`) turns
the sum into the one `embedGate2_mul_apply` produces, in which the spider bits
are free and unread, so they contribute the factor `4`.

## Main results

* `edgeProdAvoiding_insert` — peeling one vertex off the edge product.
* `sum_eq_two_mul_sum_bit` — summing out a bit the summand does not read.
* `graphDenote_uncross` — the denotation identity, with the scalar `4⁻¹`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

-- `uncross` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets `Fin g.totalVertices` and `Fin (uncross g …).totalVertices` be
-- identified.
attribute [local implicit_reducible] uncross

/-! ## Products of indicators -/

lemma prod_ite_iff_none {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℂ) (h : ∀ z, ¬ P z) :
    (∏ z, if P z then f z else 1) = 1 :=
  Finset.prod_eq_one fun z _ => ite_eq_right (h z)

lemma prod_ite_iff_one {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (f : α → ℂ) (a : α) (h : ∀ z, P z ↔ z = a) :
    (∏ z, if P z then f z else 1) = f a := by
  rw [Finset.prod_congr rfl (fun z _ => if_congr (h z) rfl rfl), Fintype.prod_ite_eq']

lemma prod_ite_iff_two {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (f : α → ℂ) (a a' : α) (haa : a ≠ a')
    (h : ∀ z, P z ↔ (z = a ∨ z = a')) :
    (∏ z, if P z then f z else 1) = f a * f a' := by
  rw [Finset.prod_congr rfl (fun z _ => if_congr (h z) rfl rfl)]
  rw [show (∏ z, if z = a ∨ z = a' then f z else 1)
      = ∏ z, (if z = a then f z else 1) * (if z = a' then f z else 1) from
    Finset.prod_congr rfl fun z _ => by
      by_cases hz : z = a
      · subst hz; rw [ite_eq_left (Or.inl rfl), ite_eq_left rfl, ite_eq_right haa, mul_one]
      · by_cases hz' : z = a'
        · subst hz'; rw [ite_eq_left (Or.inr rfl), ite_eq_right hz, ite_eq_left rfl, one_mul]
        · rw [ite_eq_right (by tauto), ite_eq_right hz, ite_eq_right hz', mul_one]]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_eq']

/-! ## The edge product away from a set of vertices

The edge product is stated over an adjacency function on `Fin N` rather than a
graph, so that the products of `g` and of `uncross g …`, whose vertex types are
equal only by unfolding, are both indexed by `Fin g.totalVertices`. -/

/-- The Hadamard-edge factor of an ordered pair under an adjacency function:
    `edgeFactor` with the graph replaced by its adjacency. -/
noncomputable def pairFactor {N : ℕ} (adj : Fin N → Fin N → Bool) (b : Fin N → Fin 2)
    (p : Fin N × Fin N) : ℂ :=
  if p.1.val < p.2.val ∧ adj p.1 p.2 = true then hadamardMatrix (b p.1) (b p.2) else 1

lemma edgeFactor_eq_pairFactor {m : ℕ} (g : ZXGraph m n) (b : Fin g.totalVertices → Fin 2)
    (p : Fin g.totalVertices × Fin g.totalVertices) :
    edgeFactor g b p = pairFactor (N := g.totalVertices) g.adj b p := rfl

lemma pairFactor_of_not_lt {N : ℕ} (adj : Fin N → Fin N → Bool) (b : Fin N → Fin 2)
    (p : Fin N × Fin N) (h : ¬ p.1.val < p.2.val) : pairFactor adj b p = 1 :=
  ite_eq_right fun hc => h hc.1

lemma pairFactor_congr {N : ℕ} (adj : Fin N → Fin N → Bool) (b b' : Fin N → Fin 2)
    (p : Fin N × Fin N) (h1 : b p.1 = b' p.1) (h2 : b p.2 = b' p.2) :
    pairFactor adj b p = pairFactor adj b' p := by
  simp only [pairFactor, h1, h2]

/-- The product of the edge factors over the ordered pairs avoiding `S`. -/
noncomputable def edgeProdAvoiding {N : ℕ} (adj : Fin N → Fin N → Bool) (S : Finset (Fin N))
    (b : Fin N → Fin 2) : ℂ :=
  ∏ p : Fin N × Fin N, if p.1 ∈ S ∨ p.2 ∈ S then 1 else pairFactor adj b p

lemma edgeProdAvoiding_empty {N : ℕ} (adj : Fin N → Fin N → Bool) (b : Fin N → Fin 2) :
    edgeProdAvoiding adj ∅ b = ∏ p, pairFactor adj b p := by
  simp [edgeProdAvoiding]

/-- The two ordered pairs on an edge at `u` contribute one Hadamard entry. -/
lemma pairFactor_mul_pairFactor_swap {N : ℕ} (adj : Fin N → Fin N → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (b : Fin N → Fin 2) (u z : Fin N) (hz : z ≠ u) :
    pairFactor adj b (u, z) * pairFactor adj b (z, u)
      = if adj u z = true then hadamardMatrix (b u) (b z) else 1 := by
  have hne : u.val ≠ z.val := fun h => hz (Fin.ext h.symm)
  simp only [pairFactor]
  by_cases hadj : adj u z = true
  · rw [ite_eq_left hadj]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left ⟨hlt, hadj⟩, ite_eq_right (fun h => absurd h.1 (by omega)), mul_one]
    · rw [ite_eq_right (fun h => absurd h.1 (by omega)), ite_eq_left ⟨hgt, by rw [hsymm]; exact hadj⟩,
        one_mul, hadamardMatrix_symm]
  · have hadj' : ¬ adj z u = true := by rw [hsymm]; exact hadj
    rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.2), ite_eq_right (fun h => hadj' h.2), mul_one]

/-- Peeling one vertex off the edge product: the pairs avoiding `S` are those
    avoiding `insert u S` together with the edges at `u` into the rest. -/
lemma edgeProdAvoiding_insert {N : ℕ} (adj : Fin N → Fin N → Bool)
    (hsymm : ∀ i j, adj i j = adj j i) (S : Finset (Fin N)) (u : Fin N) (hu : u ∉ S)
    (b : Fin N → Fin 2) :
    edgeProdAvoiding adj S b
      = edgeProdAvoiding adj (insert u S) b *
        ∏ z, if z ∉ insert u S ∧ adj u z = true then hadamardMatrix (b u) (b z) else 1 := by
  have hpt : ∀ p : Fin N × Fin N,
      (if p.1 ∈ S ∨ p.2 ∈ S then (1 : ℂ) else pairFactor adj b p)
        = (if p.1 ∈ insert u S ∨ p.2 ∈ insert u S then 1 else pairFactor adj b p) *
          ((if p.1 = u ∧ p.2 ∉ insert u S then pairFactor adj b p else 1) *
            (if p.2 = u ∧ p.1 ∉ insert u S then pairFactor adj b p else 1)) := by
    intro p
    by_cases h1 : p.1 ∈ S
    · rw [ite_eq_left (Or.inl h1), ite_eq_left (Or.inl (Finset.mem_insert_of_mem h1)),
        ite_eq_right (show ¬ (p.1 = u ∧ p.2 ∉ insert u S) from fun h => hu (h.1 ▸ h1)),
        ite_eq_right (show ¬ (p.2 = u ∧ p.1 ∉ insert u S) from
          fun h => h.2 (Finset.mem_insert_of_mem h1))]
      ring
    · by_cases h2 : p.2 ∈ S
      · rw [ite_eq_left (Or.inr h2), ite_eq_left (Or.inr (Finset.mem_insert_of_mem h2)),
          ite_eq_right (show ¬ (p.1 = u ∧ p.2 ∉ insert u S) from
            fun h => h.2 (Finset.mem_insert_of_mem h2)),
          ite_eq_right (show ¬ (p.2 = u ∧ p.1 ∉ insert u S) from fun h => hu (h.1 ▸ h2))]
        ring
      · rw [ite_eq_right (by tauto)]
        by_cases hp1 : p.1 = u
        · by_cases hp2 : p.2 = u
          · rw [ite_eq_left (Or.inl (by rw [hp1]; exact Finset.mem_insert_self u S)),
              ite_eq_right (fun h => h.2 (by rw [hp2]; exact Finset.mem_insert_self u S)),
              ite_eq_right (fun h => h.2 (by rw [hp1]; exact Finset.mem_insert_self u S)),
              pairFactor_of_not_lt adj b p (by rw [hp1, hp2]; exact lt_irrefl _)]
            ring
          · have hp2' : p.2 ∉ insert u S := by
              rw [Finset.mem_insert]; tauto
            rw [ite_eq_left (Or.inl (by rw [hp1]; exact Finset.mem_insert_self u S)),
              ite_eq_left ⟨hp1, hp2'⟩, ite_eq_right (fun h => hp2 h.1)]
            ring
        · have hp1' : p.1 ∉ insert u S := by
            rw [Finset.mem_insert]; tauto
          by_cases hp2 : p.2 = u
          · rw [ite_eq_left (Or.inr (by rw [hp2]; exact Finset.mem_insert_self u S)),
              ite_eq_right (fun h => hp1 h.1), ite_eq_left ⟨hp2, hp1'⟩]
            ring
          · have hp2' : p.2 ∉ insert u S := by
              rw [Finset.mem_insert]; tauto
            rw [ite_eq_right (by tauto), ite_eq_right (fun h => hp1 h.1), ite_eq_right (fun h => hp2 h.1)]
            ring
  have hrow : (∏ p : Fin N × Fin N,
        if p.1 = u ∧ p.2 ∉ insert u S then pairFactor adj b p else 1)
      = ∏ z, if z ∉ insert u S then pairFactor adj b (u, z) else 1 := by
    rw [Fintype.prod_prod_type]
    rw [show (∏ x, ∏ y, if x = u ∧ y ∉ insert u S then pairFactor adj b (x, y) else 1)
        = ∏ x, if x = u then ∏ y, (if y ∉ insert u S then pairFactor adj b (x, y) else 1)
          else 1 from
      Finset.prod_congr rfl fun x _ => by
        by_cases hx : x = u
        · rw [ite_eq_left hx]
          exact Finset.prod_congr rfl fun y _ => by simp only [hx, true_and]
        · rw [ite_eq_right hx]
          exact Finset.prod_eq_one fun y _ => ite_eq_right (fun h => hx h.1)]
    rw [Fintype.prod_ite_eq']
  have hcol : (∏ p : Fin N × Fin N,
        if p.2 = u ∧ p.1 ∉ insert u S then pairFactor adj b p else 1)
      = ∏ z, if z ∉ insert u S then pairFactor adj b (z, u) else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hx : x ∉ insert u S
    · rw [ite_eq_left hx]
      rw [show (∏ y, if y = u ∧ x ∉ insert u S then pairFactor adj b (x, y) else 1)
          = ∏ y, if y = u then pairFactor adj b (x, y) else 1 from
        Finset.prod_congr rfl fun y _ => by simp only [hx, not_false_eq_true, and_true]]
      rw [Fintype.prod_ite_eq']
    · rw [ite_eq_right hx]
      exact Finset.prod_eq_one fun y _ => ite_eq_right (fun h => hx h.2)
  rw [edgeProdAvoiding, edgeProdAvoiding, Finset.prod_congr rfl (fun p _ => hpt p),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, hrow, hcol, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases hz : z ∉ insert u S
  · have hzu : z ≠ u := fun h => hz (h ▸ Finset.mem_insert_self u S)
    rw [ite_eq_left hz, ite_eq_left hz, pairFactor_mul_pairFactor_swap adj hsymm b u z hzu]
    by_cases hadj : adj u z = true
    · rw [ite_eq_left hadj, ite_eq_left ⟨hz, hadj⟩]
    · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj h.2)]
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right (fun h => hz h.1), mul_one]

/-- The edge product avoiding `S` reads only the bits outside `S`. -/
lemma edgeProdAvoiding_congr {N : ℕ} (adj : Fin N → Fin N → Bool) (S : Finset (Fin N))
    (b b' : Fin N → Fin 2) (h : ∀ z, z ∉ S → b z = b' z) :
    edgeProdAvoiding adj S b = edgeProdAvoiding adj S b' := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ S ∨ p.2 ∈ S
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp]
    exact pairFactor_congr adj b b' p (h _ (fun h1 => hp (Or.inl h1)))
      (h _ (fun h2 => hp (Or.inr h2)))

/-! ## Summing over a free bit -/

lemma ne_iff_bitFlip_eq (y x : Fin 2) : (y ≠ x) ↔ bitFlip y = x := by
  revert x y; decide

/-- A sum over assignments whose summand ignores the bit at `v` is twice the
    sum over the assignments fixing that bit. -/
lemma sum_eq_two_mul_sum_bit {m : ℕ} (g : ZXGraph m n) (v : Fin g.totalVertices) (x : Fin 2)
    (T : (Fin g.totalVertices → Fin 2) → ℂ) (hT : ∀ b, T (flipAt g v b) = T b) :
    ∑ b, T b = 2 * ∑ b, (if b v = x then T b else 0) := by
  have hsplit : ∀ b, T b = (if b v = x then T b else 0) + (if b v ≠ x then T b else 0) := by
    intro b
    by_cases h : b v = x
    · rw [ite_eq_left h, ite_eq_right (fun h' => h' h), add_zero]
    · rw [ite_eq_right h, ite_eq_left h, zero_add]
  have hflip : ∀ b : Fin g.totalVertices → Fin 2,
      (if b v ≠ x then T b else 0)
        = (if (flipAt g v b) v = x then T (flipAt g v b) else 0) := by
    intro b
    rw [flipAt_self, hT]
    by_cases h : b v ≠ x
    · rw [ite_eq_left h, ite_eq_left ((ne_iff_bitFlip_eq _ _).mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((ne_iff_bitFlip_eq _ _).mpr h'))]
  rw [Finset.sum_congr rfl (fun b _ => hsplit b), Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun b _ => hflip b),
    Equiv.sum_comp (flipAt g v) (fun b => if b v = x then T b else 0)]
  ring

/-- Collapsing two summed bits against the indicator pinning them. -/
lemma sum_collapse_two_bits {N : ℕ} (G : Fin 2 → Fin 2 → ℂ) (F : (Fin N → Fin 2) → ℂ)
    (A : (Fin N → Fin 2) → Prop) [DecidablePred A] (u v : Fin N) :
    (∑ x : Fin 2, ∑ y : Fin 2, G x y * ∑ b, (if b v = y ∧ b u = x ∧ A b then F b else 0))
      = ∑ b, if A b then G (b u) (b v) * F b else 0 := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mul_ite, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fintype.sum_ite_eq]

/-! ## A pair of frontier spiders -/

/-- `fc` and `ft` are distinct interior vertices, and each is the only neighbour of the
    output of wire `c` resp. `t`. -/
structure IsFrontPair (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices) : Prop where
  hct : c ≠ t
  interior_c : g.isInterior fc
  interior_t : g.isInterior ft
  ne : fc ≠ ft
  out_c : ∀ z, g.adj (outV g c) z = true ↔ z = fc
  out_t : ∀ z, g.adj (outV g t) z = true ↔ z = ft

namespace IsFrontPair

variable {g : ZXGraph n n} {c t : Fin n} {fc ft : Fin g.totalVertices}
  (hs : IsFrontPair g c t fc ft)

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

end IsFrontPair

/-! ## A cross site -/

/-- The shape `uncross` reverses: `fc` and `ft` are the frontier spiders of wires
    `c` and `t`, at phase `0`, joined to each other, and each has exactly one
    further neighbour (`wc`, `wt`). -/
structure IsCrossSite (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices) : Prop
    extends IsFrontPair g c t fc ft where
  phase_c : g.phase (interiorIndex g fc interior_c) = 0
  phase_t : g.phase (interiorIndex g ft interior_t) = 0
  wc_ne : wc ≠ fc ∧ wc ≠ ft ∧ wc ≠ outV g c
  wt_ne : wt ≠ fc ∧ wt ≠ ft ∧ wt ≠ outV g t
  nbr_c : ∀ z, g.adj fc z = true ↔ (z = outV g c ∨ z = wc ∨ z = ft)
  nbr_t : ∀ z, g.adj ft z = true ↔ (z = outV g t ∨ z = wt ∨ z = fc)

namespace IsCrossSite

variable {g : ZXGraph n n} {c t : Fin n} {fc ft wc wt : Fin g.totalVertices}
  (hs : IsCrossSite g c t fc ft wc wt)

include hs

lemma wc_ne_ot : wc ≠ outV g t := by
  intro h
  have h1 : g.adj fc wc = true := (hs.nbr_c wc).mpr (Or.inr (Or.inl rfl))
  rw [h, g.adj_symm] at h1
  exact hs.ne ((hs.out_t fc).mp h1)

lemma wt_ne_oc : wt ≠ outV g c := by
  intro h
  have h1 : g.adj ft wt = true := (hs.nbr_t wt).mpr (Or.inr (Or.inl rfl))
  rw [h, g.adj_symm] at h1
  exact hs.ne.symm ((hs.out_c ft).mp h1)

end IsCrossSite

/-! ## The rewritten graph -/

@[simp] lemma uncross_adj (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt i j : Fin g.totalVertices) :
    (uncross g c t fc ft wc wt).adj i j = uncrossAdj g c t fc ft wc wt i j := rfl

lemma uncross_phase (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices)
    (i : Fin g.numInterior) :
    (uncross g c t fc ft wc wt).phase i =
      if n + n + i.val = fc.val ∨ n + n + i.val = ft.val then 0 else g.phase i := rfl

/-- The four vertices the rewrite touches. -/
def crossVerts (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices) :
    Finset (Fin g.totalVertices) :=
  insert ft (insert fc (insert (outV g t) {outV g c}))

lemma mem_crossVerts (g : ZXGraph n n) (c t : Fin n) (fc ft z : Fin g.totalVertices) :
    z ∈ crossVerts g c t fc ft ↔ (z = ft ∨ z = fc ∨ z = outV g t ∨ z = outV g c) := by
  simp only [crossVerts, Finset.mem_insert, Finset.mem_singleton]

section Site

variable {g : ZXGraph n n} {c t : Fin n} {fc ft wc wt : Fin g.totalVertices}
  (hs : IsCrossSite g c t fc ft wc wt)

include hs

lemma uncrossAdj_outV_c (z : Fin g.totalVertices) :
    uncrossAdj g c t fc ft wc wt (outV g c) z = true ↔ z = wc := by
  unfold uncrossAdj
  split_ifs with h1 h2
  · simp only [false_iff]
    intro hz
    rcases h1 with h | h | h | h | h
    · exact hs.outV_ne_fc c h
    · exact hs.wc_ne.1 (hz ▸ h)
    · exact hs.outV_ne_ft c h
    · exact hs.wc_ne.2.1 (hz ▸ h)
    · exact hs.wc_ne.2.2 (hz ▸ h.symm)
  · simp only [true_iff]
    rcases h2 with h | h | h | h
    · exact h.2
    · exact absurd h.1.symm hs.wc_ne.2.2
    · exact absurd h.1 hs.oc_ne_ot
    · exact absurd h.1.symm hs.wt_ne_oc
  · rw [hs.out_c z]
    constructor
    · intro h; exact absurd (Or.inr (Or.inl h)) h1
    · intro h; exact absurd (Or.inl ⟨rfl, h⟩) h2

lemma uncrossAdj_outV_t (z : Fin g.totalVertices) :
    uncrossAdj g c t fc ft wc wt (outV g t) z = true ↔ z = wt := by
  unfold uncrossAdj
  split_ifs with h1 h2
  · simp only [false_iff]
    intro hz
    rcases h1 with h | h | h | h | h
    · exact hs.outV_ne_fc t h
    · exact hs.wt_ne.1 (hz ▸ h)
    · exact hs.outV_ne_ft t h
    · exact hs.wt_ne.2.1 (hz ▸ h)
    · exact hs.wt_ne.2.2 (hz ▸ h.symm)
  · simp only [true_iff]
    rcases h2 with h | h | h | h
    · exact absurd h.1 hs.oc_ne_ot.symm
    · exact absurd h.1.symm hs.wc_ne_ot
    · exact h.2
    · exact absurd h.1.symm hs.wt_ne.2.2
  · rw [hs.out_t z]
    constructor
    · intro h; exact absurd (Or.inr (Or.inr (Or.inr (Or.inl h)))) h1
    · intro h; exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) h2

omit hs in
lemma uncrossAdj_fc (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt z : Fin g.totalVertices) :
    uncrossAdj g c t fc ft wc wt fc z = false := by
  unfold uncrossAdj
  rw [ite_eq_left (Or.inl rfl)]

omit hs in
lemma uncrossAdj_ft (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt z : Fin g.totalVertices) :
    uncrossAdj g c t fc ft wc wt ft z = false := by
  unfold uncrossAdj
  rw [ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]

omit hs in
lemma uncrossAdj_of_notMem (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices)
    (i j : Fin g.totalVertices) (hi : i ∉ crossVerts g c t fc ft)
    (hj : j ∉ crossVerts g c t fc ft) :
    uncrossAdj g c t fc ft wc wt i j = g.adj i j := by
  rw [mem_crossVerts] at hi hj
  unfold uncrossAdj
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), g.adj_irrefl]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-- The spider weights are unchanged: the two spiders are reset to the phase
    `0` they already carry. -/
lemma vertexWeight_uncross (b : Fin g.totalVertices → Fin 2) (v : Fin g.totalVertices) :
    vertexWeight (uncross g c t fc ft wc wt) b v = vertexWeight g b v := by
  by_cases hv : g.isInterior v
  · have hge : v.val ≥ n + n := hv
    have hu : vertexWeight (uncross g c t fc ft wc wt) b v =
        if b v = 1 then
          Complex.exp (Complex.I * ((uncross g c t fc ft wc wt).phase (interiorIndex g v hv) : ℂ))
        else 1 := by
      simp only [vertexWeight, uncross_numInterior, dite_eq_left hge]
      rfl
    rw [hu, vertexWeight_interior g b hv, uncross_phase, interiorIndex_val g hv]
    by_cases hfix : v.val = fc.val ∨ v.val = ft.val
    · rw [ite_eq_left hfix]
      have hph : g.phase (interiorIndex g v hv) = 0 := by
        rcases hfix with h | h
        · have heq : interiorIndex g v hv = interiorIndex g fc hs.interior_c := by
            apply Fin.ext; simp only [interiorIndex]; omega
          rw [heq, hs.phase_c]
        · have heq : interiorIndex g v hv = interiorIndex g ft hs.interior_t := by
            apply Fin.ext; simp only [interiorIndex]; omega
          rw [heq, hs.phase_t]
      rw [hph]
    · rw [ite_eq_right hfix]
  · have hge : ¬ v.val ≥ n + n := hv
    simp only [vertexWeight, uncross_numInterior, dite_eq_right hge]

lemma vertexProd_uncross (b : Fin g.totalVertices → Fin 2) :
    (∏ v, vertexWeight (uncross g c t fc ft wc wt) b v) = ∏ v, vertexWeight g b v :=
  Finset.prod_congr rfl fun v _ => vertexWeight_uncross hs b v

/-! ## The weight away from the four vertices -/

omit hs in
/-- The part of an assignment's weight that reads none of the four vertices:
    the spider weights (the four are all `1`) and the edges avoiding them. -/
noncomputable def crossRest (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ v, vertexWeight g b v) *
    edgeProdAvoiding (N := g.totalVertices) g.adj (crossVerts g c t fc ft) b

lemma vertexProd_congr_four (b b' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, z ≠ outV g c → z ≠ outV g t → z ≠ fc → z ≠ ft → b z = b' z) :
    (∏ v, vertexWeight g b v) = ∏ v, vertexWeight g b' v := by
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h1 : v = outV g c
  · rw [h1, vertexWeight_boundary g b (not_isInterior_outV g c),
      vertexWeight_boundary g b' (not_isInterior_outV g c)]
  by_cases h2 : v = outV g t
  · rw [h2, vertexWeight_boundary g b (not_isInterior_outV g t),
      vertexWeight_boundary g b' (not_isInterior_outV g t)]
  by_cases h3 : v = fc
  · rw [h3, vertexWeight_phase_zero g fc hs.interior_c hs.phase_c b,
      vertexWeight_phase_zero g fc hs.interior_c hs.phase_c b']
  by_cases h4 : v = ft
  · rw [h4, vertexWeight_phase_zero g ft hs.interior_t hs.phase_t b,
      vertexWeight_phase_zero g ft hs.interior_t hs.phase_t b']
  exact vertexWeight_congr g b b' v (h v h1 h2 h3 h4)

lemma restWeight_congr (b b' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, z ≠ outV g c → z ≠ outV g t → z ≠ fc → z ≠ ft → b z = b' z) :
    crossRest g c t fc ft b = crossRest g c t fc ft b' := by
  unfold crossRest
  rw [vertexProd_congr_four hs b b' h,
    edgeProdAvoiding_congr (N := g.totalVertices) g.adj _ b b' (fun z hz => by
      rw [mem_crossVerts] at hz
      exact h z (fun e => hz (Or.inr (Or.inr (Or.inr e))))
        (fun e => hz (Or.inr (Or.inr (Or.inl e))))
        (fun e => hz (Or.inr (Or.inl e))) (fun e => hz (Or.inl e)))]

lemma fc_notMem : fc ∉ insert (outV g t) ({outV g c} : Finset (Fin g.totalVertices)) := by
  rw [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h)
  · exact hs.fc_ne_outV t h
  · exact hs.fc_ne_outV c h

lemma ft_notMem :
    ft ∉ insert fc (insert (outV g t) ({outV g c} : Finset (Fin g.totalVertices))) := by
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h)
  · exact hs.ne h.symm
  · exact hs.ft_ne_outV t h
  · exact hs.ft_ne_outV c h

/-- The weight of an assignment on the graph before the rewrite: the rest,
    and the five edges at the two spiders. -/
lemma assignWeight_eq_crossRest (b : Fin g.totalVertices → Fin 2) :
    assignWeight g b = crossRest g c t fc ft b *
      (hadamardMatrix (b (outV g c)) (b fc) *
        (hadamardMatrix (b (outV g t)) (b ft) *
          (hadamardMatrix (b fc) (b wc) * hadamardMatrix (b fc) (b ft) *
            hadamardMatrix (b ft) (b wt)))) := by
  have h0 : edgeProdAvoiding (N := g.totalVertices) g.adj ∅ b
      = edgeProdAvoiding (N := g.totalVertices) g.adj {outV g c} b *
        hadamardMatrix (b (outV g c)) (b fc) := by
    rw [edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm ∅ (outV g c)
      (Finset.notMem_empty _) b, Finset.insert_empty]
    congr 1
    refine prod_ite_iff_one _ _ fc fun z => ?_
    rw [Finset.mem_singleton, hs.out_c z]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; exact hs.fc_ne_outV c
  have h1 : edgeProdAvoiding (N := g.totalVertices) g.adj {outV g c} b
      = edgeProdAvoiding (N := g.totalVertices) g.adj (insert (outV g t) {outV g c}) b *
        hadamardMatrix (b (outV g t)) (b ft) := by
    rw [edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm _ (outV g t)
      (by rw [Finset.mem_singleton]; exact hs.oc_ne_ot.symm) b]
    congr 1
    refine prod_ite_iff_one _ _ ft fun z => ?_
    rw [Finset.mem_insert, Finset.mem_singleton, hs.out_t z]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]
      rintro (h' | h')
      · exact hs.ft_ne_outV t h'
      · exact hs.ft_ne_outV c h'
  have h2 : edgeProdAvoiding (N := g.totalVertices) g.adj (insert (outV g t) {outV g c}) b
      = edgeProdAvoiding (N := g.totalVertices) g.adj (insert fc (insert (outV g t) {outV g c})) b *
        (hadamardMatrix (b fc) (b wc) * hadamardMatrix (b fc) (b ft)) := by
    rw [edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm _ fc (fc_notMem hs) b]
    congr 1
    refine prod_ite_iff_two _ _ wc ft hs.wc_ne.2.1 fun z => ?_
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, hs.nbr_c z]
    constructor
    · rintro ⟨hn, h | h | h⟩
      · exact absurd (Or.inr (Or.inr h)) hn
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · rw [h]
        refine ⟨?_, Or.inr (Or.inl rfl)⟩
        rintro (h' | h' | h')
        · exact hs.wc_ne.1 h'
        · exact hs.wc_ne_ot h'
        · exact hs.wc_ne.2.2 h'
      · rw [h]
        refine ⟨?_, Or.inr (Or.inr rfl)⟩
        rintro (h' | h' | h')
        · exact hs.ne h'.symm
        · exact hs.ft_ne_outV t h'
        · exact hs.ft_ne_outV c h'
  have h3 : edgeProdAvoiding (N := g.totalVertices) g.adj
        (insert fc (insert (outV g t) {outV g c})) b
      = edgeProdAvoiding (N := g.totalVertices) g.adj (crossVerts g c t fc ft) b *
        hadamardMatrix (b ft) (b wt) := by
    unfold crossVerts
    rw [edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm _ ft (ft_notMem hs) b]
    congr 1
    refine prod_ite_iff_one _ _ wt fun z => ?_
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      hs.nbr_t z]
    constructor
    · rintro ⟨hn, h | h | h⟩
      · exact absurd (Or.inr (Or.inr (Or.inl h))) hn
      · exact h
      · exact absurd (Or.inr (Or.inl h)) hn
    · intro h
      rw [h]
      refine ⟨?_, Or.inr (Or.inl rfl)⟩
      rintro (h' | h' | h' | h')
      · exact hs.wt_ne.2.1 h'
      · exact hs.wt_ne.1 h'
      · exact hs.wt_ne.2.2 h'
      · exact hs.wt_ne_oc h'
  rw [assignWeight, Finset.prod_congr rfl (fun p _ => edgeFactor_eq_pairFactor g b p),
    ← edgeProdAvoiding_empty (N := g.totalVertices) g.adj b, h0, h1, h2, h3, crossRest]
  ring

omit hs in
/-- The edge product of the rewritten graph, indexed by the original vertex type. -/
lemma edgeProd_uncross (b : Fin g.totalVertices → Fin 2) :
    (∏ p, edgeFactor (uncross g c t fc ft wc wt) b p)
      = ∏ p : Fin g.totalVertices × Fin g.totalVertices,
          pairFactor (uncrossAdj g c t fc ft wc wt) b p := rfl

/-- The weight of an assignment on the graph after the rewrite: the rest, and
    the two new edges at the outputs. -/
lemma assignWeight_uncross_eq (b : Fin g.totalVertices → Fin 2) :
    assignWeight (uncross g c t fc ft wc wt) b = crossRest g c t fc ft b *
      (hadamardMatrix (b (outV g c)) (b wc) * hadamardMatrix (b (outV g t)) (b wt)) := by
  have h0 : edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) ∅ b
      = edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) {outV g c} b *
        hadamardMatrix (b (outV g c)) (b wc) := by
    rw [edgeProdAvoiding_insert (uncrossAdj g c t fc ft wc wt) (uncrossAdj_symm g c t fc ft wc wt)
      ∅ (outV g c) (Finset.notMem_empty _) b, Finset.insert_empty]
    congr 1
    refine prod_ite_iff_one _ _ wc fun z => ?_
    rw [Finset.mem_singleton, uncrossAdj_outV_c hs z]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]; exact hs.wc_ne.2.2
  have h1 : edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) {outV g c} b
      = edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) (insert (outV g t) {outV g c}) b *
        hadamardMatrix (b (outV g t)) (b wt) := by
    rw [edgeProdAvoiding_insert (uncrossAdj g c t fc ft wc wt) (uncrossAdj_symm g c t fc ft wc wt)
      _ (outV g t) (by rw [Finset.mem_singleton]; exact hs.oc_ne_ot.symm) b]
    congr 1
    refine prod_ite_iff_one _ _ wt fun z => ?_
    rw [Finset.mem_insert, Finset.mem_singleton, uncrossAdj_outV_t hs z]
    constructor
    · exact fun h => h.2
    · intro h; refine ⟨?_, h⟩; rw [h]
      rintro (h' | h')
      · exact hs.wt_ne.2.2 h'
      · exact hs.wt_ne_oc h'
  have h2 : edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) (insert (outV g t) {outV g c}) b
      = edgeProdAvoiding (uncrossAdj g c t fc ft wc wt)
          (insert fc (insert (outV g t) {outV g c})) b := by
    rw [edgeProdAvoiding_insert (uncrossAdj g c t fc ft wc wt) (uncrossAdj_symm g c t fc ft wc wt)
      _ fc (fc_notMem hs) b,
      prod_ite_iff_none _ _ (fun z => by
        rw [uncrossAdj_fc]; exact fun h => Bool.false_ne_true h.2), mul_one]
  have h3 : edgeProdAvoiding (uncrossAdj g c t fc ft wc wt)
        (insert fc (insert (outV g t) {outV g c})) b
      = edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) (crossVerts g c t fc ft) b := by
    unfold crossVerts
    rw [edgeProdAvoiding_insert (uncrossAdj g c t fc ft wc wt) (uncrossAdj_symm g c t fc ft wc wt)
      _ ft (ft_notMem hs) b,
      prod_ite_iff_none _ _ (fun z => by
        rw [uncrossAdj_ft]; exact fun h => Bool.false_ne_true h.2), mul_one]
  have h4 : edgeProdAvoiding (uncrossAdj g c t fc ft wc wt) (crossVerts g c t fc ft) b
      = edgeProdAvoiding (N := g.totalVertices) g.adj (crossVerts g c t fc ft) b := by
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p.1 ∈ crossVerts g c t fc ft ∨ p.2 ∈ crossVerts g c t fc ft
    · rw [ite_eq_left hp, ite_eq_left hp]
    · rw [ite_eq_right hp, ite_eq_right hp]
      simp only [pairFactor,
        uncrossAdj_of_notMem g c t fc ft wc wt p.1 p.2 (fun h => hp (Or.inl h))
          (fun h => hp (Or.inr h))]
  rw [assignWeight, vertexProd_uncross hs b, edgeProd_uncross,
    ← edgeProdAvoiding_empty (uncrossAdj g c t fc ft wc wt) b, h0, h1, h2, h3, h4, crossRest]
  ring

/-! ## Compatibility away from the two outputs -/

omit hs in
/-- Compatibility with the boundary pinning, except at the outputs of wires
    `c` and `t`. -/
def compatAway (g : ZXGraph n n) (c t : Fin n) (i j : Fin (2 ^ n))
    (b : Fin g.totalVertices → Fin 2) : Prop :=
  (∀ k : Fin n, b ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
      = bitOf j.val k.val) ∧
  (∀ k : Fin n, k.val ≠ inVtx c → k.val ≠ inVtx t →
    b ⟨n + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
      = bitOf i.val k.val)

omit hs in
instance (g : ZXGraph n n) (c t : Fin n) (i j : Fin (2 ^ n)) (b : Fin g.totalVertices → Fin 2) :
    Decidable (compatAway g c t i j b) :=
  inferInstanceAs (Decidable (_ ∧ _))

omit hs in
lemma compatible_iff_away (g : ZXGraph n n) (c t : Fin n) (i j : Fin (2 ^ n))
    (b : Fin g.totalVertices → Fin 2) :
    compatible g i j b ↔
      compatAway g c t i j b ∧ b (outV g c) = bitOf i.val (inVtx c)
        ∧ b (outV g t) = bitOf i.val (inVtx t) := by
  constructor
  · rintro ⟨hin, hout⟩
    exact ⟨⟨hin, fun k _ _ => hout k⟩, hout ⟨inVtx c, inVtx_lt c⟩,
      hout ⟨inVtx t, inVtx_lt t⟩⟩
  · rintro ⟨⟨hin, hout⟩, hc, ht⟩
    refine ⟨hin, fun k => ?_⟩
    by_cases hkc : k.val = inVtx c
    · have hk : (⟨n + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :
          Fin g.totalVertices) = outV g c :=
        Fin.ext (by unfold inVtx at hkc; show n + k.val = n + (n - 1 - c.val); omega)
      rw [hk, hc, hkc]
    · by_cases hkt : k.val = inVtx t
      · have hk : (⟨n + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :
            Fin g.totalVertices) = outV g t :=
          Fin.ext (by unfold inVtx at hkt; show n + k.val = n + (n - 1 - t.val); omega)
        rw [hk, ht, hkt]
      · exact hout k hkc hkt

omit hs in
lemma compatAway_setBit (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t) (i j : Fin (2 ^ n))
    (x y : Fin 2) (b : Fin g.totalVertices → Fin 2) :
    compatAway g c t
        (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j b
      ↔ compatAway g c t i j b := by
  have _ := hct
  have hbit : ∀ k : Fin n, k.val ≠ inVtx c → k.val ≠ inVtx t →
      bitOf (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y).val
          k.val
        = bitOf i.val k.val := by
    intro k hkc hkt
    rw [bitOf_setBit_of_ne n _ ⟨inVtx t, inVtx_lt t⟩ y k.isLt hkt,
      bitOf_setBit_of_ne n i ⟨inVtx c, inVtx_lt c⟩ x k.isLt hkc]
  unfold compatAway
  constructor
  · rintro ⟨hin, hout⟩
    exact ⟨hin, fun k hkc hkt => by rw [hout k hkc hkt, hbit k hkc hkt]⟩
  · rintro ⟨hin, hout⟩
    exact ⟨hin, fun k hkc hkt => by rw [hout k hkc hkt, hbit k hkc hkt]⟩

omit hs in
lemma compatible_setBit_iff (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t) (i j : Fin (2 ^ n))
    (x y : Fin 2) (b : Fin g.totalVertices → Fin 2) :
    compatible g (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j b
      ↔ (b (outV g t) = y ∧ b (outV g c) = x ∧ compatAway g c t i j b) := by
  rw [compatible_iff_away g c t, compatAway_setBit g c t hct, bitOf_setBit_self,
    bitOf_setBit_of_ne n _ ⟨inVtx t, inVtx_lt t⟩ y (inVtx_lt c) (Builder.inVtx_ne_of_ne hct),
    bitOf_setBit_self]
  tauto

omit hs in
lemma compatible_uncross_iff (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices)
    (i j : Fin (2 ^ n)) (b : Fin g.totalVertices → Fin 2) :
    compatible (uncross g c t fc ft wc wt) i j b ↔ compatible g i j b := Iff.rfl

omit hs in
/-- `compatAway` reads only the boundary bits other than the two outputs. -/
lemma compatAway_congr (g : ZXGraph n n) (c t : Fin n) (i j : Fin (2 ^ n))
    (b b' : Fin g.totalVertices → Fin 2)
    (h : ∀ z : Fin g.totalVertices, z.val < n + n → z ≠ outV g c → z ≠ outV g t →
      b z = b' z) :
    compatAway g c t i j b ↔ compatAway g c t i j b' := by
  have hin : ∀ k : Fin n, ∀ hk : k.val < g.totalVertices,
      b ⟨k.val, hk⟩ = b' ⟨k.val, hk⟩ := by
    intro k hk
    have := k.isLt
    exact h _ (by show k.val < n + n; omega)
      (Fin.ne_of_val_ne (by show k.val ≠ n + (n - 1 - c.val); omega))
      (Fin.ne_of_val_ne (by show k.val ≠ n + (n - 1 - t.val); omega))
  have hout : ∀ k : Fin n, k.val ≠ inVtx c → k.val ≠ inVtx t →
      ∀ hk : n + k.val < g.totalVertices, b ⟨n + k.val, hk⟩ = b' ⟨n + k.val, hk⟩ := by
    intro k hkc hkt hk
    have := k.isLt
    unfold inVtx at hkc hkt
    exact h _ (by show n + k.val < n + n; omega)
      (Fin.ne_of_val_ne (by show n + k.val ≠ n + (n - 1 - c.val); omega))
      (Fin.ne_of_val_ne (by show n + k.val ≠ n + (n - 1 - t.val); omega))
  unfold compatAway
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => by rw [← hin k _]; exact h1 k,
      fun k hkc hkt => by rw [← hout k hkc hkt _]; exact h2 k hkc hkt⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => by rw [hin k _]; exact h1 k,
      fun k hkc hkt => by rw [hout k hkc hkt _]; exact h2 k hkc hkt⟩

/-! ## Exchanging the spider bits with the output bits -/

omit hs in
/-- The permutation exchanging each frontier spider with its wire's output. -/
def crossPerm (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices) :
    Fin g.totalVertices ≃ Fin g.totalVertices :=
  (Equiv.swap (outV g c) fc).trans (Equiv.swap (outV g t) ft)

omit hs in
/-- Precomposition of an assignment with `crossPerm`. -/
def crossSwap (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices) :
    (Fin g.totalVertices → Fin 2) ≃ (Fin g.totalVertices → Fin 2) :=
  Equiv.arrowCongr (crossPerm g c t fc ft).symm (Equiv.refl (Fin 2))

omit hs in
lemma crossSwap_apply (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (v : Fin g.totalVertices) :
    crossSwap g c t fc ft b v = b (crossPerm g c t fc ft v) := rfl

lemma crossPerm_outV_c : crossPerm g c t fc ft (outV g c) = fc := by
  simp only [crossPerm, Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (hs.fc_ne_outV t) hs.ne

lemma crossPerm_fc : crossPerm g c t fc ft fc = outV g c := by
  simp only [crossPerm, Equiv.trans_apply, Equiv.swap_apply_right]
  exact Equiv.swap_apply_of_ne_of_ne hs.oc_ne_ot (hs.outV_ne_ft c)

lemma crossPerm_outV_t : crossPerm g c t fc ft (outV g t) = ft := by
  simp only [crossPerm, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hs.oc_ne_ot.symm (hs.outV_ne_fc t), Equiv.swap_apply_left]

lemma crossPerm_ft : crossPerm g c t fc ft ft = outV g t := by
  simp only [crossPerm, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (hs.ft_ne_outV c) hs.ne.symm, Equiv.swap_apply_right]

omit hs in
lemma crossPerm_of_ne (g : ZXGraph n n) (c t : Fin n) (fc ft : Fin g.totalVertices)
    (z : Fin g.totalVertices) (h1 : z ≠ outV g c) (h2 : z ≠ fc) (h3 : z ≠ outV g t)
    (h4 : z ≠ ft) : crossPerm g c t fc ft z = z := by
  simp only [crossPerm, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

/-! ## The summand after the exchange -/

omit hs in
/-- The summand of the entry identity once the spider bits sit at the outputs:
    the cross gate's entry, the rest, and the two new edges. -/
noncomputable def uncrossTerm (g : ZXGraph n n) (c t : Fin n) (fc ft wc wt : Fin g.totalVertices)
    (i j : Fin (2 ^ n)) (b : Fin g.totalVertices → Fin 2) : ℂ :=
  if compatAway g c t i j b then
    hadamardMatrix (b (outV g c)) (b (outV g t)) *
      (hadamardMatrix (bitOf i.val (inVtx c)) (b (outV g c)) *
        hadamardMatrix (bitOf i.val (inVtx t)) (b (outV g t))) *
      (crossRest g c t fc ft b *
        (hadamardMatrix (b (outV g c)) (b wc) * hadamardMatrix (b (outV g t)) (b wt)))
  else 0

/-- `uncrossTerm` does not read the two spider bits. -/
lemma uncrossTerm_congr (i j : Fin (2 ^ n)) (b b' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, z ≠ fc → z ≠ ft → b z = b' z) :
    uncrossTerm g c t fc ft wc wt i j b = uncrossTerm g c t fc ft wc wt i j b' := by
  have hA : compatAway g c t i j b ↔ compatAway g c t i j b' :=
    compatAway_congr g c t i j b b' fun z hz _ _ => h z
      (Fin.ne_of_val_ne (by have := hs.fc_val_ge; omega))
      (Fin.ne_of_val_ne (by have := hs.ft_val_ge; omega))
  have hR : crossRest g c t fc ft b = crossRest g c t fc ft b' :=
    restWeight_congr hs b b' fun z _ _ h3 h4 => h z h3 h4
  unfold uncrossTerm
  rw [hR, h (outV g c) (hs.outV_ne_fc c) (hs.outV_ne_ft c),
    h (outV g t) (hs.outV_ne_fc t) (hs.outV_ne_ft t), h wc hs.wc_ne.1 hs.wc_ne.2.1,
    h wt hs.wt_ne.1 hs.wt_ne.2.1]
  by_cases hb : compatAway g c t i j b
  · rw [ite_eq_left hb, ite_eq_left (hA.mp hb)]
  · rw [ite_eq_right hb, ite_eq_right (fun h' => hb (hA.mpr h'))]

lemma uncrossTerm_flip (i j : Fin (2 ^ n)) (v : Fin g.totalVertices) (hv : v = fc ∨ v = ft)
    (b : Fin g.totalVertices → Fin 2) :
    uncrossTerm g c t fc ft wc wt i j (flipAt g v b) = uncrossTerm g c t fc ft wc wt i j b :=
  uncrossTerm_congr hs i j _ b fun z h1 h2 =>
    flipAt_of_ne g v b (by rcases hv with rfl | rfl; exact h1; exact h2)

omit hs in
lemma crossGate_mk (a a' x y : Fin 2) :
    Builder.crossGate ⟨a.val * 2 + a'.val, by have := a.isLt; have := a'.isLt; omega⟩
        ⟨x.val * 2 + y.val, by have := x.isLt; have := y.isLt; omega⟩
      = hadamardMatrix x y * (hadamardMatrix a x * hadamardMatrix a' y) := by
  rw [Builder.crossGate, Matrix.of_apply, Builder.hiBit_mk, Builder.loBit_mk, Builder.hiBit_mk,
    Builder.loBit_mk]

/-! ## The entry identity -/

/-- The `(i, j)` entry: the graph before the rewrite is `4⁻¹` times the cross
    gate applied to the graph after it. -/
theorem graphDenote_uncross_entry (i j : Fin (2 ^ n)) :
    graphDenote g i j =
      (4 : ℂ)⁻¹ * (CatCrypt.Quantum.QCircuit.embedGate2 n c t Builder.crossGate hs.hct
        * graphDenote (uncross g c t fc ft wc wt)) i j := by
  -- The right-hand side, as a sum over assignments with the spider bits free.
  have hR : (CatCrypt.Quantum.QCircuit.embedGate2 n c t Builder.crossGate hs.hct
        * graphDenote (uncross g c t fc ft wc wt)) i j
      = ∑ b, uncrossTerm g c t fc ft wc wt i j b := by
    rw [Builder.embedGate2_mul_apply]
    have hD : ∀ x y : Fin 2, graphDenote (uncross g c t fc ft wc wt)
          (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j
        = ∑ b : Fin g.totalVertices → Fin 2,
            (if b (outV g t) = y ∧ b (outV g c) = x ∧ compatAway g c t i j b then
              crossRest g c t fc ft b *
                (hadamardMatrix (b (outV g c)) (b wc) * hadamardMatrix (b (outV g t)) (b wt))
            else 0) := by
      intro x y
      show ∑ b : Fin g.totalVertices → Fin 2,
        (if compatible (uncross g c t fc ft wc wt)
            (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j b
          then (1 : ℂ) else 0) * assignWeight (uncross g c t fc ft wc wt) b = _
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [assignWeight_uncross_eq hs b]
      by_cases hc : compatible (uncross g c t fc ft wc wt)
          (setBit n (setBit n i ⟨inVtx c, inVtx_lt c⟩ x) ⟨inVtx t, inVtx_lt t⟩ y) j b
      · rw [ite_eq_left hc, ite_eq_left ((compatible_setBit_iff g c t hs.hct i j x y b).mp hc), one_mul]
      · rw [ite_eq_right hc, ite_eq_right (fun h => hc ((compatible_setBit_iff g c t hs.hct i j x y b).mpr h)),
          zero_mul]
    simp only [hD, crossGate_mk]
    rw [sum_collapse_two_bits (fun x y => hadamardMatrix x y *
        (hadamardMatrix (bitOf i.val (inVtx c)) x * hadamardMatrix (bitOf i.val (inVtx t)) y))
      (fun b => crossRest g c t fc ft b *
        (hadamardMatrix (b (outV g c)) (b wc) * hadamardMatrix (b (outV g t)) (b wt)))
      (compatAway g c t i j) (outV g c) (outV g t)]
    rfl
  -- The left-hand side, after exchanging the spider bits with the output bits.
  have hL : graphDenote g i j
      = ∑ b, (if b ft = bitOf i.val (inVtx t) then
          (if b fc = bitOf i.val (inVtx c) then uncrossTerm g c t fc ft wc wt i j b else 0)
        else 0) := by
    show ∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g i j b then (1 : ℂ) else 0) * assignWeight g b = _
    refine Fintype.sum_equiv (crossSwap g c t fc ft) _ _ fun b => ?_
    have hA : compatAway g c t i j (crossSwap g c t fc ft b) ↔ compatAway g c t i j b :=
      compatAway_congr g c t i j _ b fun z hz h1 h3 => by
        rw [crossSwap_apply, crossPerm_of_ne g c t fc ft z h1
          (Fin.ne_of_val_ne (by have := hs.fc_val_ge; omega)) h3
          (Fin.ne_of_val_ne (by have := hs.ft_val_ge; omega))]
    have hRw : crossRest g c t fc ft (crossSwap g c t fc ft b) = crossRest g c t fc ft b :=
      restWeight_congr hs _ b fun z h1 h3 h2 h4 => by
        rw [crossSwap_apply, crossPerm_of_ne g c t fc ft z h1 h2 h3 h4]
    unfold uncrossTerm
    simp only [crossSwap_apply, crossPerm_ft hs, crossPerm_fc hs, crossPerm_outV_c hs,
      crossPerm_outV_t hs,
      crossPerm_of_ne g c t fc ft wc hs.wc_ne.2.2 hs.wc_ne.1 hs.wc_ne_ot hs.wc_ne.2.1,
      crossPerm_of_ne g c t fc ft wt hs.wt_ne_oc hs.wt_ne.1 hs.wt_ne.2.2 hs.wt_ne.2.1, hRw]
    rw [assignWeight_eq_crossRest hs b]
    by_cases hc : compatible g i j b
    · obtain ⟨hA', hoc, hot⟩ := (compatible_iff_away g c t i j b).mp hc
      rw [ite_eq_left hc, one_mul, ite_eq_left hot, ite_eq_left hoc, ite_eq_left (hA.mpr hA'), hoc, hot]
      ring
    · rw [ite_eq_right hc, zero_mul]
      by_cases hot : b (outV g t) = bitOf i.val (inVtx t)
      · rw [ite_eq_left hot]
        by_cases hoc : b (outV g c) = bitOf i.val (inVtx c)
        · rw [ite_eq_left hoc, ite_eq_right]
          intro hA'
          exact hc ((compatible_iff_away g c t i j b).mpr ⟨hA.mp hA', hoc, hot⟩)
        · rw [ite_eq_right hoc]
      · rw [ite_eq_right hot]
  -- The spider bits are free on the right, so the right is four times the left.
  have hfour : ∑ b, uncrossTerm g c t fc ft wc wt i j b
      = 2 * (2 * ∑ b, (if b ft = bitOf i.val (inVtx t) then
          (if b fc = bitOf i.val (inVtx c) then uncrossTerm g c t fc ft wc wt i j b else 0)
        else 0)) := by
    have e1 := sum_eq_two_mul_sum_bit g fc (bitOf i.val (inVtx c))
      (uncrossTerm g c t fc ft wc wt i j) (fun b => uncrossTerm_flip hs i j fc (Or.inl rfl) b)
    have e2 := sum_eq_two_mul_sum_bit g ft (bitOf i.val (inVtx t))
      (fun b => if b fc = bitOf i.val (inVtx c) then uncrossTerm g c t fc ft wc wt i j b else 0)
      (fun b => by
        rw [flipAt_of_ne g ft b hs.ne, uncrossTerm_flip hs i j ft (Or.inr rfl) b])
    rw [e1, e2]
  rw [hL, hR, hfour]
  ring

end Site

/-- **Removing two joined frontier spiders.** `fc`, `ft` are the frontier spiders
    of wires `c`, `t`, both at phase `0`, joined to each other, and each with
    exactly one further neighbour; `uncross` isolates both and joins each output
    to that neighbour. The graph before denotes `crossGate` on the two wires
    applied to the graph after, up to the scalar `4⁻¹`. -/
theorem graphDenote_uncross (g : ZXGraph n n) (c t : Fin n) (hct : c ≠ t)
    (fc ft wc wt : Fin g.totalVertices)
    (hfc : g.isInterior fc) (hft : g.isInterior ft)
    (hphc : g.phase (interiorIndex g fc hfc) = 0)
    (hpht : g.phase (interiorIndex g ft hft) = 0)
    (hne : fc ≠ ft)
    (hwc : wc ≠ fc ∧ wc ≠ ft ∧ wc ≠ outV g c)
    (hwt : wt ≠ fc ∧ wt ≠ ft ∧ wt ≠ outV g t)
    (houtc : ∀ z, g.adj (outV g c) z = true ↔ z = fc)
    (houtt : ∀ z, g.adj (outV g t) z = true ↔ z = ft)
    (hnbrc : ∀ z, g.adj fc z = true ↔ (z = outV g c ∨ z = wc ∨ z = ft))
    (hnbrt : ∀ z, g.adj ft z = true ↔ (z = outV g t ∨ z = wt ∨ z = fc)) :
    ∃ k : ℂ, k ≠ 0 ∧
      graphDenote g = k • (CatCrypt.Quantum.QCircuit.embedGate2 n c t Builder.crossGate hct
        * graphDenote (uncross g c t fc ft wc wt)) := by
  have hs : IsCrossSite g c t fc ft wc wt :=
    ⟨⟨hct, hfc, hft, hne, houtc, houtt⟩, hphc, hpht, hwc, hwt, hnbrc, hnbrt⟩
  refine ⟨(4 : ℂ)⁻¹, inv_ne_zero (by norm_num), ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact graphDenote_uncross_entry hs i j

end CatCrypt.Quantum.ZXGraph
