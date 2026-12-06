/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtractDefs

/-!
# Removing a frontier spider

`unfuse g q f w` deletes the frontier spider `f` of wire `q` — the output's only
neighbour, whose only other neighbour is `w` — and joins the output to `w`.
`graphDenote_unfuse` is the converse of `Builder.graphDenote_append`: the
removed spider is the gate `H · Rz(phase f)` on wire `q`, on the output side.
The vertex `f` stays in the graph, isolated at phase `0`, and its free bit
contributes the factor `2`, so the identity holds with the scalar `1/2`.

The proof splits an assignment's weight into the factors at `f` and at the
output of wire `q` and a remainder that sees neither (`restWeight`), then sums
the bit of `f` out by the `flipAt` involution and moves the output's bit into
the row index by `sum_compatible_setBit_out`.

## Main results

* `graphDenote_unfuse` — `graphDenote g` is `(1/2) • (embedGate1 n q (H · Rz α)
  * graphDenote (unfuse g q f w))` with `α` the phase of `f`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

-- `unfuse` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets `Fin g.totalVertices` and `Fin (unfuse g q f w).totalVertices` be
-- identified.
attribute [local implicit_reducible] unfuse

/-! ## The boundary pinning, read at a vertex -/

lemma compatible_inVertex (g : ZXGraph n n) (i j : Fin (2 ^ n))
    (b : Fin g.totalVertices → Fin 2) (h : compatible g i j b)
    (v : Fin g.totalVertices) (hv : v.val < n) :
    b v = bitOf j.val v.val := by
  rw [← h.1 ⟨v.val, hv⟩]

lemma compatible_outVertex (g : ZXGraph n n) (i j : Fin (2 ^ n))
    (b : Fin g.totalVertices → Fin 2) (h : compatible g i j b)
    (v : Fin g.totalVertices) (hv1 : n ≤ v.val) (hv2 : v.val < n + n) :
    b v = bitOf i.val (v.val - n) := by
  rw [← h.2 ⟨v.val - n, by omega⟩]
  exact congrArg b (Fin.ext (by show v.val = n + (v.val - n); omega))

lemma compatible_of_pins (g : ZXGraph n n) (i j : Fin (2 ^ n))
    (b : Fin g.totalVertices → Fin 2)
    (hin : ∀ v : Fin g.totalVertices, v.val < n → b v = bitOf j.val v.val)
    (hout : ∀ v : Fin g.totalVertices, n ≤ v.val → v.val < n + n →
      b v = bitOf i.val (v.val - n)) :
    compatible g i j b := by
  refine ⟨fun k => hin _ k.isLt, fun k => ?_⟩
  have hk := k.isLt
  have := hout ⟨n + k.val, by simp only [ZXGraph.totalVertices]; omega⟩ (by simp) (by simp)
  rw [this]
  exact congrArg _ (by simp)

/-- Under the boundary pinning, the output of wire `q` carries the bit of the
    row index that `embedGate1 n q` acts on. -/
lemma compatible_outV (g : ZXGraph n n) (q : Fin n) (i j : Fin (2 ^ n))
    (b : Fin g.totalVertices → Fin 2) (h : compatible g i j b) :
    b (outV g q) = bitOf i.val (inVtx q) := by
  have hq := q.isLt
  rw [compatible_outVertex g i j b h (outV g q) (by simp) (by simp; omega)]
  show bitOf i.val (n + (n - 1 - q.val) - n) = bitOf i.val (n - 1 - q.val)
  congr 1
  omega

/-! ## Moving the output's bit into the row index -/

/-- Pinning the output of wire `q` to `x` through the row index is the same as
    updating the assignment at that output. -/
lemma sum_compatible_setBit_out (g : ZXGraph n n) (q : Fin n) (i j : Fin (2 ^ n)) (x : Fin 2)
    (F : (Fin g.totalVertices → Fin 2) → ℂ) :
    (∑ b, (if compatible g (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j b
        then (1 : ℂ) else 0) * F b)
      = ∑ b, (if compatible g i j b then (1 : ℂ) else 0) *
          F (Function.update b (outV g q) x) := by
  have hin : inVtx q < n := inVtx_lt q
  have hq := q.isLt
  have hsub : (outV g q).val - n = inVtx q := by
    show n + (n - 1 - q.val) - n = n - 1 - q.val
    omega
  have hfilter : ∀ (i₀ : Fin (2 ^ n)) (G : (Fin g.totalVertices → Fin 2) → ℂ),
      (∑ b, (if compatible g i₀ j b then (1 : ℂ) else 0) * G b) =
        ∑ b ∈ Finset.univ.filter (fun b => compatible g i₀ j b), G b := by
    intro i₀ G
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  have hpin : ∀ (i₀ : Fin (2 ^ n)) (b : Fin g.totalVertices → Fin 2),
      compatible g i₀ j b → b (outV g q) = bitOf i₀.val (inVtx q) := by
    intro i₀ b hb
    rw [compatible_outVertex g i₀ j b hb (outV g q) (by simp) (by simp; omega), hsub]
  have hmem : ∀ (i₀ : Fin (2 ^ n)) (v : Fin 2) (b : Fin g.totalVertices → Fin 2),
      compatible g i₀ j b →
      compatible g (setBit n i₀ ⟨inVtx q, hin⟩ v) j
        (Function.update b (outV g q) v) := by
    intro i₀ v b hb
    refine compatible_of_pins g _ j _ (fun u hu => ?_) (fun u hu1 hu2 => ?_)
    · have huo : u ≠ outV g q := by
        intro hc
        have := congrArg Fin.val hc
        rw [outV_val] at this
        omega
      rw [Function.update_of_ne huo, compatible_inVertex g i₀ j b hb u hu]
    · by_cases huo : u = outV g q
      · subst huo
        rw [Function.update_self, hsub]
        exact (bitOf_setBit_self n i₀ ⟨inVtx q, hin⟩ v).symm
      · have huv : u.val ≠ (outV g q).val := fun hc => huo (Fin.ext hc)
        have hne : u.val - n ≠ inVtx q := by
          rw [← hsub]
          rw [outV_val] at huv ⊢
          omega
        rw [Function.update_of_ne huo, compatible_outVertex g i₀ j b hb u hu1 hu2,
          bitOf_setBit_of_ne n i₀ ⟨inVtx q, hin⟩ v (show u.val - n < n by omega) hne]
  have hback : ∀ (i₀ : Fin (2 ^ n)) (v : Fin 2),
      setBit n (setBit n i₀ ⟨inVtx q, hin⟩ v) ⟨inVtx q, hin⟩
        (bitOf i₀.val (inVtx q)) = i₀ := by
    intro i₀ v
    rw [setBit_idem, setBit_bitOf]
  rw [hfilter, hfilter]
  refine (Finset.sum_nbij' (fun b => Function.update b (outV g q) x)
    (fun b => Function.update b (outV g q) (bitOf i.val (inVtx q)))
    (fun b hb => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hmem i x b (Finset.mem_filter.1 hb).2⟩)
    (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_) (fun b hb => ?_)).symm
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hc := hmem (setBit n i ⟨inVtx q, hin⟩ x) (bitOf i.val (inVtx q)) b
      (Finset.mem_filter.1 hb).2
    rwa [hback i x] at hc
  · rw [Function.update_idem, ← hpin i b (Finset.mem_filter.1 hb).2,
      Function.update_eq_self]
  · have hx : b (outV g q) = x := by
      rw [hpin (setBit n i ⟨inVtx q, hin⟩ x) b (Finset.mem_filter.1 hb).2]
      exact bitOf_setBit_self n i ⟨inVtx q, hin⟩ x
    rw [Function.update_idem, ← hx, Function.update_eq_self]
  · rfl

/-! ## Splitting the weight at `f` and the output -/

/-- A pair with an end at `f` or at the output of wire `q`. -/
def touches (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (p : Fin g.totalVertices × Fin g.totalVertices) : Prop :=
  p.1 = outV g q ∨ p.1 = f ∨ p.2 = outV g q ∨ p.2 = f

instance (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices) :
    DecidablePred (touches g q f) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The part of an assignment's weight that sees neither `f` nor the output of
    wire `q`: the spider weights away from `f` and the edge factors of the
    pairs touching neither. -/
noncomputable def restWeight (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ v ∈ Finset.univ.erase f, vertexWeight g b v) *
    ∏ p ∈ Finset.univ.filter (fun p => ¬ touches g q f p), edgeFactor g b p

/-- An edge product over a set of pairs is the Hadamard product over the edges
    among them. -/
lemma prod_edgeFactor_eq_prod_hadamard (g : ZXGraph n n) (b : Fin g.totalVertices → Fin 2)
    (s E : Finset (Fin g.totalVertices × Fin g.totalVertices)) (hEs : E ⊆ s)
    (hE : ∀ p ∈ s, (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) ↔ p ∈ E) :
    ∏ p ∈ s, edgeFactor g b p = ∏ p ∈ E, hadamardMatrix (b p.1) (b p.2) := by
  rw [← Finset.prod_subset hEs (fun p hp hpE => ?_)]
  · exact Finset.prod_congr rfl fun p hp => by
      rw [edgeFactor, ite_eq_left ((hE p (hEs hp)).2 hp)]
  · rw [edgeFactor, ite_eq_right (fun h => hpE ((hE p hp).1 h))]

/-- The same, for the adjacency `unfuse` produces. -/
lemma prod_edgeFactor_unfuse_eq_prod_hadamard (g : ZXGraph n n) (q : Fin n)
    (f w : Fin g.totalVertices) (b : Fin g.totalVertices → Fin 2)
    (s E : Finset (Fin g.totalVertices × Fin g.totalVertices)) (hEs : E ⊆ s)
    (hE : ∀ p ∈ s, (p.1.val < p.2.val ∧ unfuseAdj g q f w p.1 p.2 = true) ↔ p ∈ E) :
    ∏ p ∈ s, edgeFactor (unfuse g q f w) b p = ∏ p ∈ E, hadamardMatrix (b p.1) (b p.2) := by
  rw [← Finset.prod_subset hEs (fun p hp hpE => ?_)]
  · exact Finset.prod_congr rfl fun p hp => ite_eq_left ((hE p (hEs hp)).2 hp)
  · exact ite_eq_right (fun h => hpE ((hE p hp).1 h))

lemma outV_ne_of_isInterior (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (hf : g.isInterior f) : outV g q ≠ f := by
  intro h
  exact not_isInterior_outV g q (h ▸ hf)

lemma outV_val_lt_of_isInterior (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (hf : g.isInterior f) : (outV g q).val < f.val := by
  have : f.val ≥ n + n := hf
  have := q.isLt
  rw [outV_val]
  omega

/-- The edges of `g` at `f` or at the output of wire `q` are the two at `f`. -/
lemma prod_edgeFactor_touches (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (hfw : f ≠ w) (hwo : w ≠ outV g q)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (hnbr : ∀ z, g.adj f z = true ↔ (z = outV g q ∨ z = w))
    (b : Fin g.totalVertices → Fin 2) :
    ∏ p ∈ Finset.univ.filter (touches g q f), edgeFactor g b p
      = hadamardMatrix (b (outV g q)) (b f) * hadamardMatrix (b f) (b w) := by
  have hof := outV_val_lt_of_isInterior g q f hf
  have hfw' : f.val ≠ w.val := fun h => hfw (Fin.ext h)
  have hwo' : w.val ≠ (outV g q).val := fun h => hwo (Fin.ext h)
  by_cases hwf : w.val < f.val
  · have hEs : ({(outV g q, f), (w, f)} : Finset (Fin g.totalVertices × Fin g.totalVertices))
        ⊆ Finset.univ.filter (touches g q f) := by
      refine Finset.insert_subset_iff.2 ⟨?_, Finset.singleton_subset_iff.2 ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr rfl))⟩
    have hE : ∀ p ∈ Finset.univ.filter (touches g q f),
        (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) ↔
          p ∈ ({(outV g q, f), (w, f)} :
            Finset (Fin g.totalVertices × Fin g.totalVertices)) := by
      intro p hp
      have htouch : touches g q f p := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hlt, hadj⟩
        rcases htouch with h | h | h | h
        · rw [h] at hadj
          exact Or.inl ⟨h, (hout p.2).1 hadj⟩
        · rw [h] at hadj
          rcases (hnbr p.2).1 hadj with h2 | h2
          · rw [h, h2] at hlt; omega
          · rw [h, h2] at hlt; omega
        · rw [h, g.adj_symm] at hadj
          have := (hout p.1).1 hadj
          rw [this, h] at hlt; omega
        · rw [h, g.adj_symm] at hadj
          rcases (hnbr p.1).1 hadj with h1 | h1
          · exact Or.inl ⟨h1, h⟩
          · exact Or.inr ⟨h1, h⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by rw [h1, h2]; exact hof, by rw [h1, h2]; exact (hout f).2 rfl⟩
        · exact ⟨by rw [h1, h2]; exact hwf,
            by rw [h1, h2, g.adj_symm]; exact (hnbr w).2 (Or.inr rfl)⟩
    have hne : ((outV g q, f) : Fin g.totalVertices × Fin g.totalVertices) ≠ (w, f) := by
      intro h
      rw [Prod.ext_iff] at h
      exact hwo h.1.symm
    rw [prod_edgeFactor_eq_prod_hadamard g b _ _ hEs hE, Finset.prod_pair hne]
    show hadamardMatrix (b (outV g q)) (b f) * hadamardMatrix (b w) (b f) = _
    rw [hadamardMatrix_symm (b w) (b f)]
  · have hEs : ({(outV g q, f), (f, w)} : Finset (Fin g.totalVertices × Fin g.totalVertices))
        ⊆ Finset.univ.filter (touches g q f) := by
      refine Finset.insert_subset_iff.2 ⟨?_, Finset.singleton_subset_iff.2 ?_⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl rfl)⟩
    have hE : ∀ p ∈ Finset.univ.filter (touches g q f),
        (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) ↔
          p ∈ ({(outV g q, f), (f, w)} :
            Finset (Fin g.totalVertices × Fin g.totalVertices)) := by
      intro p hp
      have htouch : touches g q f p := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hlt, hadj⟩
        rcases htouch with h | h | h | h
        · rw [h] at hadj
          exact Or.inl ⟨h, (hout p.2).1 hadj⟩
        · rw [h] at hadj
          rcases (hnbr p.2).1 hadj with h2 | h2
          · rw [h, h2] at hlt; omega
          · exact Or.inr ⟨h, h2⟩
        · rw [h, g.adj_symm] at hadj
          have := (hout p.1).1 hadj
          rw [this, h] at hlt; omega
        · rw [h, g.adj_symm] at hadj
          rcases (hnbr p.1).1 hadj with h1 | h1
          · exact Or.inl ⟨h1, h⟩
          · rw [h1, h] at hlt; omega
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by rw [h1, h2]; exact hof, by rw [h1, h2]; exact (hout f).2 rfl⟩
        · exact ⟨by rw [h1, h2]; omega, by rw [h1, h2]; exact (hnbr w).2 (Or.inr rfl)⟩
    have hne : ((outV g q, f) : Fin g.totalVertices × Fin g.totalVertices) ≠ (f, w) := by
      intro h
      rw [Prod.ext_iff] at h
      exact outV_ne_of_isInterior g q f hf h.1
    rw [prod_edgeFactor_eq_prod_hadamard g b _ _ hEs hE, Finset.prod_pair hne]

/-- **The weight in `g`, split at `f`.** -/
lemma assignWeight_eq_restWeight (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (hfw : f ≠ w) (hwo : w ≠ outV g q)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (hnbr : ∀ z, g.adj f z = true ↔ (z = outV g q ∨ z = w))
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight g b = restWeight g q f b *
      (vertexWeight g b f *
        (hadamardMatrix (b (outV g q)) (b f) * hadamardMatrix (b f) (b w))) := by
  have hsplit : (∏ p, edgeFactor g b p)
      = (∏ p ∈ Finset.univ.filter (touches g q f), edgeFactor g b p) *
        ∏ p ∈ Finset.univ.filter (fun p => ¬ touches g q f p), edgeFactor g b p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [assignWeight, ← Finset.mul_prod_erase Finset.univ (vertexWeight g b) (Finset.mem_univ f),
    hsplit, prod_edgeFactor_touches g q f w hf hfw hwo hout hnbr b, restWeight]
  ring

/-- Away from `f` and the output of wire `q`, `unfuse` keeps the adjacency. -/
lemma unfuseAdj_of_ne (g : ZXGraph n n) (q : Fin n) (f w i j : Fin g.totalVertices)
    (hif : i ≠ f) (hjf : j ≠ f) (hio : i ≠ outV g q) (hjo : j ≠ outV g q) :
    unfuseAdj g q f w i j = g.adj i j := by
  by_cases hij : i = j
  · subst hij
    rw [unfuseAdj_irrefl, g.adj_irrefl]
  · rw [unfuseAdj, ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-- Away from `f`, `unfuse` keeps the spider weights. -/
lemma vertexWeight_unfuse_of_ne (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (v : Fin g.totalVertices) (hvf : v ≠ f) :
    vertexWeight (unfuse g q f w) b v = vertexWeight g b v := by
  by_cases hi : v.val ≥ n + n
  · rw [vertexWeight_interior (unfuse g q f w) b hi, vertexWeight_interior g b hi]
    have : (unfuse g q f w).phase (interiorIndex (unfuse g q f w) v hi)
        = g.phase (interiorIndex g v hi) := by
      show (if n + n + (v.val - (n + n)) = f.val then (0 : ℝ)
        else g.phase (interiorIndex g v hi)) = g.phase (interiorIndex g v hi)
      rw [ite_eq_right (fun h => hvf (Fin.ext (by omega)))]
    rw [this]
  · rw [vertexWeight_boundary (unfuse g q f w) b hi, vertexWeight_boundary g b hi]

/-- After `unfuse`, `f` is at phase `0`. -/
lemma vertexWeight_unfuse_f (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (b : Fin g.totalVertices → Fin 2) :
    vertexWeight (unfuse g q f w) b f = 1 := by
  refine vertexWeight_phase_zero (unfuse g q f w) f hf ?_ b
  show (if n + n + (f.val - (n + n)) = f.val then (0 : ℝ) else g.phase _) = 0
  have : f.val ≥ n + n := hf
  rw [ite_eq_left (by omega)]

/-- The edges of `unfuse g q f w` at `f` or at the output of wire `q` are the
    one joining the output to `w`. -/
lemma prod_edgeFactor_unfuse_touches (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (hfw : f ≠ w) (hwo : w ≠ outV g q)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (b : Fin g.totalVertices → Fin 2) :
    ∏ p ∈ Finset.univ.filter (touches g q f), edgeFactor (unfuse g q f w) b p
      = hadamardMatrix (b (outV g q)) (b w) := by
  have hof := outV_ne_of_isInterior g q f hf
  have hwo' : w.val ≠ (outV g q).val := fun h => hwo (Fin.ext h)
  have hne : ∀ i j : Fin g.totalVertices, unfuseAdj g q f w i j = true →
      i ≠ f ∧ j ≠ f ∧ i ≠ j := by
    intro i j h
    by_contra hc
    rw [unfuseAdj, ite_eq_left (by tauto)] at h
    exact Bool.noConfusion h
  have hone : ∀ i j : Fin g.totalVertices, unfuseAdj g q f w i j = true →
      (i = outV g q ∧ j = w) ∨ (i = w ∧ j = outV g q) ∨ g.adj i j = true := by
    intro i j h
    obtain ⟨hif, hjf, hij⟩ := hne i j h
    rw [unfuseAdj, ite_eq_right (by tauto)] at h
    by_cases h2 : (i = outV g q ∧ j = w) ∨ (i = w ∧ j = outV g q)
    · tauto
    · rw [ite_eq_right h2] at h
      exact Or.inr (Or.inr h)
  have hguard : ¬ (outV g q = f ∨ w = f ∨ outV g q = w) := by
    rintro (h | h | h)
    · exact hof h
    · exact hfw h.symm
    · exact hwo h.symm
  have hguard' : ¬ (w = f ∨ outV g q = f ∨ w = outV g q) := by
    rintro (h | h | h)
    · exact hfw h.symm
    · exact hof h
    · exact hwo h
  by_cases how : (outV g q).val < w.val
  · have hEs : ({(outV g q, w)} : Finset (Fin g.totalVertices × Fin g.totalVertices))
        ⊆ Finset.univ.filter (touches g q f) :=
      Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩)
    have hE : ∀ p ∈ Finset.univ.filter (touches g q f),
        (p.1.val < p.2.val ∧ unfuseAdj g q f w p.1 p.2 = true) ↔
          p ∈ ({(outV g q, w)} : Finset (Fin g.totalVertices × Fin g.totalVertices)) := by
      intro p hp
      have htouch : touches g q f p := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hlt, hadj⟩
        obtain ⟨hif, hjf, -⟩ := hne _ _ hadj
        rcases hone _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
        · exact ⟨h1, h2⟩
        · rw [h1, h2] at hlt; omega
        · rcases htouch with h | h | h | h
          · rw [h] at h3
            exact absurd ((hout p.2).1 h3) hjf
          · exact absurd h hif
          · rw [h, g.adj_symm] at h3
            exact absurd ((hout p.1).1 h3) hif
          · exact absurd h hjf
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [h1, h2]; exact how, ?_⟩
        rw [h1, h2, unfuseAdj, ite_eq_right hguard, ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
    rw [prod_edgeFactor_unfuse_eq_prod_hadamard g q f w b _ _ hEs hE, Finset.prod_singleton]
  · have hEs : ({(w, outV g q)} : Finset (Fin g.totalVertices × Fin g.totalVertices))
        ⊆ Finset.univ.filter (touches g q f) :=
      Finset.singleton_subset_iff.2
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl rfl))⟩)
    have hE : ∀ p ∈ Finset.univ.filter (touches g q f),
        (p.1.val < p.2.val ∧ unfuseAdj g q f w p.1 p.2 = true) ↔
          p ∈ ({(w, outV g q)} : Finset (Fin g.totalVertices × Fin g.totalVertices)) := by
      intro p hp
      have htouch : touches g q f p := (Finset.mem_filter.1 hp).2
      simp only [Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hlt, hadj⟩
        obtain ⟨hif, hjf, -⟩ := hne _ _ hadj
        rcases hone _ _ hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
        · rw [h1, h2] at hlt; omega
        · exact ⟨h1, h2⟩
        · rcases htouch with h | h | h | h
          · rw [h] at h3
            exact absurd ((hout p.2).1 h3) hjf
          · exact absurd h hif
          · rw [h, g.adj_symm] at h3
            exact absurd ((hout p.1).1 h3) hif
          · exact absurd h hjf
      · rintro ⟨h1, h2⟩
        refine ⟨by rw [h1, h2]; omega, ?_⟩
        rw [h1, h2, unfuseAdj, ite_eq_right hguard', ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
    rw [prod_edgeFactor_unfuse_eq_prod_hadamard g q f w b _ _ hEs hE, Finset.prod_singleton]
    show hadamardMatrix (b w) (b (outV g q)) = _
    rw [hadamardMatrix_symm]

/-- **The weight in `unfuse g q f w`, split at the output.** -/
lemma assignWeight_unfuse_eq_restWeight (g : ZXGraph n n) (q : Fin n)
    (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (hfw : f ≠ w) (hwo : w ≠ outV g q)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight (unfuse g q f w) b
      = restWeight g q f b * hadamardMatrix (b (outV g q)) (b w) := by
  have hvert : ∀ v ∈ Finset.univ.erase f,
      vertexWeight (unfuse g q f w) b v = vertexWeight g b v :=
    fun v hv => vertexWeight_unfuse_of_ne g q f w b v (Finset.ne_of_mem_erase hv)
  have hV : (∏ v : Fin (unfuse g q f w).totalVertices, vertexWeight (unfuse g q f w) b v)
      = ∏ v ∈ Finset.univ.erase f, vertexWeight g b v :=
    calc (∏ v : Fin (unfuse g q f w).totalVertices, vertexWeight (unfuse g q f w) b v)
        = vertexWeight (unfuse g q f w) b f *
            ∏ v ∈ Finset.univ.erase f, vertexWeight (unfuse g q f w) b v :=
          (Finset.mul_prod_erase Finset.univ (fun v => vertexWeight (unfuse g q f w) b v)
            (Finset.mem_univ f)).symm
      _ = ∏ v ∈ Finset.univ.erase f, vertexWeight g b v := by
          rw [vertexWeight_unfuse_f g q f w hf b, one_mul]
          exact Finset.prod_congr rfl hvert
  have hrest : ∀ p ∈ Finset.univ.filter (fun p => ¬ touches g q f p),
      edgeFactor (unfuse g q f w) b p = edgeFactor g b p := by
    intro p hp
    have hp' : ¬ touches g q f p := (Finset.mem_filter.1 hp).2
    simp only [touches, not_or] at hp'
    have h : (unfuse g q f w).adj p.1 p.2 = g.adj p.1 p.2 :=
      unfuseAdj_of_ne g q f w p.1 p.2 hp'.2.1 hp'.2.2.2 hp'.1 hp'.2.2.1
    exact congrArg (fun r => if p.1.val < p.2.val ∧ r = true then
      hadamardMatrix (b p.1) (b p.2) else 1) h
  have hsplit : (∏ p : Fin (unfuse g q f w).totalVertices × Fin (unfuse g q f w).totalVertices,
        edgeFactor (unfuse g q f w) b p)
      = (∏ p ∈ Finset.univ.filter (touches g q f), edgeFactor (unfuse g q f w) b p) *
        ∏ p ∈ Finset.univ.filter (fun p => ¬ touches g q f p),
          edgeFactor (unfuse g q f w) b p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hE : (∏ p : Fin (unfuse g q f w).totalVertices × Fin (unfuse g q f w).totalVertices,
        edgeFactor (unfuse g q f w) b p)
      = hadamardMatrix (b (outV g q)) (b w) *
        ∏ p ∈ Finset.univ.filter (fun p => ¬ touches g q f p), edgeFactor g b p := by
    rw [hsplit, prod_edgeFactor_unfuse_touches g q f w hf hfw hwo hout b,
      Finset.prod_congr rfl hrest]
  calc assignWeight (unfuse g q f w) b
      = (∏ v : Fin (unfuse g q f w).totalVertices, vertexWeight (unfuse g q f w) b v) *
        (∏ p : Fin (unfuse g q f w).totalVertices × Fin (unfuse g q f w).totalVertices,
          edgeFactor (unfuse g q f w) b p) := rfl
    _ = (∏ v ∈ Finset.univ.erase f, vertexWeight g b v) *
        (hadamardMatrix (b (outV g q)) (b w) *
          ∏ p ∈ Finset.univ.filter (fun p => ¬ touches g q f p), edgeFactor g b p) :=
      congrArg₂ (· * ·) hV hE
    _ = restWeight g q f b * hadamardMatrix (b (outV g q)) (b w) := by
      rw [restWeight]
      ring

/-! ## The remainder ignores the bits at `f` and at the output -/

lemma restWeight_update_f (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (y : Fin 2) :
    restWeight g q f (Function.update b f y) = restWeight g q f b := by
  unfold restWeight
  congr 1
  · exact Finset.prod_congr rfl fun v hv =>
      vertexWeight_congr g _ _ v (Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _)
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : ¬ touches g q f p := (Finset.mem_filter.1 hp).2
    simp only [touches, not_or] at hp'
    exact edgeFactor_congr g _ _ p (Function.update_of_ne hp'.2.1 _ _)
      (Function.update_of_ne hp'.2.2.2 _ _)

lemma restWeight_update_outV (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (x : Fin 2) :
    restWeight g q f (Function.update b (outV g q) x) = restWeight g q f b := by
  unfold restWeight
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hvo : v = outV g q
    · subst hvo
      rw [vertexWeight_boundary g _ (not_isInterior_outV g q),
        vertexWeight_boundary g _ (not_isInterior_outV g q)]
    · exact vertexWeight_congr g _ _ v (Function.update_of_ne hvo _ _)
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : ¬ touches g q f p := (Finset.mem_filter.1 hp).2
    simp only [touches, not_or] at hp'
    exact edgeFactor_congr g _ _ p (Function.update_of_ne hp'.1 _ _)
      (Function.update_of_ne hp'.2.2.1 _ _)

/-! ## Summing the bit of `f` out -/

lemma add_bitFlip_eq_sum (F : Fin 2 → ℂ) (y : Fin 2) : F y + F (bitFlip y) = ∑ x, F x := by
  fin_cases y <;> simp [Fin.sum_univ_two, bitFlip, add_comm]

/-- The entries of `unfuse g q f w` with the output of wire `q` pinned to `x`. -/
lemma graphDenote_unfuse_setBit (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (hfw : f ≠ w) (hwo : w ≠ outV g q)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (i j : Fin (2 ^ n)) (x : Fin 2) :
    graphDenote (unfuse g q f w) (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j
      = ∑ b : Fin g.totalVertices → Fin 2,
          (if compatible g i j b then (1 : ℂ) else 0) *
            (restWeight g q f b * hadamardMatrix x (b w)) := by
  show (∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j b then (1 : ℂ) else 0) *
        assignWeight (unfuse g q f w) b) = _
  rw [sum_compatible_setBit_out g q i j x (assignWeight (unfuse g q f w))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [assignWeight_unfuse_eq_restWeight g q f w hf hfw hwo hout (Function.update b (outV g q) x),
    restWeight_update_outV g q f b x, Function.update_self, Function.update_of_ne hwo]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- **Removing a frontier spider is the gate `H · Rz α` on its wire.** `f` is the
    only neighbour of the output of wire `q`, and its other neighbour is `w`;
    `unfuse g q f w` isolates `f` and joins the output to `w`. The isolated
    phase-`0` vertex contributes the factor `2`, so the scalar is `1/2`. -/
theorem graphDenote_unfuse (g : ZXGraph n n) (q : Fin n) (f w : Fin g.totalVertices)
    (hf : g.isInterior f) (hfw : f ≠ w) (hwo : w ≠ outV g q)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (hnbr : ∀ z, g.adj f z = true ↔ (z = outV g q ∨ z = w)) :
    ∃ c : ℂ, c ≠ 0 ∧
      graphDenote g = c • (CatCrypt.Quantum.QCircuit.embedGate1 n q
          (hadamard * CatCrypt.Quantum.QCircuit.rzGate (g.phase (interiorIndex g f hf)))
        * graphDenote (unfuse g q f w)) := by
  have hM : ∀ a x : Fin 2,
      (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf))) a x =
        hadamardMatrix a x *
          (if x = 1 then Complex.exp (Complex.I * (g.phase (interiorIndex g f hf) : ℂ))
            else 1) := by
    intro a x
    have hH : hadamard = hadamardMatrix := rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two, hH]
    fin_cases x <;> simp [QCircuit.rzGate]
  have hof : outV g q ≠ f := outV_ne_of_isInterior g q f hf
  refine ⟨(1 / 2 : ℂ), by norm_num, ?_⟩
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Builder.embedGate1_mul_apply]
  simp only [graphDenote_unfuse_setBit g q f w hf hfw hwo hout i j]
  rw [graphDenote, Matrix.of_apply]
  have hR : (∑ x : Fin 2,
        (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)))
            (bitOf i.val (inVtx q)) x *
          ∑ b : Fin g.totalVertices → Fin 2,
            (if compatible g i j b then (1 : ℂ) else 0) *
              (restWeight g q f b * hadamardMatrix x (b w)))
      = ∑ b : Fin g.totalVertices → Fin 2,
          (if compatible g i j b then (1 : ℂ) else 0) *
            (restWeight g q f b * ∑ x : Fin 2,
              (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)))
                (bitOf i.val (inVtx q)) x * hadamardMatrix x (b w)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hR]
  have hKflip : ∀ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j (flipAt g f c) then (1 : ℂ) else 0)
        = (if compatible g i j c then (1 : ℂ) else 0) := by
    intro c
    have hiff : compatible g i j (flipAt g f c) ↔ compatible g i j c :=
      compatible_update g f hf i j c (bitFlip (c f))
    by_cases h : compatible g i j c
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hiff.mp hh)), ite_eq_right h]
  have hdouble : (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g (flipAt g f c))
      = ∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c := by
    rw [show (∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g (flipAt g f c))
        = ∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j (flipAt g f c) then (1 : ℂ) else 0)
            * assignWeight g (flipAt g f c) from
      Finset.sum_congr rfl (fun c _ => by rw [hKflip c])]
    exact Equiv.sum_comp (flipAt g f)
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
  have hstep : ∀ c : Fin g.totalVertices → Fin 2, compatible g i j c →
      assignWeight g c + assignWeight g (flipAt g f c)
        = restWeight g q f c * ∑ x : Fin 2,
            (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)))
              (bitOf i.val (inVtx q)) x * hadamardMatrix x (c w) := by
    intro c hc
    rw [← compatible_outV g q i j c hc,
      assignWeight_eq_restWeight g q f w hf hfw hwo hout hnbr c,
      assignWeight_eq_restWeight g q f w hf hfw hwo hout hnbr (flipAt g f c),
      flipAt_apply, restWeight_update_f, Function.update_self, Function.update_of_ne hof,
      Function.update_of_ne hfw.symm,
      ← add_bitFlip_eq_sum (fun y => (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)))
        (c (outV g q)) y * hadamardMatrix y (c w)) (c f),
      vertexWeight_interior g c hf, vertexWeight_interior g _ hf, Function.update_self, hM, hM]
    ring
  have h2 : 2 * (∑ c : Fin g.totalVertices → Fin 2,
        (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c)
      = ∑ c : Fin g.totalVertices → Fin 2,
          (if compatible g i j c then (1 : ℂ) else 0) *
            (restWeight g q f c * ∑ x : Fin 2,
              (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)))
                (bitOf i.val (inVtx q)) x * hadamardMatrix x (c w)) := by
    rw [two_mul]
    nth_rw 2 [← hdouble]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : compatible g i j c
    · rw [ite_eq_left hc]
      simp only [one_mul]
      exact hstep c hc
    · rw [ite_eq_right hc]
      ring
  rw [← h2]
  ring

end CatCrypt.Quantum.ZXGraph
