/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXUnfuse
public import CatCrypt.Quantum.ZXWires

/-!
# Reading a frontier phase as a gate

A frontier spider `f` of wire `q` is the output's only neighbour. Its phase
reaches the output through the one Hadamard edge between them, so zeroing that
phase and applying `H · Rz(phase f) · H` on wire `q` leaves the denotation
unchanged (`graphDenote_frontPhase`). The other neighbours of `f` are
arbitrary, and `f` keeps its edges: only the output's neighbourhood is
constrained.

The proof splits an assignment's weight into the spider weight at `f`, the
Hadamard factor of the edge from the output to `f`, and a remainder
(`frontRest`) that reads neither the bit of the output nor the phase of `f`.
Moving the output's bit into the row index by `sum_compatible_setBit_out`, the
gate's row contracts against that Hadamard factor to `H · Rz`, whose `Rz`
column is exactly the weight of `f` at its original phase.

## Main results

* `graphDenote_frontPhase` — `graphDenote g` is `embedGate1 n q (H · Rz α · H)
  * graphDenote (zeroPhase g f)` with `α` the phase of `f`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {n : ℕ}

/-! ## Splitting the weight at the output -/

/-- A pair with an end at the output of wire `q`. -/
def touchesOut (g : ZXGraph n n) (q : Fin n)
    (p : Fin g.totalVertices × Fin g.totalVertices) : Prop :=
  p.1 = outV g q ∨ p.2 = outV g q

instance (g : ZXGraph n n) (q : Fin n) : DecidablePred (touchesOut g q) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The part of an assignment's weight that sees neither the phase of `f` nor
    the bit of the output of wire `q`: the spider weights away from `f` and the
    edge factors of the pairs not at the output. -/
noncomputable def frontRest (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ v ∈ Finset.univ.erase f, vertexWeight g b v) *
    ∏ p ∈ Finset.univ.filter (fun p => ¬ touchesOut g q p), edgeFactor g b p

/-- The edges of `g` at the output of wire `q` are the one to `f`. -/
lemma prod_edgeFactor_touchesOut (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (hf : g.isInterior f)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (b : Fin g.totalVertices → Fin 2) :
    ∏ p ∈ Finset.univ.filter (touchesOut g q), edgeFactor g b p
      = hadamardMatrix (b (outV g q)) (b f) := by
  have hof := outV_val_lt_of_isInterior g q f hf
  have hEs : ({(outV g q, f)} : Finset (Fin g.totalVertices × Fin g.totalVertices))
      ⊆ Finset.univ.filter (touchesOut g q) :=
    Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩)
  have hE : ∀ p ∈ Finset.univ.filter (touchesOut g q),
      (p.1.val < p.2.val ∧ g.adj p.1 p.2 = true) ↔
        p ∈ ({(outV g q, f)} : Finset (Fin g.totalVertices × Fin g.totalVertices)) := by
    intro p hp
    have htouch : touchesOut g q p := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_singleton, Prod.ext_iff]
    constructor
    · rintro ⟨hlt, hadj⟩
      rcases htouch with h | h
      · rw [h] at hadj
        exact ⟨h, (hout p.2).1 hadj⟩
      · rw [h, g.adj_symm] at hadj
        have := (hout p.1).1 hadj
        rw [this, h] at hlt; omega
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2]; exact hof, by rw [h1, h2]; exact (hout f).2 rfl⟩
  rw [prod_edgeFactor_eq_prod_hadamard g b _ _ hEs hE, Finset.prod_singleton]

/-- **The weight in `g`, split at `f` and the output.** -/
lemma assignWeight_eq_frontRest (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (hf : g.isInterior f)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight g b = frontRest g q f b *
      (vertexWeight g b f * hadamardMatrix (b (outV g q)) (b f)) := by
  have hsplit : (∏ p, edgeFactor g b p)
      = (∏ p ∈ Finset.univ.filter (touchesOut g q), edgeFactor g b p) *
        ∏ p ∈ Finset.univ.filter (fun p => ¬ touchesOut g q p), edgeFactor g b p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  rw [assignWeight, ← Finset.mul_prod_erase Finset.univ (vertexWeight g b) (Finset.mem_univ f),
    hsplit, prod_edgeFactor_touchesOut g q f hf hout b, frontRest]
  ring

/-- **The weight in `zeroPhase g f`, split at the output.** -/
lemma assignWeight_zeroPhase_eq_frontRest (g : ZXGraph n n) (q : Fin n)
    (f : Fin g.totalVertices) (hf : g.isInterior f)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (b : Fin g.totalVertices → Fin 2) :
    assignWeight (zeroPhase g f) b
      = frontRest g q f b * hadamardMatrix (b (outV g q)) (b f) := by
  have hV : (∏ v : Fin (zeroPhase g f).totalVertices, vertexWeight (zeroPhase g f) b v)
      = ∏ v ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase f, vertexWeight g b v :=
    calc (∏ v : Fin (zeroPhase g f).totalVertices, vertexWeight (zeroPhase g f) b v)
        = vertexWeight (zeroPhase g f) b f *
            ∏ v ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase f,
              vertexWeight (zeroPhase g f) b v :=
          (Finset.mul_prod_erase (Finset.univ : Finset (Fin g.totalVertices))
            (fun v => vertexWeight (zeroPhase g f) b v) (Finset.mem_univ f)).symm
      _ = ∏ v ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase f, vertexWeight g b v := by
          rw [vertexWeight_zeroPhase_self g f hf b, one_mul]
          exact Finset.prod_congr rfl fun v hv =>
            vertexWeight_zeroPhase_of_ne g f v (Finset.ne_of_mem_erase hv) b
  have hsplit : (∏ p, edgeFactor g b p)
      = (∏ p ∈ Finset.univ.filter (touchesOut g q), edgeFactor g b p) *
        ∏ p ∈ Finset.univ.filter (fun p => ¬ touchesOut g q p), edgeFactor g b p :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
  have hE : (∏ p : Fin (zeroPhase g f).totalVertices × Fin (zeroPhase g f).totalVertices,
        edgeFactor (zeroPhase g f) b p)
      = hadamardMatrix (b (outV g q)) (b f) *
        ∏ p ∈ Finset.univ.filter (fun p => ¬ touchesOut g q p), edgeFactor g b p := by
    show (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p) = _
    rw [hsplit, prod_edgeFactor_touchesOut g q f hf hout b]
  calc assignWeight (zeroPhase g f) b
      = (∏ v : Fin (zeroPhase g f).totalVertices, vertexWeight (zeroPhase g f) b v) *
        (∏ p : Fin (zeroPhase g f).totalVertices × Fin (zeroPhase g f).totalVertices,
          edgeFactor (zeroPhase g f) b p) := rfl
    _ = (∏ v ∈ (Finset.univ : Finset (Fin g.totalVertices)).erase f, vertexWeight g b v) *
        (hadamardMatrix (b (outV g q)) (b f) *
          ∏ p ∈ Finset.univ.filter (fun p => ¬ touchesOut g q p), edgeFactor g b p) :=
      congrArg₂ (· * ·) hV hE
    _ = frontRest g q f b * hadamardMatrix (b (outV g q)) (b f) := by
      rw [frontRest]
      ring

/-! ## The remainder ignores the bit at the output -/

lemma frontRest_update_outV (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (b : Fin g.totalVertices → Fin 2) (x : Fin 2) :
    frontRest g q f (Function.update b (outV g q) x) = frontRest g q f b := by
  unfold frontRest
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hvo : v = outV g q
    · subst hvo
      rw [vertexWeight_boundary g _ (not_isInterior_outV g q),
        vertexWeight_boundary g _ (not_isInterior_outV g q)]
    · exact vertexWeight_congr g _ _ v (Function.update_of_ne hvo _ _)
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : ¬ touchesOut g q p := (Finset.mem_filter.1 hp).2
    simp only [touchesOut, not_or] at hp'
    exact edgeFactor_congr g _ _ p (Function.update_of_ne hp'.1 _ _)
      (Function.update_of_ne hp'.2 _ _)

/-- The entries of `zeroPhase g f` with the output of wire `q` pinned to `x`. -/
lemma graphDenote_zeroPhase_setBit (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (hf : g.isInterior f)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f)
    (i j : Fin (2 ^ n)) (x : Fin 2) :
    graphDenote (zeroPhase g f) (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j
      = ∑ b : Fin g.totalVertices → Fin 2,
          (if compatible g i j b then (1 : ℂ) else 0) *
            (frontRest g q f b * hadamardMatrix x (b f)) := by
  have hfo : f ≠ outV g q := (outV_ne_of_isInterior g q f hf).symm
  show (∑ b : Fin g.totalVertices → Fin 2,
      (if compatible g (setBit n i ⟨inVtx q, inVtx_lt q⟩ x) j b then (1 : ℂ) else 0) *
        assignWeight (zeroPhase g f) b) = _
  rw [sum_compatible_setBit_out g q i j x (assignWeight (zeroPhase g f))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [assignWeight_zeroPhase_eq_frontRest g q f hf hout (Function.update b (outV g q) x),
    frontRest_update_outV g q f b x, Function.update_self, Function.update_of_ne hfo]

/-! ## The gate -/

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- The row of `H · Rz α · H` contracted against a Hadamard column is the row
    of `H · Rz α`: the Hadamard factor times the phase at bit `1`. -/
lemma sum_hadamard_rz_hadamard_mul_hadamard (α : ℝ) (a y : Fin 2) :
    (∑ x : Fin 2, (hadamard * QCircuit.rzGate α * hadamard) a x * hadamardMatrix x y)
      = hadamardMatrix a y * (if y = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1) := by
  have hH : hadamard = hadamardMatrix := rfl
  rw [← Matrix.mul_apply, Matrix.mul_assoc, ← hH, Builder.hadamard_mul_self, Matrix.mul_one,
    Matrix.mul_apply, Fin.sum_univ_two, hH]
  fin_cases y <;> simp [QCircuit.rzGate]

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit in
/-- A frontier spider's phase reaches its output through the one Hadamard edge
    as `H · Rz · H`: zeroing the phase and applying that gate on the wire
    leaves the denotation unchanged. -/
theorem graphDenote_frontPhase (g : ZXGraph n n) (q : Fin n) (f : Fin g.totalVertices)
    (hf : g.isInterior f)
    (hout : ∀ z, g.adj (outV g q) z = true ↔ z = f) :
    graphDenote g =
      CatCrypt.Quantum.QCircuit.embedGate1 n q
          (hadamard * CatCrypt.Quantum.QCircuit.rzGate (g.phase (interiorIndex g f hf)) * hadamard)
        * graphDenote (zeroPhase g f) := by
  ext i j
  rw [Builder.embedGate1_mul_apply]
  simp only [graphDenote_zeroPhase_setBit g q f hf hout i j]
  rw [graphDenote, Matrix.of_apply]
  have hR : (∑ x : Fin 2,
        (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)) * hadamard)
            (bitOf i.val (inVtx q)) x *
          ∑ b : Fin g.totalVertices → Fin 2,
            (if compatible g i j b then (1 : ℂ) else 0) *
              (frontRest g q f b * hadamardMatrix x (b f)))
      = ∑ b : Fin g.totalVertices → Fin 2,
          (if compatible g i j b then (1 : ℂ) else 0) *
            (frontRest g q f b * ∑ x : Fin 2,
              (hadamard * QCircuit.rzGate (g.phase (interiorIndex g f hf)) * hadamard)
                (bitOf i.val (inVtx q)) x * hadamardMatrix x (b f)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
  rw [hR]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hc : compatible g i j b
  · rw [ite_eq_left hc, one_mul, one_mul, sum_hadamard_rz_hadamard_mul_hadamard,
      assignWeight_eq_frontRest g q f hf hout b, compatible_outV g q i j b hc,
      vertexWeight_interior g b hf]
    ring
  · rw [ite_eq_right hc, zero_mul, zero_mul]

end CatCrypt.Quantum.ZXGraph
