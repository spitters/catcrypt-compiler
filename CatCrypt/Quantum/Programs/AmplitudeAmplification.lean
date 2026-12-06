/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLWPRules

/-!
# Amplitude amplification as an HQPL program

The search program of amplitude amplification: prepare `|ψ⟩ = A|0…0⟩` with the gate list `A`,
run `k` Grover iterations `G = (2|ψ⟩⟨ψ| − 1) O` (the HQPL register operation
`amplitudeAmplification O A k`), and measure the whole register. The set `S` of good
computational-basis outcomes is marked by the oracle: `O = c (1 − 2 Π_S)` with `|c| = 1` and
`Π_S` the projector onto the good basis states. Grover search is the instance `A = H^⊗n`.

The weakest precondition of the program at the postcondition "the outcome is good" is computed
backward with the rules of `QPLWPRules`: the register measurement turns the postcondition into
`Π_S`, the register operation and the preparation are the unitary rule at their matrices.
The value at the initial state `|0…0⟩` is `‖Π_S G^k ψ‖²`. On the plane spanned by the unit
vectors `u` (the good part of `ψ`) and `w` (the bad part), `G` rotates by `2θ`, where
`sin² θ = ‖Π_S ψ‖²`, so `G^k ψ` has good amplitude `sin((2k + 1) θ)`.

## Main definitions

* `aaSearchHQPL O A k` — prepare, `k` iterations, measure the whole register.
* `goodProj S`, `goodPost S` — the projector onto the good states and the postcondition.
* `aaAngle A S` — the angle `θ` with `sin² θ = ‖Π_S A|0…0⟩‖²`.
* `aaGood A S`, `aaBad A S` — the good and the bad part of the prepared state.
* `aaVec A S φ` — the plane vector `sin φ · u + cos φ · w`.

## Main results

* `wpQPL_aaSearch_val` — the weakest precondition of the program as a matrix.
* `aaState_eq_aaVec` — the prepared state is the plane vector at angle `θ`.
* `groverIterate_mulVec_aaVec` — the Grover iterate rotates the plane by `2θ`.
* `wpQPL_aaSearch_apply_z0` — the success probability from `|0…0⟩` is `sin²((2k + 1) θ)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.QPLWP CatCrypt.Quantum.QPLWPRules
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.HQPL CatCrypt.Quantum.QRegister
open CatCrypt.Quantum.Optimization.DisjointCommute (gbit)
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.QHL (Effect)

noncomputable section

namespace CatCrypt.Quantum.Programs.AmplitudeAmplification

variable {n : ℕ}

/-! ## The program -/

/-- The all-zero basis index. -/
def z0 (n : ℕ) : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩

/-- The whole register of `n` qubits. -/
def wholeReg (n : ℕ) : Reg n n := Reg.window (Nat.zero_add n).le

/-- **Amplitude amplification search.** Prepare with `A`, run `k` Grover iterations with
    oracle `O`, measure the whole register. -/
def aaSearchHQPL (O A : List (Gate n)) (k : ℕ) : HQPLProg n (Fin (2 ^ n)) :=
  XQPL.applyGates A (amplitudeAmplify O A k ((wholeReg n).measReg (Ops := RegisterOps n)))

/-- The projector onto the good basis states. -/
def goodProj (S : Finset (Fin (2 ^ n))) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun x => if x ∈ S then 1 else 0

/-- The postcondition "the outcome is good". -/
def goodPost (S : Finset (Fin (2 ^ n))) : Fin (2 ^ n) → Effect (2 ^ n) :=
  fun y => if y ∈ S then ⊤ else ⊥

/-- The prepared state `A|0…0⟩`. -/
def aaState (A : List (Gate n)) : Fin (2 ^ n) → ℂ := listMatrix A *ᵥ Pi.single (z0 n) 1

/-- The good part `Π_S A|0…0⟩` of the prepared state. -/
def aaGood (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) : Fin (2 ^ n) → ℂ :=
  goodProj S *ᵥ aaState A

/-- The angle `θ` with `sin θ = ‖Π_S A|0…0⟩‖`. -/
def aaAngle (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) : ℝ :=
  Real.arcsin (Real.sqrt (star (aaGood A S) ⬝ᵥ aaGood A S).re)

/-- The bad part `(1 − Π_S) A|0…0⟩` of the prepared state. -/
def aaBad (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) : Fin (2 ^ n) → ℂ :=
  aaState A - aaGood A S

/-- The plane vector `sin φ · u + cos φ · w`, with `u = g / sin θ` and `w = b / cos θ` the unit
    vectors along the good part `g` and the bad part `b` of the prepared state. -/
def aaVec (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) (φ : ℝ) : Fin (2 ^ n) → ℂ :=
  ((Real.sin φ / Real.sin (aaAngle A S) : ℝ) : ℂ) • aaGood A S
    + ((Real.cos φ / Real.cos (aaAngle A S) : ℝ) : ℂ) • aaBad A S

/-! ## The weakest precondition of the program -/

/-- The whole register reads every basis index as itself. -/
theorem wholeReg_val (x : Fin (2 ^ n)) : (wholeReg n).val x = x := by
  apply eq_of_gbit
  intro q
  rw [Reg.gbit_regVal]
  congr 2
  exact Fin.ext (Nat.zero_add _)

/-- The register measurement turns the good postcondition into the good projector. -/
theorem wpQPL_measReg_goodPost (S : Finset (Fin (2 ^ n))) :
    (wpQPL ((wholeReg n).measReg (Ops := Empty)) (goodPost S)).val = goodProj S := by
  ext x y
  rw [wpQPL_measReg_apply, wholeReg_val, wholeReg_val]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x ∈ S <;> simp [goodProj, goodPost, hx]
  · simp [goodProj, hxy]

/-- **The weakest precondition of amplitude amplification search**:
    `A† (G^k)† Π_S G^k A`. -/
theorem wpQPL_aaSearch_val (O A : List (Gate n)) (k : ℕ) (S : Finset (Fin (2 ^ n))) :
    (wpQPL (lowerHQPL (aaSearchHQPL O A k)) (goodPost S)).val
      = (listMatrix A)ᴴ * (groverIterate (listMatrix O) (listMatrix A) ^ k)ᴴ * goodProj S
          * (groverIterate (listMatrix O) (listMatrix A) ^ k) * listMatrix A := by
  have h : (wpQPL (lowerHQPL (amplitudeAmplify O A k
      ((wholeReg n).measReg (Ops := RegisterOps n)))) (goodPost S)).val
      = (groverIterate (listMatrix O) (listMatrix A) ^ k)ᴴ * goodProj S
          * groverIterate (listMatrix O) (listMatrix A) ^ k := by
    refine (wpQPL_lowerHQPL_custom_val (.amplitudeAmplification O A k)
      ((wholeReg n).measReg (Ops := RegisterOps n)) (goodPost S)).trans ?_
    rw [listMatrix_lowerRegisterOp_amplitudeAmplification, lowerXQPL_measReg,
      wpQPL_measReg_goodPost]
  rw [aaSearchHQPL, lowerHQPL_applyGates, wpQPL_applyGates_val, h]
  simp only [Matrix.mul_assoc]

/-! ## The rotation in the plane -/

/-- The all-zero projector is the projector onto `|0…0⟩`. -/
theorem zeroProj_mulVec (v : Fin (2 ^ n) → ℂ) :
    zeroProj n *ᵥ v = v (z0 n) • Pi.single (z0 n) 1 := by
  have hdiag : CatCrypt.Quantum.Optimization.MixedCommute.IsDiagonal ControlledGates.proj0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ControlledGates.proj0]
  have h : zeroProj n = Matrix.diagonal fun x => if x = z0 n then 1 else 0 := by
    rw [zeroProj]
    simp only [ControlledGates.embedGate1_eq_diagonal _ hdiag]
    rw [prod_map_diagonal]
    congr 1
    funext x
    rw [← Fin.prod_univ_def]
    have hx : ∀ q : Fin n, ControlledGates.proj0 (gbit n q x.val) (gbit n q x.val)
        = if gbit n q x.val = 0 then 1 else 0 := by
      intro q
      rcases Fin.exists_fin_two.mp ⟨gbit n q x.val, rfl⟩ with h | h <;>
        simp [h, ControlledGates.proj0]
    simp only [hx, Finset.prod_boole, Finset.mem_univ, true_implies]
    refine if_congr ⟨fun h => eq_of_gbit fun q => ?_, fun h q => ?_⟩ rfl rfl
    · rw [h q]
      exact Fin.ext (by simp [z0, CatCrypt.Quantum.Optimization.DisjointCommute.gbit_val])
    · subst h
      exact Fin.ext (by simp [z0, CatCrypt.Quantum.Optimization.DisjointCommute.gbit_val])
  rw [h]
  ext i
  by_cases hi : i = z0 n
  · subst hi
    simp [mulVec_diagonal]
  · simp [mulVec_diagonal, hi]

/-- The good projector acts entrywise as the indicator of `S`. -/
theorem goodProj_mulVec_apply (S : Finset (Fin (2 ^ n))) (v : Fin (2 ^ n) → ℂ)
    (i : Fin (2 ^ n)) : (goodProj S *ᵥ v) i = if i ∈ S then v i else 0 := by
  simp [goodProj, mulVec_diagonal]

theorem goodProj_mulVec_aaGood (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    goodProj S *ᵥ aaGood A S = aaGood A S := by
  ext i
  simp only [aaGood, goodProj_mulVec_apply]
  split_ifs <;> simp

theorem goodProj_mulVec_aaBad (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    goodProj S *ᵥ aaBad A S = 0 := by
  ext i
  simp only [aaBad, aaGood, goodProj_mulVec_apply, Pi.sub_apply, Pi.zero_apply]
  split_ifs <;> simp

theorem aaState_eq_add (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    aaState A = aaGood A S + aaBad A S := by
  simp [aaBad]

theorem dotProduct_aaBad_aaGood (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    star (aaBad A S) ⬝ᵥ aaGood A S = 0 := by
  simp only [dotProduct, aaBad, aaGood, Pi.star_apply, Pi.sub_apply, goodProj_mulVec_apply]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp

theorem dotProduct_aaGood_aaBad (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    star (aaGood A S) ⬝ᵥ aaBad A S = 0 := by
  simp only [dotProduct, aaBad, aaGood, Pi.star_apply, Pi.sub_apply, goodProj_mulVec_apply]
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp

/-- The prepared state is a unit vector. -/
theorem dotProduct_aaState_self (A : List (Gate n)) :
    star (aaState A) ⬝ᵥ aaState A = 1 := by
  have hU : (listMatrix A)ᴴ * listMatrix A = 1 :=
    mul_eq_one_comm.mp (listMatrix_mul_conjTranspose A)
  rw [aaState, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  simp [dotProduct, Pi.single_apply]

/-- A vector paired with itself is a nonnegative real. -/
theorem dotProduct_star_self_eq_re (v : Fin (2 ^ n) → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  have h := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)
  exact Complex.ext rfl (by simpa using h.2.symm)

theorem re_dotProduct_star_self_nonneg (v : Fin (2 ^ n) → ℂ) : 0 ≤ (star v ⬝ᵥ v).re :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1

/-- The squared norms of the good and the bad part sum to one. -/
theorem re_aaGood_add_re_aaBad (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    (star (aaGood A S) ⬝ᵥ aaGood A S).re + (star (aaBad A S) ⬝ᵥ aaBad A S).re = 1 := by
  have h := dotProduct_aaState_self A
  rw [aaState_eq_add A S, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_aaGood_aaBad, dotProduct_aaBad_aaGood, add_zero, zero_add] at h
  have := congrArg Complex.re h
  simpa using this

/-- `sin² θ` is the squared norm of the good part. -/
theorem sin_aaAngle_sq (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    Real.sin (aaAngle A S) ^ 2 = (star (aaGood A S) ⬝ᵥ aaGood A S).re := by
  have h0 := re_dotProduct_star_self_nonneg (aaGood A S)
  have h1 : (star (aaGood A S) ⬝ᵥ aaGood A S).re ≤ 1 := by
    have := re_aaGood_add_re_aaBad A S
    have := re_dotProduct_star_self_nonneg (aaBad A S)
    linarith
  have hs := Real.sqrt_nonneg (star (aaGood A S) ⬝ᵥ aaGood A S).re
  have hs1 : Real.sqrt (star (aaGood A S) ⬝ᵥ aaGood A S).re ≤ 1 := Real.sqrt_le_one.mpr h1
  rw [aaAngle, Real.sin_arcsin (by linarith) hs1, Real.sq_sqrt h0]

/-- `cos² θ` is the squared norm of the bad part. -/
theorem cos_aaAngle_sq (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    Real.cos (aaAngle A S) ^ 2 = (star (aaBad A S) ⬝ᵥ aaBad A S).re := by
  rw [Real.cos_sq', sin_aaAngle_sq]
  linarith [re_aaGood_add_re_aaBad A S]

theorem dotProduct_aaGood_self (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    star (aaGood A S) ⬝ᵥ aaGood A S = ((Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ) := by
  rw [sin_aaAngle_sq, ← dotProduct_star_self_eq_re]

theorem dotProduct_aaBad_self (A : List (Gate n)) (S : Finset (Fin (2 ^ n))) :
    star (aaBad A S) ⬝ᵥ aaBad A S = ((Real.cos (aaAngle A S) ^ 2 : ℝ) : ℂ) := by
  rw [cos_aaAngle_sq, ← dotProduct_star_self_eq_re]

/-- The prepared state is the plane vector at angle `θ`. -/
theorem aaState_eq_aaVec {A : List (Gate n)} {S : Finset (Fin (2 ^ n))}
    (ha : 0 < aaAngle A S) (ha' : aaAngle A S < Real.pi / 2) :
    aaState A = aaVec A S (aaAngle A S) := by
  have hs : Real.sin (aaAngle A S) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])).ne'
  have hc : Real.cos (aaAngle A S) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩).ne'
  rw [aaVec, div_self hs, div_self hc, Complex.ofReal_one, one_smul, one_smul, aaState_eq_add]

/-- The reflection part: `A |0…0⟩⟨0…0| A†` is the projector onto the prepared state. -/
theorem prepProj_mulVec (A : List (Gate n)) (y : Fin (2 ^ n) → ℂ) :
    (listMatrix A * zeroProj n * (listMatrix A)ᴴ) *ᵥ y = (star (aaState A) ⬝ᵥ y) • aaState A := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, zeroProj_mulVec, mulVec_smul]
  congr 1
  simp [aaState, mulVec, dotProduct, conjTranspose_apply, mul_comm]

/-- **The Grover iterate rotates the plane by `2θ`.** -/
theorem groverIterate_mulVec_aaVec {O A : List (Gate n)} {S : Finset (Fin (2 ^ n))} {c : ℂ}
    (hO : listMatrix O = c • (1 - (2 : ℂ) • goodProj S))
    (ha : 0 < aaAngle A S) (ha' : aaAngle A S < Real.pi / 2) (φ : ℝ) :
    groverIterate (listMatrix O) (listMatrix A) *ᵥ aaVec A S φ
      = c • aaVec A S (φ + 2 * aaAngle A S) := by
  have key : ∀ α β : ℂ,
      groverIterate (listMatrix O) (listMatrix A) *ᵥ (α • aaGood A S + β • aaBad A S)
        = c • ((2 * (-α * ((Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ)
              + β * ((Real.cos (aaAngle A S) ^ 2 : ℝ) : ℂ)) + α) • aaGood A S
          + (2 * (-α * ((Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ)
              + β * ((Real.cos (aaAngle A S) ^ 2 : ℝ) : ℂ)) - β) • aaBad A S) := by
    intro α β
    have hO' : listMatrix O *ᵥ (α • aaGood A S + β • aaBad A S)
        = c • ((-α) • aaGood A S + β • aaBad A S) := by
      rw [hO, smul_mulVec, sub_mulVec, one_mulVec, smul_mulVec, mulVec_add,
        mulVec_smul, mulVec_smul, goodProj_mulVec_aaGood, goodProj_mulVec_aaBad]
      module
    have hψ : star (aaState A) ⬝ᵥ ((-α) • aaGood A S + β • aaBad A S)
        = -α * ((Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ)
          + β * ((Real.cos (aaAngle A S) ^ 2 : ℝ) : ℂ) := by
      rw [aaState_eq_add A S, star_add, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        dotProduct_aaGood_self, dotProduct_aaBad_self, dotProduct_aaGood_aaBad,
        dotProduct_aaBad_aaGood]
      simp only [smul_eq_mul]
      ring
    rw [groverIterate, ← mulVec_mulVec, hO', mulVec_smul, sub_mulVec, smul_mulVec,
      prepProj_mulVec, one_mulVec, hψ, aaState_eq_add A S]
    module
  have hs : Real.sin (aaAngle A S) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])).ne'
  have hc : Real.cos (aaAngle A S) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, ha'⟩).ne'
  set θ := aaAngle A S with hθ
  have r1 : 2 * (-(Real.sin φ / Real.sin θ) * Real.sin θ ^ 2 + Real.cos φ / Real.cos θ
      * Real.cos θ ^ 2) + Real.sin φ / Real.sin θ = Real.sin (φ + 2 * θ) / Real.sin θ := by
    field_simp
    rw [Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, Real.cos_sq']
    ring
  have r2 : 2 * (-(Real.sin φ / Real.sin θ) * Real.sin θ ^ 2 + Real.cos φ / Real.cos θ
      * Real.cos θ ^ 2) - Real.cos φ / Real.cos θ = Real.cos (φ + 2 * θ) / Real.cos θ := by
    field_simp
    rw [Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have c1 := congrArg (fun x : ℝ => (x : ℂ)) r1
  have c2 := congrArg (fun x : ℝ => (x : ℂ)) r2
  push_cast at c1 c2
  rw [aaVec, key, aaVec]
  push_cast
  rw [c1, c2]

/-- `k` Grover iterations from the prepared state. -/
theorem groverIterate_pow_mulVec_aaState {O A : List (Gate n)} {S : Finset (Fin (2 ^ n))}
    {c : ℂ} (hO : listMatrix O = c • (1 - (2 : ℂ) • goodProj S))
    (ha : 0 < aaAngle A S) (ha' : aaAngle A S < Real.pi / 2) (k : ℕ) :
    groverIterate (listMatrix O) (listMatrix A) ^ k *ᵥ aaState A
      = c ^ k • aaVec A S ((2 * k + 1) * aaAngle A S) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mulVec, one_smul, CharP.cast_eq_zero, mul_zero, zero_add, one_mul]
    exact aaState_eq_aaVec ha ha'
  | succ k ih =>
    rw [pow_succ' (groverIterate (listMatrix O) (listMatrix A)) k, ← mulVec_mulVec, ih,
      mulVec_smul, groverIterate_mulVec_aaVec hO ha ha', smul_smul, ← pow_succ]
    congr 2
    push_cast
    ring

/-- **Success probability of amplitude amplification.** From `|0…0⟩`, the program outputs a
    good outcome with probability `sin²((2k + 1) θ)`. -/
theorem wpQPL_aaSearch_apply_z0 {O A : List (Gate n)} {S : Finset (Fin (2 ^ n))} {c : ℂ}
    (hO : listMatrix O = c • (1 - (2 : ℂ) • goodProj S)) (hc : ‖c‖ = 1)
    (ha : 0 < aaAngle A S) (ha' : aaAngle A S < Real.pi / 2) (k : ℕ) :
    (wpQPL (lowerHQPL (aaSearchHQPL O A k)) (goodPost S)).val (z0 n) (z0 n)
      = (Real.sin ((2 * k + 1) * aaAngle A S) ^ 2 : ℝ) := by
  set G := groverIterate (listMatrix O) (listMatrix A)
  set φ := (2 * (k : ℝ) + 1) * aaAngle A S
  have hs : Real.sin (aaAngle A S) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])).ne'
  have hentry : ∀ (B X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (Bᴴ * X * B) (z0 n) (z0 n)
        = star (B *ᵥ Pi.single (z0 n) 1) ⬝ᵥ (X *ᵥ (B *ᵥ Pi.single (z0 n) 1)) := by
    intro B X
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    simp [dotProduct, mulVec, Pi.single_apply, Matrix.mul_assoc]
  have hB : (G ^ k * listMatrix A) *ᵥ Pi.single (z0 n) 1 = c ^ k • aaVec A S φ := by
    rw [← mulVec_mulVec]
    exact groverIterate_pow_mulVec_aaState hO ha ha' k
  have hP : goodProj S *ᵥ aaVec A S φ
      = ((Real.sin φ / Real.sin (aaAngle A S) : ℝ) : ℂ) • aaGood A S := by
    rw [aaVec, mulVec_add, mulVec_smul, mulVec_smul, goodProj_mulVec_aaGood,
      goodProj_mulVec_aaBad, smul_zero, add_zero]
  have hck : star (c ^ k) * c ^ k = 1 := by
    rw [show star (c ^ k) = (starRingEnd ℂ) (c ^ k) from rfl, Complex.conj_mul', norm_pow, hc]
    simp
  rw [wpQPL_aaSearch_val, show (listMatrix A)ᴴ * (G ^ k)ᴴ * goodProj S * G ^ k * listMatrix A
      = (G ^ k * listMatrix A)ᴴ * goodProj S * (G ^ k * listMatrix A) by
    simp only [conjTranspose_mul, Matrix.mul_assoc], hentry, hB, mulVec_smul, hP]
  have hvg : star (aaVec A S φ) ⬝ᵥ aaGood A S
      = ((Real.sin φ / Real.sin (aaAngle A S) : ℝ) : ℂ)
        * ((Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ) := by
    rw [aaVec, star_add, star_smul, star_smul, add_dotProduct, smul_dotProduct,
      smul_dotProduct, dotProduct_aaGood_self, dotProduct_aaBad_aaGood]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal, mul_zero, add_zero]
  rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul, hvg]
  have hfin : (Real.sin φ / Real.sin (aaAngle A S)) ^ 2 * Real.sin (aaAngle A S) ^ 2
      = Real.sin φ ^ 2 := by
    field_simp
  simp only [smul_eq_mul]
  calc star (c ^ k) * (c ^ k * (((Real.sin φ / Real.sin (aaAngle A S) : ℝ) : ℂ)
        * (((Real.sin φ / Real.sin (aaAngle A S) : ℝ) : ℂ)
          * ((Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ))))
      = (star (c ^ k) * c ^ k)
        * (((Real.sin φ / Real.sin (aaAngle A S)) ^ 2 * Real.sin (aaAngle A S) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
    _ = _ := by rw [hck, hfin, one_mul]

end CatCrypt.Quantum.Programs.AmplitudeAmplification
