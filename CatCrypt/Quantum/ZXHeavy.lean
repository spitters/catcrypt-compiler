/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import CatCrypt.Quantum.ZXCalculus

/-!
# ZX-Calculus Heavy Lemmas

Companion to `ZXCalculus.lean` containing computationally heavier matrix-level
facts that bridge `tensorMatrix` to mathlib's `Matrix.kronecker`, expose
small-arity spider matrices, and prove structural commutation/associativity
identities used by the bialgebra rule.

## Main results

* `tensorMatrix_eq_kronecker_submatrix`: adapter equating our `tensorMatrix`
  with mathlib's `Matrix.kronecker` reindexed via `finPow2Equiv`.
* `tensorMatrix_one_one`, `tensorMatrix_zero_left/right`, `tensorMatrix_add_left`,
  `tensorMatrix_smul_left`: basic algebraic facts about `tensorMatrix`.
* `swapMatrix_tensorMatrix_comm`, `tensorMatrix_assoc_2x2`,
  `tensorMatrix_assoc_2_2_4`: 2-qubit swap/associativity for use in spider
  identities.
* `zSpider_hadamardTensor_eq` / `hadamardTensor_zSpider_eq`: color-change
  corollaries deriving from `color_change` and `hadamardTensor_sq`.
-/

@[expose] public section

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open scoped Matrix ComplexOrder Kronecker
open Matrix Complex

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXCalculus.ZXDiagram

/-- **Adapter**: `tensorMatrix A B` equals `(A ⊗ₖ B)` reindexed via
    `finPow2Equiv`, which bijects `Fin (2^(m+n))` with `Fin (2^m) × Fin (2^n)`. -/
theorem tensorMatrix_eq_kronecker_submatrix
    {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin (2^n₁)) (Fin (2^m₁)) ℂ)
    (B : Matrix (Fin (2^n₂)) (Fin (2^m₂)) ℂ) :
    tensorMatrix A B = (A ⊗ₖ B).submatrix (finPow2Equiv n₁ n₂) (finPow2Equiv m₁ m₂) := by
  ext i j
  simp [Matrix.submatrix_apply, finPow2Equiv, tensorMatrix_apply]

/-- `tensorMatrix 0 B = 0`. -/
theorem tensorMatrix_zero_left
    {m₁ n₁ m₂ n₂ : ℕ} (B : Matrix (Fin (2^n₂)) (Fin (2^m₂)) ℂ) :
    tensorMatrix (0 : Matrix (Fin (2^n₁)) (Fin (2^m₁)) ℂ) B = 0 := by
  ext i j
  simp [tensorMatrix_apply]

/-- `tensorMatrix A 0 = 0`. -/
theorem tensorMatrix_zero_right
    {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin (2^n₁)) (Fin (2^m₁)) ℂ) :
    tensorMatrix A (0 : Matrix (Fin (2^n₂)) (Fin (2^m₂)) ℂ) = 0 := by
  ext i j
  simp [tensorMatrix_apply]

/-- Bilinearity (left): `tensorMatrix (A + B) C = tensorMatrix A C + tensorMatrix B C`. -/
theorem tensorMatrix_add_left
    {m₁ n₁ m₂ n₂ : ℕ}
    (A B : Matrix (Fin (2^n₁)) (Fin (2^m₁)) ℂ)
    (C : Matrix (Fin (2^n₂)) (Fin (2^m₂)) ℂ) :
    tensorMatrix (A + B) C = tensorMatrix A C + tensorMatrix B C := by
  ext i j
  simp [tensorMatrix_apply, Matrix.add_apply, add_mul]

/-- Scalar action: `tensorMatrix (c • A) B = c • tensorMatrix A B`. -/
theorem tensorMatrix_smul_left
    {m₁ n₁ m₂ n₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin (2^n₁)) (Fin (2^m₁)) ℂ)
    (B : Matrix (Fin (2^n₂)) (Fin (2^m₂)) ℂ) :
    tensorMatrix (c • A) B = c • tensorMatrix A B := by
  ext i j
  simp [tensorMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- `tensorMatrix 1 1 = 1` — tensor of identities is identity. -/
theorem tensorMatrix_one_one
    {n₁ n₂ : ℕ} :
    (tensorMatrix (1 : Matrix (Fin (2^n₁)) (Fin (2^n₁)) ℂ)
                  (1 : Matrix (Fin (2^n₂)) (Fin (2^n₂)) ℂ)
      : Matrix (Fin (2^(n₁+n₂))) (Fin (2^(n₁+n₂))) ℂ) = 1 := by
  ext i j
  simp only [tensorMatrix_apply, Matrix.one_apply, Fin.mk.injEq]
  by_cases h : i = j
  · subst h
    simp
  · rw [ite_eq_right h]
    rcases Decidable.em (i.val / 2^n₂ = j.val / 2^n₂) with hd | hd
    · rcases Decidable.em (i.val % 2^n₂ = j.val % 2^n₂) with hm | hm
      · refine absurd (Fin.ext ?_) h
        rw [← Nat.div_add_mod' i.val (2^n₂), ← Nat.div_add_mod' j.val (2^n₂), hd, hm]
      · rw [ite_eq_left hd, ite_eq_right hm]
        ring
    · rw [ite_eq_right hd]
      ring

/-- `repeatedBasisKet 1 b = if b = 0 then e₀ else e₁` (1-wire basis). -/
lemma repeatedBasisKet_one (b : Fin 2) (i : Fin (2^1)) :
    repeatedBasisKet 1 b i = if (b = 0 ∧ i = 0) ∨ (b = 1 ∧ i = 1) then 1 else 0 := by
  simp [repeatedBasisKet]

/-- Z(1,1,α) equals `!![1, 0; 0, e^{iα}]`.

    Structural proof: unfold `zSpiderMatrix` and `repeatedBasisKet`, then
    perform a 2×2 entry case-split. This is the same shape as the local
    `hZpi` proof in `xSpiderMatrix_one_one_pi` (ZXCalculus.lean) — a 2×2
    fin_cases is allowed by `Quantum/CLAUDE.md`'s matrix-entry pattern
    section; the blacklisted bash is the ≥4×4 variant. We avoid touching
    `hadamardMatrix` (which had a looping `eq_1` simp lemma) entirely. -/
lemma zSpiderMatrix_one_one (α : ℝ) :
    zSpiderMatrix 1 1 α = !![1, 0; 0, Complex.exp (Complex.I * α)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zSpiderMatrix, repeatedBasisKet, Matrix.of_apply, Fin.isValue]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- X(1,1,π) equals the Pauli σ_x matrix `!![0, 1; 1, 0]`.

    Structural proof: this is exactly the existing private lemma
    `xSpiderMatrix_one_one_pi` in `ZXCalculus.lean`, which is proved via
    the color-change `X = H · Z(π) · H` plus a 2×2 entry computation —
    no `hadamardMatrix.eq_1` simp loop, since the H entries are cached
    by hand. We re-prove the public-facing statement by the same
    `xSpiderMatrix = H · Z · H` decomposition (`color_change`-style)
    that the upstream private helper uses. -/
lemma xSpiderMatrix_pi : xSpiderMatrix 1 1 Real.pi = !![0, 1; 1, 0] := by
  -- xSpiderMatrix 1 1 π = H · Z(π) · H, and Z(π) = diag(1, e^{iπ}) = diag(1, -1).
  have hZpi : zSpiderMatrix 1 1 Real.pi = !![1, 0; 0, -1] := by
    have h_exp_pi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
      rw [show Complex.I * ↑Real.pi = ↑Real.pi * Complex.I by ring]
      exact Complex.exp_pi_mul_I
    rw [zSpiderMatrix_one_one Real.pi, h_exp_pi]
  -- Cache H entries to avoid the looping `hadamardMatrix.eq_1` simp lemma.
  have hH00 : hadamardMatrix 0 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH01 : hadamardMatrix 0 1 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH10 : hadamardMatrix 1 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH11 : hadamardMatrix 1 1 = -((↑(Real.sqrt 2) : ℂ)⁻¹) := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hinvsq : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ :=
    ofReal_sqrt2_inv_sq
  have hinvsq2 : (↑(Real.sqrt 2) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact hinvsq
  simp only [xSpiderMatrix, hadamardTensor_one_eq, hZpi]
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
       Matrix.cons_val_fin_one, Matrix.head_fin_const,
       Fin.mk_zero, Fin.mk_one, hH00, hH01, hH10, hH11, Fin.isValue] ;
     ring_nf) <;>
    (first | linear_combination hinvsq2 | linear_combination -hinvsq2
           | linear_combination 2 * hinvsq2 | linear_combination -2 * hinvsq2)

/-- Row permutation of the 2-qubit swap, as a function on `Fin (2^2)`. -/
def swapMatrixIdx : Fin (2 ^ 2) → Fin (2 ^ 2) := ![0, 2, 1, 3]

/-- Left multiplication by `swapMatrix` permutes the rows. -/
lemma swapMatrix_mul_apply {k : ℕ} (M : Matrix (Fin (2 ^ 2)) (Fin k) ℂ) (i : Fin (2 ^ 2))
    (j : Fin k) : (swapMatrix * M) i j = M (swapMatrixIdx i) j := by
  fin_cases i <;> simp [swapMatrix, swapMatrixIdx, Matrix.mul_apply, Fin.sum_univ_four]

/-- Right multiplication by `swapMatrix` permutes the columns. -/
lemma mul_swapMatrix_apply {k : ℕ} (M : Matrix (Fin k) (Fin (2 ^ 2)) ℂ) (i : Fin k)
    (j : Fin (2 ^ 2)) : (M * swapMatrix) i j = M i (swapMatrixIdx j) := by
  fin_cases j <;> simp [swapMatrix, swapMatrixIdx, Matrix.mul_apply, Fin.sum_univ_four]

/-- **Swap–tensor commutation**: `swap · (A⊗B) = (B⊗A) · swap`.
    Fundamental ZX swap-permutation fact for 2-qubit swap acting on a
    tensor product of single-qubit operators. -/
lemma swapMatrix_tensorMatrix_comm
    (A B : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) :
    swapMatrix * tensorMatrix A B = tensorMatrix B A * swapMatrix := by
  ext i j
  rw [swapMatrix_mul_apply, mul_swapMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [swapMatrixIdx, tensorMatrix_apply] <;> ring

/-- Specialisation: `swap` commutes with a symmetric tensor
    `tensorMatrix A A` (same factor on both sides). Immediate corollary
    of `swapMatrix_tensorMatrix_comm`. -/
lemma swapMatrix_tensorMatrix_self_comm
    (A : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) :
    swapMatrix * tensorMatrix A A = tensorMatrix A A * swapMatrix :=
  swapMatrix_tensorMatrix_comm A A

/-- Reassociation of `tensorMatrix` along the cast of the wire-count sum, entrywise. -/
theorem tensorMatrix_assoc_entry {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ)
    (C : Matrix (Fin (2 ^ n₃)) (Fin (2 ^ m₃)) ℂ)
    (i : Fin (2 ^ (n₁ + n₂ + n₃))) (j : Fin (2 ^ (m₁ + m₂ + m₃))) :
    tensorMatrix (tensorMatrix A B) C i j =
      tensorMatrix A (tensorMatrix B C)
        (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc n₁ n₂ n₃)) i)
        (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc m₁ m₂ m₃)) j) := by
  have h₁ : ∀ x b c : ℕ, x / 2 ^ c / 2 ^ b = x / 2 ^ (b + c) := fun x b c => by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm c]
  have h₂ : ∀ x b c : ℕ, x % 2 ^ (b + c) / 2 ^ c = x / 2 ^ c % 2 ^ b := fun x b c => by
    rw [Nat.add_comm b, pow_add, Nat.mod_mul_right_div_self]
  have h₃ : ∀ x b c : ℕ, x % 2 ^ (b + c) % 2 ^ c = x % 2 ^ c := fun x b c => by
    rw [Nat.add_comm b, pow_add, Nat.mod_mul_right_mod]
  simp only [tensorMatrix_apply, Fin.val_cast, h₁, h₂, h₃]
  rw [mul_assoc]

/-- **Tensor associativity for 2-qubit factors**:
    `(A⊗B)⊗C = A⊗(B⊗C)` when all three factors are 2×2 matrices. -/
lemma tensorMatrix_assoc_2x2
    (A B C : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) :
    (tensorMatrix (tensorMatrix A B) C : Matrix (Fin (2^3)) (Fin (2^3)) ℂ) =
      tensorMatrix A (tensorMatrix B C) := by
  ext i j
  exact tensorMatrix_assoc_entry A B C i j

/-- **Tensor associativity with (2, 2, 4) factor sizes**:
    `(A⊗B)⊗C = A⊗(B⊗C)` for A, B 2×2 and C 4×4. -/
lemma tensorMatrix_assoc_2_2_4
    (A B : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
    (C : Matrix (Fin (2^2)) (Fin (2^2)) ℂ) :
    (tensorMatrix (tensorMatrix A B) C : Matrix (Fin (2^4)) (Fin (2^4)) ℂ) =
      tensorMatrix A (tensorMatrix B C) := by
  ext i j
  exact tensorMatrix_assoc_entry A B C i j

/-- 3-wire `(swap⊗I) · ((A⊗A)⊗A) = ((A⊗A)⊗A) · (swap⊗I)`. -/
lemma swap_tensor3_left_self_comm
    (A : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) :
    tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) *
      tensorMatrix (tensorMatrix A A) A =
    tensorMatrix (tensorMatrix A A) A *
      tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) := by
  rw [tensorMatrix_mul, tensorMatrix_mul,
      swapMatrix_tensorMatrix_self_comm, one_mul, mul_one]

/-- 3-wire `(swap⊗I) · (A⊗(A⊗A)) = (A⊗(A⊗A)) · (swap⊗I)`.
    Derived via associativity from the "left" grouping variant. -/
lemma swap_tensor3_right_self_comm
    (A : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) :
    tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) *
      tensorMatrix A (tensorMatrix A A) =
    tensorMatrix A (tensorMatrix A A) *
      tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) := by
  rw [← tensorMatrix_assoc_2x2 A A A]
  exact swap_tensor3_left_self_comm A

/-- **Middle-swap commutes with symmetric 4-wire tensor**:
    `(I⊗swap⊗I) · (A⊗A⊗A⊗A) = (A⊗A⊗A⊗A) · (I⊗swap⊗I)` for any 2×2 A.

    Structural proof: tensorMatrix_mul on the outer I/A factor, then
    swap_tensor3_right_self_comm on the inner 3-wire piece. -/
lemma middleSwap_tensor4_self_comm
    (A : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) :
    tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
                 (tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)) *
      tensorMatrix A (tensorMatrix A (tensorMatrix A A)) =
    tensorMatrix A (tensorMatrix A (tensorMatrix A A)) *
      tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
                   (tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)) := by
  rw [tensorMatrix_mul, tensorMatrix_mul, one_mul, mul_one,
      swap_tensor3_right_self_comm]

/-- **Color-change corollary (right form)**: `Z(m,n,α) · H^{⊗m} = H^{⊗n} · X(m,n,α)`.
    Follows from `color_change` plus `hadamardTensor_sq`. -/
lemma zSpider_hadamardTensor_eq (m n : ℕ) (α : ℝ) :
    zSpiderMatrix m n α * hadamardTensor m =
      hadamardTensor n * xSpiderMatrix m n α := by
  rw [show xSpiderMatrix m n α =
        hadamardTensor n * zSpiderMatrix m n α * hadamardTensor m from rfl,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamardTensor_sq, Matrix.one_mul]

/-- **Color-change corollary (left form)**: `H^{⊗n} · Z(m,n,α) = X(m,n,α) · H^{⊗m}`. -/
lemma hadamardTensor_zSpider_eq (m n : ℕ) (α : ℝ) :
    hadamardTensor n * zSpiderMatrix m n α =
      xSpiderMatrix m n α * hadamardTensor m := by
  rw [show xSpiderMatrix m n α =
        hadamardTensor n * zSpiderMatrix m n α * hadamardTensor m from rfl,
      Matrix.mul_assoc, Matrix.mul_assoc, hadamardTensor_sq, Matrix.mul_one]

/-- Concrete-size color change for 2→1: `Z(2,1,0) · (H⊗H) = H · X(2,1,0)`.
    Stated in `hadamardTensor` form to satisfy dimension inference; downstream
    uses rewrite `hadamardTensor 1 = hadamardMatrix` etc. via the equalities below. -/
lemma zSpider_21_hadamard_eq :
    zSpiderMatrix 2 1 0 * hadamardTensor 2 =
      hadamardTensor 1 * xSpiderMatrix 2 1 0 :=
  zSpider_hadamardTensor_eq 2 1 0

/-- Concrete-size color change for 2→1 (left form): `H · Z(2,1,0) = X(2,1,0) · (H⊗H)`. -/
lemma hadamard_zSpider_21_eq :
    hadamardTensor 1 * zSpiderMatrix 2 1 0 =
      xSpiderMatrix 2 1 0 * hadamardTensor 2 :=
  hadamardTensor_zSpider_eq 2 1 0

/-- Concrete-size color change for 1→2 (left form): `(H⊗H) · Z(1,2,0) = X(1,2,0) · H`. -/
lemma hadamard_zSpider_12_eq :
    hadamardTensor 2 * zSpiderMatrix 1 2 0 =
      xSpiderMatrix 1 2 0 * hadamardTensor 1 :=
  hadamardTensor_zSpider_eq 1 2 0

end CatCrypt.Quantum.ZXCalculus.ZXDiagram
