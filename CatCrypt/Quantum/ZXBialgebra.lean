/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXCalculus
public import CatCrypt.Quantum.ZXHeavy
public import CatCrypt.Tactic.MatrixDecide

/-!
# ZX Bialgebra Rule (with middle swap)

Proof of the ZX bialgebra rule via **explicit concrete matrix forms** for the
four spiders `Z(1,2,0)`, `Z(2,1,0)`, `X(1,2,0)`, `X(2,1,0)`. This avoids the
heavy `16×16` tensor expansions that occur when the spiders are left in
abstract `zSpiderMatrix` / `xSpiderMatrix` forms.

We first derive
* `zSpiderMatrix 1 2 0 = !![1,0; 0,0; 0,0; 0,1]`
* `zSpiderMatrix 2 1 0 = !![1,0,0,0; 0,0,0,1]`
* `xSpiderMatrix 2 1 0 = (1/√2) • !![1,0,0,1; 0,1,1,0]`
* `xSpiderMatrix 1 2 0 = (1/√2) • !![1,0; 0,1; 0,1; 1,0]`

and close `bialgebra'` by substitution plus a concrete 4×4 matrix entrywise check.

## Main results

* `zSpider_fusion`, `xSpider_fusion` — spiders of one colour fuse and add their phases;
* `bialgebra'` — the bialgebra rule with a middle swap;
* `cnotGate_sq` — two CNOT gates in sequence are two parallel wires.
-/

@[expose] public section

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open scoped Matrix ComplexOrder
open Matrix Complex

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXCalculus.ZXDiagram

/-- `|0^n⟩` and `|1^n⟩` live at distinct indices when `n ≥ 1`. -/
lemma repeatedBasisKet_zero_ne_one_index {n : ℕ} (hn : 1 ≤ n) :
    (⟨0, two_pow_pos n⟩ : Fin (2 ^ n)) ≠ ⟨2 ^ n - 1, two_pow_sub_one_lt n⟩ := by
  intro h
  have h0 : (0 : ℕ) = 2 ^ n - 1 := Fin.mk.inj_iff.mp h
  have h2 : 2 ≤ 2 ^ n := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hn)
  omega

/-- Explicit entry form of `repeatedBasisKet n 0`. -/
lemma repeatedBasisKet_zero_apply (n : ℕ) (k : Fin (2 ^ n)) :
    repeatedBasisKet n 0 k = if k = ⟨0, two_pow_pos n⟩ then 1 else 0 := by
  unfold repeatedBasisKet
  by_cases h : k = ⟨0, two_pow_pos n⟩
  · rw [ite_eq_left (Or.inl ⟨rfl, h⟩), ite_eq_left h]
  · rw [ite_eq_right, ite_eq_right h]
    rintro (⟨_, hk⟩ | ⟨hc, _⟩)
    · exact h hk
    · exact absurd hc (by decide)

/-- Explicit entry form of `repeatedBasisKet n 1`. -/
lemma repeatedBasisKet_one_apply (n : ℕ) (k : Fin (2 ^ n)) :
    repeatedBasisKet n 1 k = if k = ⟨2 ^ n - 1, two_pow_sub_one_lt n⟩ then 1 else 0 := by
  unfold repeatedBasisKet
  by_cases h : k = ⟨2 ^ n - 1, two_pow_sub_one_lt n⟩
  · rw [ite_eq_left (Or.inr ⟨rfl, h⟩), ite_eq_left h]
  · rw [ite_eq_right, ite_eq_right h]
    rintro (⟨hc, _⟩ | ⟨_, hk⟩)
    · exact absurd hc (by decide)
    · exact h hk

/-- For `n ≥ 1`, `|0^n⟩` and `|1^n⟩` are orthogonal at each index. -/
lemma repeatedBasisKet_zero_mul_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (2 ^ n)) :
    repeatedBasisKet n 0 k * repeatedBasisKet n 1 k = 0 := by
  have hne := repeatedBasisKet_zero_ne_one_index hn
  rw [repeatedBasisKet_zero_apply, repeatedBasisKet_one_apply]
  by_cases h0 : k = ⟨0, two_pow_pos n⟩
  · rw [ite_eq_left h0, ite_eq_right]
    · ring
    · rw [h0]; exact hne
  · rw [ite_eq_right h0]; ring

/-- Sum of `repeatedBasisKet n b k * repeatedBasisKet n c k` over `k`: gives `1` if
    `b = c`, else `0` (for `n ≥ 1`). -/
lemma sum_repeatedBasisKet_mul_repeatedBasisKet
    {n : ℕ} (hn : 1 ≤ n) (b c : Fin 2) :
    ∑ k : Fin (2 ^ n), repeatedBasisKet n b k * repeatedBasisKet n c k =
      if b = c then 1 else 0 := by
  fin_cases b <;> fin_cases c
  · show ∑ k, repeatedBasisKet n 0 k * repeatedBasisKet n 0 k = 1
    rw [Finset.sum_eq_single (⟨0, two_pow_pos n⟩ : Fin (2^n))]
    · simp [repeatedBasisKet_zero_apply]
    · intro k _ hk
      rw [repeatedBasisKet_zero_apply, ite_eq_right hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  · show ∑ k, repeatedBasisKet n 0 k * repeatedBasisKet n 1 k = 0
    simp_rw [repeatedBasisKet_zero_mul_one hn, Finset.sum_const_zero]
  · show ∑ k, repeatedBasisKet n 1 k * repeatedBasisKet n 0 k = 0
    simp_rw [mul_comm, repeatedBasisKet_zero_mul_one hn, Finset.sum_const_zero]
  · show ∑ k, repeatedBasisKet n 1 k * repeatedBasisKet n 1 k = 1
    rw [Finset.sum_eq_single (⟨2^n - 1, two_pow_sub_one_lt n⟩ : Fin (2^n))]
    · simp [repeatedBasisKet_one_apply]
    · intro k _ hk
      rw [repeatedBasisKet_one_apply, ite_eq_right hk]; ring
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Spider fusion** for Z-spiders connected by a single wire of width `2^n`
    (with `n ≥ 1`):
    `Z(n,p,β) · Z(m,n,α) = Z(m,p,α+β)`. -/
theorem zSpider_fusion {m n p : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    zSpiderMatrix n p β * zSpiderMatrix m n α =
      zSpiderMatrix m p (α + β) := by
  ext i j
  simp only [zSpiderMatrix, Matrix.mul_apply, Matrix.of_apply]
  have key :
    ∀ (k : Fin (2^n)),
      (repeatedBasisKet p 0 i * repeatedBasisKet n 0 k +
        Complex.exp (Complex.I * β) * (repeatedBasisKet p 1 i * repeatedBasisKet n 1 k))
      * (repeatedBasisKet n 0 k * repeatedBasisKet m 0 j +
        Complex.exp (Complex.I * α) * (repeatedBasisKet n 1 k * repeatedBasisKet m 1 j)) =
      repeatedBasisKet p 0 i * repeatedBasisKet m 0 j *
          (repeatedBasisKet n 0 k * repeatedBasisKet n 0 k)
        + Complex.exp (Complex.I * α) *
            (repeatedBasisKet p 0 i * repeatedBasisKet m 1 j) *
            (repeatedBasisKet n 0 k * repeatedBasisKet n 1 k)
        + Complex.exp (Complex.I * β) *
            (repeatedBasisKet p 1 i * repeatedBasisKet m 0 j) *
            (repeatedBasisKet n 1 k * repeatedBasisKet n 0 k)
        + Complex.exp (Complex.I * α) * Complex.exp (Complex.I * β) *
            (repeatedBasisKet p 1 i * repeatedBasisKet m 1 j) *
            (repeatedBasisKet n 1 k * repeatedBasisKet n 1 k) := by
    intro k; ring
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_repeatedBasisKet_mul_repeatedBasisKet hn 0 0,
      sum_repeatedBasisKet_mul_repeatedBasisKet hn 0 1,
      sum_repeatedBasisKet_mul_repeatedBasisKet hn 1 0,
      sum_repeatedBasisKet_mul_repeatedBasisKet hn 1 1]
  rw [ite_eq_right (show (0 : Fin 2) ≠ 1 by decide),
      ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      ite_eq_left (show (0 : Fin 2) = 0 by rfl),
      ite_eq_left (show (1 : Fin 2) = 1 by rfl)]
  rw [show Complex.exp (Complex.I * ↑(α + β)) =
        Complex.exp (Complex.I * ↑α) * Complex.exp (Complex.I * ↑β) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]
  ring

/-- **X-spider fusion** (dual of `zSpider_fusion`): X-spiders connected by a
    single wire of width `2^n` (with `n ≥ 1`) fuse: `X(n,p,β) · X(m,n,α) = X(m,p,α+β)`.

    Proof via color change `X = H^{⊗n} · Z · H^{⊗m}` and `zSpider_fusion`:
    the Hadamards cancel in the middle via `hadamardTensor_sq`. -/
theorem xSpider_fusion {m n p : ℕ} (hn : 1 ≤ n) (α β : ℝ) :
    xSpiderMatrix n p β * xSpiderMatrix m n α =
      xSpiderMatrix m p (α + β) := by
  show (hadamardTensor p * zSpiderMatrix n p β * hadamardTensor n) *
       (hadamardTensor n * zSpiderMatrix m n α * hadamardTensor m) =
       hadamardTensor p * zSpiderMatrix m p (α + β) * hadamardTensor m
  have hHn : hadamardTensor n * hadamardTensor n = 1 := hadamardTensor_sq n
  calc (hadamardTensor p * zSpiderMatrix n p β * hadamardTensor n) *
       (hadamardTensor n * zSpiderMatrix m n α * hadamardTensor m)
      = hadamardTensor p * zSpiderMatrix n p β *
          ((hadamardTensor n * hadamardTensor n) * zSpiderMatrix m n α) * hadamardTensor m := by
        simp [Matrix.mul_assoc]
    _ = hadamardTensor p * (zSpiderMatrix n p β * zSpiderMatrix m n α) * hadamardTensor m := by
        rw [hHn, Matrix.one_mul, Matrix.mul_assoc (hadamardTensor p)]
    _ = hadamardTensor p * zSpiderMatrix m p (α + β) * hadamardTensor m := by
        rw [zSpider_fusion hn α β]

/-- `Z(1,2,0)` as an explicit 4×2 matrix. -/
lemma zSpiderMatrix_1_2_zero :
    zSpiderMatrix 1 2 0 = !![1, 0; 0, 0; 0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zSpiderMatrix, repeatedBasisKet, Matrix.of_apply, Fin.isValue]

/-- `Z(2,1,0)` as an explicit 2×4 matrix. -/
lemma zSpiderMatrix_2_1_zero :
    zSpiderMatrix 2 1 0 = !![1, 0, 0, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zSpiderMatrix, repeatedBasisKet, Matrix.of_apply, Fin.isValue]

private lemma hadamardTensor_two_tensor :
    hadamardTensor 2 = tensorMatrix (hadamardTensor 1) (hadamardTensor 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hadamardTensor, tensorMatrix_apply, hadamardMatrix,
      Matrix.of_apply, Matrix.one_apply, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Fin.isValue]

/-- `X(2,1,0)` as an explicit 2×4 matrix, scaled by `1/√2`.
    `X(2,1,0)|ab⟩ = (1/√2) |a⊕b⟩`. -/
lemma xSpiderMatrix_2_1_zero :
    xSpiderMatrix 2 1 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ • !![1, 0, 0, 1; 0, 1, 1, 0] := by
  have h1 : hadamardTensor 1 = hadamardMatrix := hadamardTensor_one_eq
  have h2 : hadamardTensor 2 = tensorMatrix (hadamardTensor 1) (hadamardTensor 1) :=
    hadamardTensor_two_tensor
  have hinv2 : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := ofReal_sqrt2_inv_sq
  show hadamardTensor 1 * zSpiderMatrix 2 1 0 * hadamardTensor 2 =
    (↑(Real.sqrt 2) : ℂ)⁻¹ • !![1, 0, 0, 1; 0, 1, 1, 0]
  rw [h1, h2, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [zSpiderMatrix, repeatedBasisKet, hadamardMatrix,
           tensorMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
           Matrix.vecHead, Matrix.vecTail,
           Fin.sum_univ_four, Fin.isValue,
           hinv2] <;>
     ring)

/-- `X(1,2,0)` as an explicit 4×2 matrix, scaled by `1/√2`. -/
lemma xSpiderMatrix_1_2_zero :
    xSpiderMatrix 1 2 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ • !![1, 0; 0, 1; 0, 1; 1, 0] := by
  have h1 : hadamardTensor 1 = hadamardMatrix := hadamardTensor_one_eq
  have h2 : hadamardTensor 2 = tensorMatrix (hadamardTensor 1) (hadamardTensor 1) :=
    hadamardTensor_two_tensor
  have hinv2 : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := ofReal_sqrt2_inv_sq
  show hadamardTensor 2 * zSpiderMatrix 1 2 0 * hadamardTensor 1 =
    (↑(Real.sqrt 2) : ℂ)⁻¹ • !![1, 0; 0, 1; 0, 1; 1, 0]
  rw [h2, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [zSpiderMatrix, repeatedBasisKet, hadamardMatrix,
           tensorMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
           Fin.sum_univ_four, Fin.isValue,
           hinv2] <;>
     ring)

/-- Short alias for the unscaled X(1,2,0) matrix. -/
abbrev Xm : Matrix (Fin (2^2)) (Fin (2^1)) ℂ := !![1, 0; 0, 1; 0, 1; 1, 0]

/-- Short alias for the unscaled Z(2,1,0) matrix. -/
abbrev Zm : Matrix (Fin (2^1)) (Fin (2^2)) ℂ := !![1, 0, 0, 0; 0, 0, 0, 1]

/-- The concrete 4×4 target matrix of bialgebra_concrete. -/
abbrev bialgebra_target : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1; 1, 0, 0, 0]

/-- **Step 3 (easy)**: `Xm * Zm = target`. Simple 4×2 · 2×4 computation. -/
lemma xSpider_mul_zSpider_concrete :
    (Xm * Zm : Matrix (Fin 4) (Fin 4) ℂ) = bialgebra_target := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xm, Zm, bialgebra_target, Matrix.mul_apply, Fin.sum_univ_two]

/-- `tensorMatrix Xm Xm` as an explicit `16 × 4` matrix. -/
def XXm : Matrix (Fin 16) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
    0, 1, 0, 0;
    0, 1, 0, 0;
    1, 0, 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1;
    0, 0, 0, 1;
    0, 0, 1, 0;
    0, 0, 1, 0;
    0, 0, 0, 1;
    0, 0, 0, 1;
    0, 0, 1, 0;
    1, 0, 0, 0;
    0, 1, 0, 0;
    0, 1, 0, 0;
    1, 0, 0, 0]

/-- `tensorMatrix Zm Zm` as an explicit `4 × 16` matrix. -/
def ZZm : Matrix (Fin 4) (Fin 16) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The middle-swap permutation matrix as an explicit `16 × 16` matrix. -/
def midSwapm : Matrix (Fin 16) (Fin 16) ℂ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- The product `midSwapm * XXm` as an explicit `16 × 4` matrix. -/
def midSwapXXm : Matrix (Fin 16) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 1, 0;
    0, 0, 0, 1;
    0, 1, 0, 0;
    1, 0, 0, 0;
    0, 0, 0, 1;
    0, 0, 1, 0;
    0, 0, 1, 0;
    0, 0, 0, 1;
    1, 0, 0, 0;
    0, 1, 0, 0;
    0, 0, 0, 1;
    0, 0, 1, 0;
    0, 1, 0, 0;
    1, 0, 0, 0]

lemma tensorMatrix_Xm_Xm : tensorMatrix Xm Xm = XXm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensorMatrix_apply, Xm, XXm]

lemma tensorMatrix_Zm_Zm : tensorMatrix Zm Zm = ZZm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tensorMatrix_apply, Zm, ZZm]

lemma tensorMatrix_one_swap_one :
    tensorMatrix (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)
      (tensorMatrix swapMatrix (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ)) = midSwapm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorMatrix_apply, swapMatrix, Matrix.one_apply, midSwapm]

lemma midSwapm_mul_XXm : midSwapm * XXm = midSwapXXm := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [midSwapm, XXm, midSwapXXm, Matrix.mul_apply, Fin.sum_univ_succ]

lemma ZZm_mul_midSwapXXm : ZZm * midSwapXXm = bialgebra_target := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ZZm, midSwapXXm, bialgebra_target, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Step 1 + 2 combined**: `tensor(Zm, Zm) * middleSwap * tensor(Xm, Xm) = target`.
    This is a 4×4 matrix identity. Each entry is a sum over `Fin 16 × Fin 16`
    of products of 0/1-valued entries — heavy but purely decidable. -/
lemma zSpider_tensor_middleSwap_xSpider :
    (tensorMatrix Zm Zm *
        (tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
          (tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)) *
          tensorMatrix Xm Xm)) = bialgebra_target := by
  rw [tensorMatrix_Xm_Xm, tensorMatrix_Zm_Zm, tensorMatrix_one_swap_one, midSwapm_mul_XXm,
    ZZm_mul_midSwapXXm]

/-- **Concrete integer-valued core of the bialgebra rule.**
    After substituting the explicit 4×2 form of `X(1,2,0)` and 2×4 form of
    `Z(2,1,0)` and cancelling the overall `1/√2` scalar, the bialgebra
    identity reduces to this pure 0/1-valued 4×4 matrix identity. -/
lemma bialgebra_concrete :
    Xm * Zm = tensorMatrix Zm Zm *
        (tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
          (tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)) *
          tensorMatrix Xm Xm) := by
  rw [xSpider_mul_zSpider_concrete, zSpider_tensor_middleSwap_xSpider]

/-- Scalar action on the right factor: `tensorMatrix A (c • B) = c • tensorMatrix A B`. -/
theorem tensorMatrix_smul_right {m₁ n₁ m₂ n₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) :
    tensorMatrix A (c • B) = c • tensorMatrix A B := by
  ext i j; simp [tensorMatrix_apply, Matrix.smul_apply, smul_eq_mul, mul_comm, mul_assoc]

/-- **Bialgebra rule** (ZX calculus, with middle-swap).

    `Z(2,1,0) ∘ X(1,2,0) ≃zx √2 · (X⊗X) ∘ (wire ⊗ swap ⊗ wire) ∘ (Z⊗Z)`

    Proof outline:
    1. Substitute each spider with its explicit matrix form.
    2. Pull the `1/√2` scalar out on the LHS, `(1/√2)²` on the RHS.
    3. The overall scalars match: `√2 · (1/2) = 1/√2`.
    4. What remains is the integer-valued `bialgebra_concrete`. -/
theorem bialgebra' :
    (.compose (.zSpider 2 1 0) (.xSpider 1 2 0) : ZXDiagram 2 2) ≃zx
      .compose (.compose ((.tensor (.xSpider 1 2 0) (.xSpider 1 2 0)) : ZXDiagram 2 4)
                         ((ZXDiagram.wire ⊗ᵈ (ZXDiagram.swap ⊗ᵈ ZXDiagram.wire)) : ZXDiagram 4 4))
               ((.tensor (.zSpider 2 1 0) (.zSpider 2 1 0)) : ZXDiagram 4 2) := by
  refine ⟨(↑(Real.sqrt 2) : ℂ), sqrt2_ne_zero, ?_⟩
  show xSpiderMatrix 1 2 0 * zSpiderMatrix 2 1 0 =
    (↑(Real.sqrt 2) : ℂ) •
      (tensorMatrix (zSpiderMatrix 2 1 0) (zSpiderMatrix 2 1 0) *
        (tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
          (tensorMatrix swapMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)) *
          tensorMatrix (xSpiderMatrix 1 2 0) (xSpiderMatrix 1 2 0)))
  rw [xSpiderMatrix_1_2_zero, zSpiderMatrix_2_1_zero,
      show (!![1, 0; 0, 1; 0, 1; 1, 0] : Matrix (Fin 4) (Fin 2) ℂ) = Xm from rfl,
      show (!![1, 0, 0, 0; 0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℂ) = Zm from rfl,
      tensorMatrix_smul_left (↑(Real.sqrt 2) : ℂ)⁻¹ Xm ((↑(Real.sqrt 2) : ℂ)⁻¹ • Xm),
      tensorMatrix_smul_right (↑(Real.sqrt 2) : ℂ)⁻¹ Xm Xm,
      Matrix.smul_mul, smul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
      show (↑(Real.sqrt 2) : ℂ) * ((↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹) =
          (↑(Real.sqrt 2) : ℂ)⁻¹ by
        rw [← mul_assoc, mul_inv_cancel₀ sqrt2_ne_zero, one_mul],
      bialgebra_concrete]

/-- Explicit 4×4 matrix form of `cnotGate` as `(1/√2) • CNOT_concrete`.

    Obtained by rewriting `X(2,1,0)` and `Z(1,2,0)` to their explicit integer
    matrix forms (`xSpiderMatrix_2_1_zero`, `zSpiderMatrix_1_2_zero`), pulling
    out the `1/√2` scalar, and verifying the remaining integer identity
    `tensor(1, X_mat) * tensor(Z_mat, 1) = CNOT_concrete`. -/
lemma cnotGate_denote_eq :
    denote cnotGate =
      (↑(Real.sqrt 2) : ℂ)⁻¹ •
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  show tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) (xSpiderMatrix 2 1 0) *
      tensorMatrix (zSpiderMatrix 1 2 0) (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) =
    (↑(Real.sqrt 2) : ℂ)⁻¹ •
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  rw [xSpiderMatrix_2_1_zero, zSpiderMatrix_1_2_zero,
      tensorMatrix_smul_right (↑(Real.sqrt 2) : ℂ)⁻¹
        (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) _,
      Matrix.smul_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_succ, Fin.isValue]

/-- **CNOT squared is identity** (up to scalar `1/2`).

    `cnotGate = (1/√2)·CNOT_standard`, so `cnotGate² = (1/2)·I`.
    Proof: substitute the explicit matrix form (`cnotGate_denote_eq`),
    pull out the scalar `((1/√2))² = 1/2` to match, then verify the
    pure integer identity `CNOT_concrete² = I_4`. -/
theorem cnotGate_sq : (cnotGate ⊚ cnotGate) ≃zx .tensor .wire .wire := by
  refine ⟨(1/2 : ℂ), by norm_num, ?_⟩
  have hinv2 : (↑(Real.sqrt 2) : ℂ)⁻¹ * (↑(Real.sqrt 2) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := ofReal_sqrt2_inv_sq
  show denote cnotGate * denote cnotGate =
    (1/2 : ℂ) • tensorMatrix (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
                              (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)
  rw [cnotGate_denote_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv2,
      show ((2 : ℂ)⁻¹) = (1/2 : ℂ) by norm_num]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorMatrix_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_four, Fin.isValue]

end CatCrypt.Quantum.ZXCalculus.ZXDiagram
