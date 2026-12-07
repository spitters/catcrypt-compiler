/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredCheck
public import CatCrypt.Quantum.GateUnitarity
public import CatCrypt.Quantum.ControlledProjections
public import CatCrypt.Quantum.ZXCalculus
public import CatCryptCore.Tactics.AutoDispatchCore

/-!
# Closing concrete gate identities by exact evaluation

An identity between complex matrices built from the constant gate matrices of the codebase, the
ZX matrices at phases `k π/4`, matrix literals and diagonal matrices with entries in `Z8`, by
products, sums, differences, scalar multiples, conjugate transposes, Kronecker products and
`tensorMatrix`, is read as the image under `Matrix.map _ Z8.toComplex` of an identity between
matrices over `Z8 = Q(ζ)`, which `decide +kernel` checks exactly. The matrices may be
rectangular.

## Main definitions

* `z8_decide` — the tactic: rewrite the gate constants, the ZX matrices and the phases to their
  `Z8` forms, unfold the other complex matrix constants (`z8_unfold_consts`) and ZX diagram
  constants (`z8_unfold_diagrams`), read literals, scalars and operations as images
  (`z8_reify`), evaluate closed index arithmetic (`z8_eval_indices`), and close the equality
  of `Z8` matrices by `decide +kernel`, reporting a false identity as false
  (`z8_decide_kernel`).
* `kronZ8`, `tensorZ8`, `hadamardTensorZ8`, `swapZ` — the Kronecker product, the ZX tensor
  product, the Hadamard tensor powers and the swap gate over `Z8`.

## Main results

* `toC_hadamardZ`, `toC_pauliXZ`, `toC_pauliYZ`, `toC_pauliZZ`, `toC_phaseSZ`, `toC_tGateZ`,
  `toC_tDaggerZ`, `toC_proj0Z`, `toC_proj1Z`, `toC_czZ`, `toC_cnotZ`, `toC_swapZ` — the `Z8`
  matrices of the gate constants have the constants as their image under `toC`.
* `toC_negOneZ8`, `toC_zeroZ8`, `toC_subZ8` — `toC` of the negation scaling, of the zero matrix
  and of a difference.
* `map_mul_eq`, `map_add_eq`, `map_sub_eq`, `map_smul_eq`, `conjTranspose_map_eq`,
  `kronecker_map_eq`, `tensorMatrix_map_eq`, `diagonal_toComplex`, `of_toComplex` — the
  operations and literals on images of `Z8` matrices of any shape.
* `hadamardMatrix_eq_map`, `hadamardTensor_eq_map`, `zSpiderMatrix_eq_map`, `swapMatrix_eq_map`
  — the ZX matrices as images.
* `exp_I_mul_nat_pi_div_four` — `exp(i k π/4)` is the image of `ζ^k`, with the instances at
  `π/4`, `π/2`, `π`, `-π/4` and `0`.
* `pauliX_mul_self_z8`, `pauliZ_mul_pauliX_z8`, `phaseS_mul_pauliZ_z8`,
  `pauliX_proj0_pauliX_z8`, `czGate_mul_self_z8`, `tGate_sq_eq_phaseS_z8`,
  `hadamard_pauliX_hadamard_z8`, `hadamard_pauliZ_hadamard_z8`, `hadamard_sq_z8` — the
  identities of `GottesmanKnill`, `ControlledProjections` and `GateUnitarity` re-proved by
  `z8_decide`.
* `tGate_mul_tDaggerGate_z8`, `proj0_sub_proj1_z8`, `cnot_eq_ctrl_z8`,
  `czGate_mul_phaseS_phaseS_z8`, `zSpiderMatrix_1_2_zero_z8`, `xSpiderMatrix_2_1_zero_z8`,
  `hadamardTensor_two_tensor_z8` and the other theorems of the section on the extended
  dictionary — identities of `GateUnitarity`, `ControlledProjections`, `GottesmanKnill`,
  `KAKSmall`, `ZXCalculus` and `ZXBridge` re-proved by `z8_decide`.
* `pauliX_mul_self_auto`, `czGate_mul_self_auto`, `hadamard_pauliX_hadamard_auto`,
  `tGate_mul_tDaggerGate_auto`, `cnot_eq_ctrl_auto`, `zSpider_quarter_pi_eq_tGate_auto`,
  `zyz_instance_auto` — identities proved by `catcrypt_auto`, which reaches `z8_decide`
  through the shape "Z8 gate identity": an equation that mentions a gate constant of the
  dictionary, or an equation of complex matrices that mentions `Matrix.of`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QPredSat CatCrypt.Quantum.QPredCheck
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.Programs.Qubit

namespace CatCrypt.Quantum.QPredAuto

/-- Equality of square matrices over `Z8` is decidable entrywise. -/
instance instDecidableEqMatZ8 {k : ℕ} : DecidableEq (Matrix (Fin k) (Fin k) Z8) :=
  inferInstanceAs (DecidableEq (Fin k → Fin k → Z8))

/-! ## Bridges from the `Z8` matrices to the constants -/

/-- The image of the `Z8` matrix `hadamardZ` is `hadamard`. -/
theorem toC_hadamardZ : toC hadamardZ = hadamard :=
  (toC_eq_mapMatrix _).trans hadamardZ_map

/-- The image of the `Z8` matrix `pauliXZ` is `pauliX`. -/
theorem toC_pauliXZ : toC pauliXZ = pauliX :=
  (toC_eq_mapMatrix _).trans pauliXZ_map

/-- The image of the `Z8` matrix `pauliYZ` is `pauliY`. -/
theorem toC_pauliYZ : toC pauliYZ = pauliY :=
  (toC_eq_mapMatrix _).trans pauliYZ_map

/-- The image of the `Z8` matrix `pauliZZ` is `pauliZ`. -/
theorem toC_pauliZZ : toC pauliZZ = pauliZ :=
  (toC_eq_mapMatrix _).trans pauliZZ_map

/-- The image of the `Z8` matrix `phaseSZ` is `phaseS`. -/
theorem toC_phaseSZ : toC phaseSZ = phaseS :=
  (toC_eq_mapMatrix _).trans phaseSZ_map

/-- The image of the `Z8` matrix `tGateZ` is `tGate`. -/
theorem toC_tGateZ : toC tGateZ = tGate :=
  (toC_eq_mapMatrix _).trans tGateZ_map

/-- The image of the `Z8` matrix `czZ` is `czGate`. -/
theorem toC_czZ : toC czZ = QCircuit.czGate :=
  (toC_eq_mapMatrix _).trans czZ_map

/-- The image of the `Z8` matrix `cnotZ` is `cnot`. -/
theorem toC_cnotZ : toC cnotZ = cnot :=
  (toC_eq_mapMatrix _).trans cnotZ_map

/-- The image of the `Z8` matrix `proj0Z` is `proj0`. -/
theorem toC_proj0Z : toC proj0Z = proj0 := by
  rw [toC_eq_mapMatrix]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [proj0Z, mat2, proj0]

/-- The image of the `Z8` matrix `proj1Z` is `proj1`. -/
theorem toC_proj1Z : toC proj1Z = proj1 := by
  rw [toC_eq_mapMatrix]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [proj1Z, mat2, proj1]

/-- Scaling by `-1` over `Z8` is the scalar `(-1 : ℂ)` over the image. -/
theorem toC_negOneZ8 {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) :
    toC (scaleZ8 (-1) M) = (-1 : ℂ) • toC M := by
  rw [toC_scaleZ8]
  simp

/-- Equal matrices over `Z8` have equal images. -/
theorem toC_congr {k : ℕ} {S T : Matrix (Fin k) (Fin k) Z8} (h : S = T) : toC S = toC T :=
  congrArg toC h

/-! ## Further constants and operations -/

/-- The image of the `Z8` matrix `tDaggerZ` is `tDaggerGate`. -/
theorem toC_tDaggerZ : toC tDaggerZ = tDaggerGate :=
  (toC_eq_mapMatrix _).trans tDaggerZ_map

/-- The image of the zero matrix over `Z8` is the zero matrix. -/
theorem toC_zeroZ8 {k : ℕ} : toC (0 : Matrix (Fin k) (Fin k) Z8) = 0 := by
  simp only [toC_eq_mapMatrix, map_zero]

/-- `toC` preserves differences. -/
theorem toC_subZ8 {k : ℕ} (S T : Matrix (Fin k) (Fin k) Z8) :
    toC (S - T) = toC S - toC T := by
  simp only [toC_eq_mapMatrix, map_sub]

/-! ## Matrices over `Z8` of any shape

The second stage of `z8_decide` reads every complex matrix as `M.map Z8.toComplex` for a
matrix `M` over `Z8`, of any shape: entries `0`, `1`, numerals, `Complex.I`, `√2`, their
sums, products, negations and the inverses of numerals and of `√2` become images of `Z8`
elements, and matrix literals, `Matrix.diagonal`, products, sums, differences, scalar
multiples, conjugate transposes and Kronecker products of images become images. -/

/-- Equality of matrices over `Z8` of any shape is decidable entrywise. -/
instance instDecidableEqMatZ8Rect {a b : ℕ} : DecidableEq (Matrix (Fin a) (Fin b) Z8) :=
  inferInstanceAs (DecidableEq (Fin a → Fin b → Z8))

/-- Unfolding lemma of `toC`: the entrywise image under `Z8.toComplex`. -/
theorem toC_eq_map {k : ℕ} (T : Matrix (Fin k) (Fin k) Z8) : toC T = T.map Z8.toComplex := by
  ext i j
  simp [toC]

/-- Equal matrices over `Z8` have equal images. -/
theorem map_toComplex_congr {a b : ℕ} {S T : Matrix (Fin a) (Fin b) Z8} (h : S = T) :
    S.map Z8.toComplex = T.map Z8.toComplex :=
  congrArg (Matrix.map · Z8.toComplex) h

/-- `0` is the image of `0`. -/
theorem zero_eq_toComplex : (0 : ℂ) = Z8.toComplex 0 := (map_zero _).symm

/-- `1` is the image of `1`. -/
theorem one_eq_toComplex : (1 : ℂ) = Z8.toComplex 1 := (map_one _).symm

/-- A numeral is the image of the numeral. -/
theorem ofNat_eq_toComplex (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : ℂ) = Z8.toComplex (OfNat.ofNat n) := (map_ofNat _ n).symm

/-- `Complex.I` is the image of `ζ²`. -/
theorem I_eq_toComplex : Complex.I = Z8.toComplex ⟨0, 0, 1, 0⟩ := toComplex_I.symm

/-- `√2` is the image of `ζ - ζ³`. -/
theorem ofReal_sqrt_two_eq_toComplex :
    ((Real.sqrt 2 : ℝ) : ℂ) = Z8.toComplex ⟨0, 1, 0, -1⟩ := by
  apply Complex.ext
  · simp [Z8.toComplex_re]
    ring
  · simp [Z8.toComplex_im]

/-- The inverse of the image of `ζ - ζ³` is the image of `invSqrt2`. -/
theorem toComplex_sqrt_two_inv :
    (Z8.toComplex ⟨0, 1, 0, -1⟩)⁻¹ = Z8.toComplex invSqrt2 := by
  rw [← ofReal_sqrt_two_eq_toComplex, toComplex_invSqrt2]
  push_cast
  simp

/-- The inverse of the image of a numeral is the image of a rational. -/
theorem toComplex_ofNat_inv (n : ℕ) [n.AtLeastTwo] :
    (Z8.toComplex (no_index (OfNat.ofNat n)))⁻¹ = Z8.toComplex (Z8.ofRat (OfNat.ofNat n)⁻¹) := by
  rw [toComplex_ofRat, map_ofNat]
  push_cast
  rfl

/-- Sums of images are images. -/
theorem toComplex_add_eq (x y : Z8) :
    Z8.toComplex x + Z8.toComplex y = Z8.toComplex (x + y) := (map_add _ x y).symm

/-- Products of images are images. -/
theorem toComplex_mul_eq (x y : Z8) :
    Z8.toComplex x * Z8.toComplex y = Z8.toComplex (x * y) := (map_mul _ x y).symm

/-- Differences of images are images. -/
theorem toComplex_sub_eq (x y : Z8) :
    Z8.toComplex x - Z8.toComplex y = Z8.toComplex (x - y) := (map_sub _ x y).symm

/-- Negations of images are images. -/
theorem toComplex_neg_eq (x : Z8) : -Z8.toComplex x = Z8.toComplex (-x) := (map_neg _ x).symm

/-- A vector literal of images is the image of a vector literal. -/
theorem vecCons_toComplex {k : ℕ} (x : Z8) (v : Fin k → Z8) :
    Matrix.vecCons (Z8.toComplex x) (fun i => Z8.toComplex (v i)) =
      fun i => Z8.toComplex (Matrix.vecCons x v i) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The empty vector is the image of the empty vector. -/
theorem vecEmpty_toComplex : (![] : Fin 0 → ℂ) = fun i => Z8.toComplex (![] i) := by
  ext i
  exact i.elim0

/-- A literal of image rows is the image of a literal. -/
theorem vecCons_row_toComplex {k b : ℕ} (r : Fin b → Z8) (R : Fin k → Fin b → Z8) :
    Matrix.vecCons (fun j => Z8.toComplex (r j)) (fun i j => Z8.toComplex (R i j)) =
      fun i j => Z8.toComplex (Matrix.vecCons r R i j) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The empty family of rows is the image of the empty family. -/
theorem vecEmpty_row_toComplex {b : ℕ} :
    (![] : Fin 0 → Fin b → ℂ) = fun i j => Z8.toComplex ((![] : Fin 0 → Fin b → Z8) i j) := by
  ext i
  exact i.elim0

/-- A matrix given entrywise by images is the image of a matrix over `Z8`. -/
theorem of_toComplex {a b : ℕ} (R : Fin a → Fin b → Z8) :
    Matrix.of (fun i j => Z8.toComplex (R i j)) = (Matrix.of R).map Z8.toComplex := by
  ext i j
  simp

/-- A diagonal matrix of images is the image of a diagonal matrix. -/
theorem diagonal_toComplex {k : ℕ} (v : Fin k → Z8) :
    Matrix.diagonal (fun i => Z8.toComplex (v i)) = (Matrix.diagonal v).map Z8.toComplex := by
  ext i j
  by_cases h : i = j <;> simp [h]

/-- The zero matrix is the image of the zero matrix. -/
theorem zero_eq_map {a b : ℕ} :
    (0 : Matrix (Fin a) (Fin b) ℂ) = (0 : Matrix (Fin a) (Fin b) Z8).map Z8.toComplex := by
  ext i j
  simp

/-- The identity matrix is the image of the identity matrix. -/
theorem one_eq_map {k : ℕ} :
    (1 : Matrix (Fin k) (Fin k) ℂ) = (1 : Matrix (Fin k) (Fin k) Z8).map Z8.toComplex := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Products of images are images. -/
theorem map_mul_eq {a b c : ℕ} (M : Matrix (Fin a) (Fin b) Z8) (N : Matrix (Fin b) (Fin c) Z8) :
    M.map Z8.toComplex * N.map Z8.toComplex = (M * N).map Z8.toComplex :=
  (Matrix.map_mul).symm

/-- Sums of images are images. -/
theorem map_add_eq {a b : ℕ} (M N : Matrix (Fin a) (Fin b) Z8) :
    M.map Z8.toComplex + N.map Z8.toComplex = (M + N).map Z8.toComplex := by
  ext i j
  simp

/-- Differences of images are images. -/
theorem map_sub_eq {a b : ℕ} (M N : Matrix (Fin a) (Fin b) Z8) :
    M.map Z8.toComplex - N.map Z8.toComplex = (M - N).map Z8.toComplex := by
  ext i j
  simp

/-- Negations of images are images. -/
theorem map_neg_eq {a b : ℕ} (M : Matrix (Fin a) (Fin b) Z8) :
    -M.map Z8.toComplex = (-M).map Z8.toComplex := by
  ext i j
  simp

/-- A scalar multiple of an image by an image is an image. -/
theorem map_smul_eq {a b : ℕ} (c : Z8) (M : Matrix (Fin a) (Fin b) Z8) :
    Z8.toComplex c • M.map Z8.toComplex = (c • M).map Z8.toComplex := by
  ext i j
  simp

/-- The conjugate transpose of an image is the image of the conjugated transpose. -/
theorem conjTranspose_map_eq {a b : ℕ} (M : Matrix (Fin a) (Fin b) Z8) :
    (M.map Z8.toComplex)ᴴ = (Mᵀ.map Z8.conj).map Z8.toComplex := by
  ext i j
  simp [Z8.toComplex_conj]

/-- The star of a square image is the image of the conjugated transpose. -/
theorem star_map_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) :
    star (M.map Z8.toComplex) = (Mᵀ.map Z8.conj).map Z8.toComplex := by
  rw [Matrix.star_eq_conjTranspose, conjTranspose_map_eq]

/-! ## Kronecker and tensor products -/

/-- The Kronecker product over `Z8`, indexed as `TensorProduct.kronecker`. -/
def kronZ8 {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) Z8) (B : Matrix (Fin d₂) (Fin d₂) Z8) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) Z8 :=
  Matrix.of fun i j =>
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- The Kronecker product of images is the image of `kronZ8`. -/
theorem kronecker_map_eq {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) Z8)
    (B : Matrix (Fin d₂) (Fin d₂) Z8) :
    TensorProduct.kronecker (A.map Z8.toComplex) (B.map Z8.toComplex) =
      (kronZ8 A B).map Z8.toComplex := by
  ext i j
  simp [TensorProduct.kronecker_apply, TensorProduct.finProdEquiv, kronZ8]

/-- The tensor product of `ZXDiagram.tensorMatrix` over `Z8`, by division and remainder of
the indices. -/
def tensorZ8 {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) Z8)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) Z8) :
    Matrix (Fin (2 ^ (n₁ + n₂))) (Fin (2 ^ (m₁ + m₂))) Z8 :=
  Matrix.of fun i j =>
    A ⟨i.val / 2 ^ n₂, Nat.div_lt_of_lt_mul (show i.val < 2 ^ n₂ * 2 ^ n₁
        from mul_comm (2 ^ n₁) (2 ^ n₂) ▸ pow_add 2 n₁ n₂ ▸ i.isLt)⟩
      ⟨j.val / 2 ^ m₂, Nat.div_lt_of_lt_mul (show j.val < 2 ^ m₂ * 2 ^ m₁
        from mul_comm (2 ^ m₁) (2 ^ m₂) ▸ pow_add 2 m₁ m₂ ▸ j.isLt)⟩ *
    B ⟨i.val % 2 ^ n₂, Nat.mod_lt _ (Nat.two_pow_pos n₂)⟩
      ⟨j.val % 2 ^ m₂, Nat.mod_lt _ (Nat.two_pow_pos m₂)⟩

/-- `tensorMatrix` of images is the image of `tensorZ8`. -/
theorem tensorMatrix_map_eq {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) Z8)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) Z8) :
    ZXCalculus.ZXDiagram.tensorMatrix (A.map Z8.toComplex) (B.map Z8.toComplex) =
      (tensorZ8 A B).map Z8.toComplex := by
  ext i j
  simp [ZXCalculus.ZXDiagram.tensorMatrix_apply, tensorZ8]

/-! ## Swap and the ZX matrices -/

/-- The swap gate over `Z8`. -/
def swapZ : Matrix (Fin 4) (Fin 4) Z8 :=
  Matrix.of ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]

/-- The image of the `Z8` matrix `swapZ` is `Programs.Qubit.swap`. -/
theorem toC_swapZ : toC swapZ = Programs.Qubit.swap := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toC, swapZ, Programs.Qubit.swap]

/-- `swapMatrix` is the image of `swapZ`. -/
theorem swapMatrix_eq_map :
    ZXCalculus.ZXDiagram.swapMatrix =
      @Matrix.map (Fin (2 ^ 2)) (Fin (2 ^ 2)) Z8 ℂ swapZ Z8.toComplex := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [swapZ, ZXCalculus.ZXDiagram.swapMatrix]

/-- `hadamardMatrix` is the image of `hadamardZ`. -/
theorem hadamardMatrix_eq_map : ZXCalculus.ZXDiagram.hadamardMatrix = hadamardZ.map Z8.toComplex :=
  hadamardZ_map.symm

/-- The `n`-fold tensor power of `hadamardZ`, by the recursion of `hadamardTensor`. -/
def hadamardTensorZ8 : (n : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) Z8
  | 0 => 1
  | n + 1 => Matrix.of fun i j =>
      hadamardZ ⟨i.val / 2 ^ n, Nat.div_lt_of_lt_mul (by rw [pow_succ] at i; omega)⟩
          ⟨j.val / 2 ^ n, Nat.div_lt_of_lt_mul (by rw [pow_succ] at j; omega)⟩ *
        hadamardTensorZ8 n ⟨i.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
          ⟨j.val % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

/-- `hadamardTensor n` is the image of `hadamardTensorZ8 n`. -/
theorem hadamardTensor_eq_map (n : ℕ) :
    ZXCalculus.ZXDiagram.hadamardTensor n = (hadamardTensorZ8 n).map Z8.toComplex := by
  induction n with
  | zero => exact one_eq_map
  | succ n ih =>
    ext i j
    rw [ZXCalculus.ZXDiagram.hadamardTensor_succ_apply, ih, hadamardMatrix_eq_map]
    simp [hadamardTensorZ8]

/-- The `Z`-spider matrix is the sum of the images of its two `0/1` parts, the second scaled
by its phase. -/
theorem zSpiderMatrix_eq_map (m n : ℕ) (α : ℝ) :
    ZXCalculus.ZXDiagram.zSpiderMatrix m n α =
      (Matrix.of fun (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) =>
          if i.val = 0 ∧ j.val = 0 then (1 : Z8) else 0).map Z8.toComplex +
        Complex.exp (Complex.I * α) •
          (Matrix.of fun (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) =>
            if i.val = 2 ^ n - 1 ∧ j.val = 2 ^ m - 1 then (1 : Z8) else 0).map Z8.toComplex := by
  ext i j
  simp only [ZXCalculus.ZXDiagram.zSpiderMatrix, ZXCalculus.ZXDiagram.repeatedBasisKet,
    Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Fin.ext_iff]
  grind

/-! ## Phases at multiples of `π/4` -/

/-- `exp(i k π/4)` is the image of `ζ^k`. -/
theorem exp_I_mul_nat_pi_div_four (k : ℕ) :
    Complex.exp (Complex.I * ((k * Real.pi / 4 : ℝ) : ℂ)) = Z8.toComplex (Z8.zeta ^ k) := by
  rw [map_pow, toComplex_zeta, zetaC_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `exp(i π/4)` is the image of `ζ`. -/
theorem exp_I_pi_div_four_eq : Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
    Z8.toComplex Z8.zeta := by
  simpa using exp_I_mul_nat_pi_div_four 1

/-- `exp(i π/2)` is the image of `ζ²`. -/
theorem exp_I_pi_div_two_eq : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) =
    Z8.toComplex (Z8.zeta ^ 2) := by
  rw [← exp_I_mul_nat_pi_div_four 2]
  congr 3
  push_cast
  ring

/-- `exp(i π)` is the image of `ζ⁴`. -/
theorem exp_I_pi_eq : Complex.exp (Complex.I * (Real.pi : ℂ)) = Z8.toComplex (Z8.zeta ^ 4) := by
  rw [← exp_I_mul_nat_pi_div_four 4]
  congr 2
  push_cast
  ring

/-- `exp(-i π/4)` is the image of the conjugate of `ζ`. -/
theorem exp_I_neg_pi_div_four_eq : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) =
    Z8.toComplex (Z8.conj Z8.zeta) := by
  rw [toComplex_conj_zeta]
  congr 1
  push_cast
  ring

/-- `exp(i · 0)` is the image of `1`. -/
theorem exp_I_zero_eq : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = Z8.toComplex 1 := by
  simp

/-! ## Unfolding of complex matrix constants -/

open Lean Meta Elab Tactic in
/-- Unfold in the goal every definition without arguments whose type is a complex matrix
`Matrix _ _ ℂ`, repeatedly. -/
elab "z8_unfold_consts" : tactic => withMainContext do
  let env ← getEnv
  let p : Name → Bool := fun n =>
    match env.find? n with
    | some (.defnInfo d) =>
      d.type.isAppOfArity ``Matrix 3 && (d.type.getArg! 2).isConstOf ``Complex
    | _ => false
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← deltaExpand t p
  unless t' == t do
    replaceMainGoal [← g.replaceTargetDefEq t']

open Lean Meta Elab Tactic in
/-- Unfold in the goal every definition without arguments whose type is a ZX diagram
`ZXCalculus.ZXDiagram _ _`, repeatedly. -/
elab "z8_unfold_diagrams" : tactic => withMainContext do
  let env ← getEnv
  let p : Name → Bool := fun n =>
    match env.find? n with
    | some (.defnInfo d) => d.type.isAppOfArity ``ZXCalculus.ZXDiagram 2
    | _ => false
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t' ← deltaExpand t p
  unless t' == t do
    replaceMainGoal [← g.replaceTargetDefEq t']

open Lean Meta Elab Tactic in
/-- Replace in the goal each closed sum, difference, product or power of natural numbers by
its value, so that index types such as `Fin (2 ^ 2)` and `Fin (2 * 2)` read `Fin 4`. -/
elab "z8_eval_indices" : tactic => withMainContext do
  let isNatOp : Expr → Bool := fun e =>
    (e.isAppOfArity ``HPow.hPow 6 || e.isAppOfArity ``HMul.hMul 6 ||
      e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6) &&
      (e.getArg! 0).isConstOf ``Nat && !e.hasLooseBVars && !e.hasFVar && !e.hasMVar
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let t₂ ← Meta.transform t (pre := fun e => do
    if isNatOp e then
      let r ← withTransparency .default <| whnf e
      if let some n := r.rawNatLit? then return .done (mkNatLit n)
      if let some n ← (evalNat r).run then return .done (mkNatLit n)
    return .continue)
  unless t₂ == t do
    replaceMainGoal [← g.replaceTargetDefEq t₂]

/-! ## The tactic -/

/-- Read literals, scalars and operations on complex matrices as images of matrices over `Z8`;
a stage of `z8_decide`. -/
macro "z8_reify" : tactic =>
  `(tactic| simp only [CatCrypt.Quantum.QPredAuto.toC_eq_map,
          CatCrypt.Quantum.QPredAuto.zero_eq_toComplex,
          CatCrypt.Quantum.QPredAuto.one_eq_toComplex,
          CatCrypt.Quantum.QPredAuto.ofNat_eq_toComplex, CatCrypt.Quantum.QPredAuto.I_eq_toComplex,
          Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one, div_eq_mul_inv,
          CatCrypt.Quantum.QPredAuto.ofReal_sqrt_two_eq_toComplex,
          CatCrypt.Quantum.QPredAuto.toComplex_sqrt_two_inv,
          CatCrypt.Quantum.QPredAuto.toComplex_ofNat_inv,
          CatCrypt.Quantum.QPredAuto.toComplex_add_eq, CatCrypt.Quantum.QPredAuto.toComplex_mul_eq,
          CatCrypt.Quantum.QPredAuto.toComplex_sub_eq, CatCrypt.Quantum.QPredAuto.toComplex_neg_eq,
          CatCrypt.Quantum.QPredAuto.vecCons_toComplex,
          CatCrypt.Quantum.QPredAuto.vecEmpty_toComplex,
          CatCrypt.Quantum.QPredAuto.vecCons_row_toComplex,
          CatCrypt.Quantum.QPredAuto.vecEmpty_row_toComplex,
          CatCrypt.Quantum.QPredAuto.of_toComplex, CatCrypt.Quantum.QPredAuto.diagonal_toComplex,
          CatCrypt.Quantum.QPredAuto.zero_eq_map, CatCrypt.Quantum.QPredAuto.one_eq_map,
          CatCrypt.Quantum.QPredAuto.map_mul_eq, CatCrypt.Quantum.QPredAuto.map_add_eq,
          CatCrypt.Quantum.QPredAuto.map_sub_eq, CatCrypt.Quantum.QPredAuto.map_neg_eq,
          CatCrypt.Quantum.QPredAuto.map_smul_eq, CatCrypt.Quantum.QPredAuto.conjTranspose_map_eq,
          CatCrypt.Quantum.QPredAuto.star_map_eq, CatCrypt.Quantum.QPredAuto.kronecker_map_eq,
          CatCrypt.Quantum.QPredAuto.tensorMatrix_map_eq])

open Lean Meta Elab Tactic in
/-- Close a goal by `decide +kernel`; when that fails and `decide +kernel` proves the negation
of the goal, fail with the message `z8_decide: the identity is false over Z8`, and otherwise
fail with the error of `decide +kernel` on the goal. A stage of `z8_decide`. -/
elab "z8_decide_kernel" : tactic => withMainContext do
  let g ← getMainGoal
  let s ← saveState
  try
    evalTactic (← `(tactic| decide +kernel))
  catch e =>
    s.restore
    let t ← instantiateMVars (← g.getType)
    let ng ← mkFreshExprMVar (mkNot t)
    let refuted ← try
        setGoals [ng.mvarId!]
        evalTactic (← `(tactic| decide +kernel))
        pure true
      catch _ => pure false
    s.restore
    if refuted then throwError "z8_decide: the identity is false over Z8"
    throw e

/-- Close an equation between complex matrices by exact evaluation over `Z8`: unfold the ZX
diagram constants; rewrite `denote`, the gate constants, the ZX matrices and the phases
`exp(i k π/4)` to images of `Z8` matrices; unfold the other complex matrix constants; read
literals, scalars and operations as images (`z8_reify`); evaluate closed index arithmetic,
rewrite the remaining `tensorMatrix` of images by `erw` and read again; then compare the
`Z8` matrices by `decide +kernel` (`z8_decide_kernel`). -/
macro "z8_decide" : tactic =>
  `(tactic| (
    z8_unfold_diagrams
    (try simp only [← CatCrypt.Quantum.QPredAuto.toC_hadamardZ,
      ← CatCrypt.Quantum.QPredAuto.toC_pauliXZ, ← CatCrypt.Quantum.QPredAuto.toC_pauliYZ,
      ← CatCrypt.Quantum.QPredAuto.toC_pauliZZ, ← CatCrypt.Quantum.QPredAuto.toC_phaseSZ,
      ← CatCrypt.Quantum.QPredAuto.toC_tGateZ, ← CatCrypt.Quantum.QPredAuto.toC_czZ,
      ← CatCrypt.Quantum.QPredAuto.toC_cnotZ, ← CatCrypt.Quantum.QPredAuto.toC_proj0Z,
      ← CatCrypt.Quantum.QPredAuto.toC_proj1Z, ← CatCrypt.Quantum.QPredAuto.toC_tDaggerZ,
      ← CatCrypt.Quantum.QPredAuto.toC_swapZ, CatCrypt.Quantum.QPredAuto.swapMatrix_eq_map,
      ← CatCrypt.Quantum.QPredAuto.toC_negOneZ8,
      ← CatCrypt.Quantum.QPredCheck.toC_mul, ← CatCrypt.Quantum.QPredCheck.toC_add,
      ← CatCrypt.Quantum.QPredCheck.toC_one, ← CatCrypt.Quantum.QPredCheck.toC_adjZ8,
      CatCrypt.Quantum.QPredAuto.hadamardMatrix_eq_map,
      CatCrypt.Quantum.QPredAuto.hadamardTensor_eq_map,
      CatCrypt.Quantum.QPredAuto.zSpiderMatrix_eq_map,
      CatCrypt.Quantum.ZXCalculus.ZXDiagram.xSpiderMatrix,
      CatCrypt.Quantum.ZXCalculus.ZXDiagram.denote, CatCrypt.Quantum.QCircuit.rzGate,
      CatCrypt.Quantum.QPredAuto.exp_I_pi_div_four_eq,
      CatCrypt.Quantum.QPredAuto.exp_I_pi_div_two_eq, CatCrypt.Quantum.QPredAuto.exp_I_pi_eq,
      CatCrypt.Quantum.QPredAuto.exp_I_neg_pi_div_four_eq,
      CatCrypt.Quantum.QPredAuto.exp_I_zero_eq,
      CatCrypt.Quantum.QPredAuto.exp_I_mul_nat_pi_div_four])
    all_goals z8_unfold_consts
    all_goals (try z8_reify)
    all_goals z8_eval_indices
    all_goals (try (repeat erw [CatCrypt.Quantum.QPredAuto.tensorMatrix_map_eq]))
    all_goals (try z8_reify)
    all_goals first
      | with_reducible apply CatCrypt.Quantum.QPredAuto.toC_congr
      | with_reducible apply CatCrypt.Quantum.QPredAuto.map_toComplex_congr
    all_goals z8_decide_kernel))

/-! ## Replay of gate identities -/

/-- `pauliX_mul_self` by `z8_decide`. -/
theorem pauliX_mul_self_z8 : pauliX * pauliX = 1 := by z8_decide

/-- `pauliZ_mul_pauliX` by `z8_decide`. -/
theorem pauliZ_mul_pauliX_z8 : pauliZ * pauliX = (-1 : ℂ) • (pauliX * pauliZ) := by z8_decide

/-- `phaseS_mul_pauliZ` by `z8_decide`. -/
theorem phaseS_mul_pauliZ_z8 : phaseS * pauliZ = pauliZ * phaseS := by z8_decide

/-- `pauliX_proj0_pauliX` by `z8_decide`. -/
theorem pauliX_proj0_pauliX_z8 : pauliX * proj0 * pauliX = proj1 := by z8_decide

/-- `czGate_mul_self` by `z8_decide`. -/
theorem QCircuit.czGate_mul_self_z8 : QCircuit.czGate * QCircuit.czGate = 1 := by z8_decide

/-- `tGate_sq_eq_phaseS` by `z8_decide`. -/
theorem tGate_sq_eq_phaseS_z8 : tGate * tGate = (phaseS : Matrix (Fin 2) (Fin 2) ℂ) := by
  z8_decide

/-- `hadamard_pauliX_hadamard` by `z8_decide`. -/
theorem hadamard_pauliX_hadamard_z8 :
    hadamard * pauliX * hadamard = (pauliZ : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

/-- `hadamard_pauliZ_hadamard` by `z8_decide`. -/
theorem hadamard_pauliZ_hadamard_z8 :
    hadamard * pauliZ * hadamard = (pauliX : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

/-- `hadamard_sq` by `z8_decide`. -/
theorem hadamard_sq_z8 : hadamard * hadamard = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

/-! ## Registration with `catcrypt_auto` -/

catcrypt_auto_shape "Z8 gate identity" direct priority 65 :=
  all [app Eq/3, any [all [arg Eq/3 at 0 (all [app Matrix/3, arg Matrix/3 at 2 (app Complex)]),
    mentions [Matrix.of]], mentions [CatCrypt.Quantum.Programs.Qubit.hadamard,
    CatCrypt.Quantum.Programs.Qubit.pauliX, CatCrypt.Quantum.Programs.Qubit.pauliY,
    CatCrypt.Quantum.Programs.Qubit.pauliZ, CatCrypt.Quantum.Programs.Qubit.phaseS,
    CatCrypt.Quantum.Programs.Qubit.tGate, CatCrypt.Quantum.QCircuit.czGate,
    CatCrypt.Quantum.Programs.Qubit.cnot, CatCrypt.Quantum.ControlledGates.proj0,
    CatCrypt.Quantum.ControlledGates.proj1, CatCrypt.Quantum.QCircuit.tDaggerGate,
    CatCrypt.Quantum.QCircuit.rzGate, CatCrypt.Quantum.Programs.Qubit.swap,
    CatCrypt.Quantum.TensorProduct.kronecker,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.zSpiderMatrix,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.xSpiderMatrix,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.tensorMatrix,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.swapMatrix,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.hadamardMatrix,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.hadamardTensor,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.Xm, CatCrypt.Quantum.ZXCalculus.ZXDiagram.Zm,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.XXm, CatCrypt.Quantum.ZXCalculus.ZXDiagram.ZZm,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.midSwapm,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.midSwapXXm,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.bialgebra_target,
    CatCrypt.Quantum.Synthesis.KAK.magic0, CatCrypt.Quantum.Synthesis.KAK.magic,
    CatCrypt.Quantum.Synthesis.KAKSmall.proj0, CatCrypt.Quantum.Synthesis.KAKSmall.proj1,
    CatCrypt.Quantum.Optimization.ZXBridge.czMatrix,
    CatCrypt.Quantum.Optimization.ZXBridge.cnotReversed,
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.denote]]]

catcrypt_auto_arm "Z8 gate identity" order 10 := "z8_decide"

/-- `pauliX_mul_self`; `catcrypt_auto?` selects `z8_decide`. -/
theorem pauliX_mul_self_auto : pauliX * pauliX = 1 := by z8_decide

/-- `czGate_mul_self`; `catcrypt_auto?` selects `z8_decide`. -/
theorem QCircuit.czGate_mul_self_auto : QCircuit.czGate * QCircuit.czGate = 1 := by z8_decide

/-- `hadamard_pauliX_hadamard`; `catcrypt_auto?` selects `z8_decide`. -/
theorem hadamard_pauliX_hadamard_auto :
    hadamard * pauliX * hadamard = (pauliZ : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

/-- `tGate_mul_tDaggerGate`; `catcrypt_auto?` selects `z8_decide`. -/
theorem tGate_mul_tDaggerGate_auto : tGate * tDaggerGate = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  z8_decide -- catcrypt_auto

/-- `cnot` as a controlled `X`; `catcrypt_auto?` selects `z8_decide`. -/
theorem cnot_eq_ctrl_auto :
    cnot = proj0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + proj1 ⊗ₖ pauliX := by
  z8_decide -- catcrypt_auto

/-- `zSpider_quarter_pi_eq_tGate`; `catcrypt_auto?` selects `z8_decide`. -/
theorem zSpider_quarter_pi_eq_tGate_auto :
    ZXCalculus.ZXDiagram.zSpiderMatrix 1 1 (Real.pi / 4) = tGate := by
  z8_decide -- catcrypt_auto

/-- The ZYZ decomposition `e^{iα} Rz(β) Ry(γ) Rz(δ)` (Nielsen and Chuang, Theorem 4.1) at
`α = π/4`, `β = π/2`, `γ = π/2`, `δ = π`, with `Rz(θ) = diag(e^{-iθ/2}, e^{iθ/2})`, every
matrix a literal; `catcrypt_auto?` selects `z8_decide`. -/
theorem zyz_instance_auto :
    Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) •
      (!![Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)), 0;
          0, Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))] *
        !![(↑(Real.sqrt 2) : ℂ)⁻¹, -(↑(Real.sqrt 2) : ℂ)⁻¹;
          (↑(Real.sqrt 2) : ℂ)⁻¹, (↑(Real.sqrt 2) : ℂ)⁻¹] *
        !![-Complex.I, 0; 0, Complex.I]) =
      !![-Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹, -Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹;
        (↑(Real.sqrt 2) : ℂ)⁻¹, -(↑(Real.sqrt 2) : ℂ)⁻¹] := by
  z8_decide -- catcrypt_auto

/-! ## Identities of the extended dictionary -/

section Extended

open CatCrypt.Quantum.ZXCalculus.ZXDiagram (zSpiderMatrix xSpiderMatrix hadamardMatrix
  hadamardTensor swapMatrix tensorMatrix)

/-- `tGate_mul_tDaggerGate` by `z8_decide`. -/
theorem tGate_mul_tDaggerGate_z8 : tGate * tDaggerGate = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  z8_decide

/-- `tDaggerGate_unitary` by `z8_decide`. -/
theorem tDaggerGate_unitary_z8 :
    tDaggerGate * tDaggerGateᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

/-- `proj0_mul_proj1` by `z8_decide`. -/
theorem proj0_mul_proj1_z8 : proj0 * proj1 = 0 := by z8_decide

/-- `proj0_sub_proj1` by `z8_decide`. -/
theorem proj0_sub_proj1_z8 : proj0 - proj1 = pauliZ := by z8_decide

/-- `phaseS_pauliX_mul_phaseS_pauliZ` by `z8_decide`. -/
theorem phaseS_pauliX_mul_phaseS_pauliZ_z8 :
    phaseS * pauliX * (phaseS * pauliZ) = Complex.I • (pauliX * pauliZ) := by z8_decide

/-- `tDaggerGate_eq_rzGate` by `z8_decide`. -/
theorem tDaggerGate_eq_rzGate_z8 : tDaggerGate = QCircuit.rzGate (-(Real.pi / 4)) := by
  z8_decide

/-- `pauliZ_eq_rzGate` by `z8_decide`. -/
theorem pauliZ_eq_rzGate_z8 : pauliZ = QCircuit.rzGate Real.pi := by z8_decide

/-- `cnot` as a controlled `X` by Kronecker products, by `z8_decide`. -/
theorem cnot_eq_ctrl_z8 :
    cnot = proj0 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + proj1 ⊗ₖ pauliX := by z8_decide

/-- `hadamard_cnot_hadamard` by `z8_decide`. -/
theorem hadamard_cnot_hadamard_z8 :
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hadamard) * cnot *
      ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ hadamard) = QCircuit.czGate := by z8_decide

/-- `czGate_mul_phaseS_phaseS` by `z8_decide`. -/
theorem czGate_mul_phaseS_phaseS_z8 :
    QCircuit.czGate * (phaseS ⊗ₖ phaseS) = Matrix.diagonal ![1, Complex.I, Complex.I, 1] := by
  z8_decide

/-- `swap_czGate_swap` by `z8_decide`. -/
theorem swap_czGate_swap_z8 :
    Programs.Qubit.swap * QCircuit.czGate * Programs.Qubit.swap = QCircuit.czGate := by
  z8_decide

/-- `zSpider_quarter_pi_eq_tGate` by `z8_decide`. -/
theorem zSpider_quarter_pi_eq_tGate_z8 : zSpiderMatrix 1 1 (Real.pi / 4) = tGate := by
  z8_decide

/-- `xSpider_pi_eq_pauliX` by `z8_decide`. -/
theorem xSpider_pi_eq_pauliX_z8 : xSpiderMatrix 1 1 Real.pi = pauliX := by z8_decide

/-- `zSpiderMatrix_1_2_zero` by `z8_decide`. -/
theorem zSpiderMatrix_1_2_zero_z8 : zSpiderMatrix 1 2 0 = !![1, 0; 0, 0; 0, 0; 0, 1] := by
  z8_decide

/-- `xSpiderMatrix_2_1_zero` by `z8_decide`. -/
theorem xSpiderMatrix_2_1_zero_z8 :
    xSpiderMatrix 2 1 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ • !![1, 0, 0, 1; 0, 1, 1, 0] := by z8_decide

/-- `xSpider_half_pi_eq` by `z8_decide`. -/
theorem xSpider_half_pi_eq_z8 : xSpiderMatrix 1 1 (Real.pi / 2) =
    Matrix.of ![![(1 + Complex.I) / 2, (1 - Complex.I) / 2],
      ![(1 - Complex.I) / 2, (1 + Complex.I) / 2]] := by z8_decide

/-- `swapMatrix_mul_self` by `z8_decide`. -/
theorem swapMatrix_mul_self_z8 :
    swapMatrix * swapMatrix = (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) := by z8_decide

/-- `hadamardMatrix_sq` by `z8_decide`. -/
theorem hadamardMatrix_sq_z8 :
    hadamardMatrix * hadamardMatrix = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

/-- A rational scalar multiple, by `z8_decide`. -/
theorem half_smul_pauliX_add_z8 : (1 / 2 : ℂ) • (pauliX + pauliX) = pauliX := by z8_decide

/-- `hadamardBox_denote_eq` by `z8_decide`. -/
theorem hadamardBox_denote_eq_z8 : CatCrypt.Quantum.ZXCalculus.ZXDiagram.denote
    CatCrypt.Quantum.ZXCalculus.ZXDiagram.hadamardBox =
      ((1 + Complex.I) / ↑(Real.sqrt 2)) • hadamardMatrix := by z8_decide

/-- `hadamardTensor 2` is the tensor square of `hadamardTensor 1`, by `z8_decide`. -/
theorem hadamardTensor_two_tensor_z8 :
    hadamardTensor 2 = tensorMatrix (hadamardTensor 1) (hadamardTensor 1) := by z8_decide

end Extended

end CatCrypt.Quantum.QPredAuto
