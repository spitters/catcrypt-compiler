/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPred
public import CatCrypt.Quantum.PhaseRing

/-!
# Exact positivity certificates for Hermitian matrices over exact phase rings

## Main definitions

* `Z8`: the field Q(ζ), ζ = e^{iπ/4}, as four rational coordinates over 1, ζ, ζ², ζ³ with
  ζ⁴ = -1; a commutative ring with decidable equality.
* `Z8.toComplex`: the injective ring homomorphism into ℂ.
* `Z8.conj`, `Z8.IsReal`, `Z8.signZ8`: conjugation, real elements a + b√2 and their exact sign.
* `instPhaseDataZ8`, `instPhaseRingZ8`: `Z8` is a phase ring of level 3.
* `toC`, `hermCheck`, `psdElim`, `psdCheck` over a phase ring: the complex matrix, and exact
  LDL elimination (positive pivot with a scaled Schur complement, zero pivot only on a zero row,
  negative pivot fails) preceded by a Hermitian test.

## Main results

* `Z8.toComplex_conj`, `Z8.toComplex_injective`.
* `Z8.signZ8_spec`: the exact sign agrees with the sign of the real part.
* `psdCheck_sound`: over a phase ring, `psdCheck T = true` implies that `T` is Hermitian and
  positive semidefinite over ℂ.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum

namespace QPredSat

/-- The cyclotomic field Q(ζ) with ζ = e^{iπ/4}: coordinates over the basis 1, ζ, ζ², ζ³. -/
@[ext] structure Z8 where
  /-- Coefficient of 1. -/
  c0 : ℚ
  /-- Coefficient of ζ. -/
  c1 : ℚ
  /-- Coefficient of ζ². -/
  c2 : ℚ
  /-- Coefficient of ζ³. -/
  c3 : ℚ
  deriving DecidableEq

namespace Z8

instance : Zero Z8 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Z8 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Z8 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg Z8 := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Mul Z8 :=
  ⟨fun x y => ⟨x.c0 * y.c0 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1),
    x.c0 * y.c1 + x.c1 * y.c0 - (x.c2 * y.c3 + x.c3 * y.c2),
    x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3,
    x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩⟩

@[simp] lemma c0_zero : (0 : Z8).c0 = 0 := rfl
@[simp] lemma c1_zero : (0 : Z8).c1 = 0 := rfl
@[simp] lemma c2_zero : (0 : Z8).c2 = 0 := rfl
@[simp] lemma c3_zero : (0 : Z8).c3 = 0 := rfl
@[simp] lemma c0_one : (1 : Z8).c0 = 1 := rfl
@[simp] lemma c1_one : (1 : Z8).c1 = 0 := rfl
@[simp] lemma c2_one : (1 : Z8).c2 = 0 := rfl
@[simp] lemma c3_one : (1 : Z8).c3 = 0 := rfl
@[simp] lemma c0_add (x y : Z8) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma c1_add (x y : Z8) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma c2_add (x y : Z8) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma c3_add (x y : Z8) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma c0_neg (x : Z8) : (-x).c0 = -x.c0 := rfl
@[simp] lemma c1_neg (x : Z8) : (-x).c1 = -x.c1 := rfl
@[simp] lemma c2_neg (x : Z8) : (-x).c2 = -x.c2 := rfl
@[simp] lemma c3_neg (x : Z8) : (-x).c3 = -x.c3 := rfl
@[simp] lemma c0_mul (x y : Z8) :
    (x * y).c0 = x.c0 * y.c0 - (x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) := rfl
@[simp] lemma c1_mul (x y : Z8) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 - (x.c2 * y.c3 + x.c3 * y.c2) := rfl
@[simp] lemma c2_mul (x y : Z8) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 - x.c3 * y.c3 := rfl
@[simp] lemma c3_mul (x y : Z8) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl

instance : CommRing Z8 where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

@[simp] lemma c0_sub (x y : Z8) : (x - y).c0 = x.c0 - y.c0 := by
  simp [sub_eq_add_neg, sub_eq_add_neg]
@[simp] lemma c1_sub (x y : Z8) : (x - y).c1 = x.c1 - y.c1 := by simp [sub_eq_add_neg]
@[simp] lemma c2_sub (x y : Z8) : (x - y).c2 = x.c2 - y.c2 := by simp [sub_eq_add_neg]
@[simp] lemma c3_sub (x y : Z8) : (x - y).c3 = x.c3 - y.c3 := by simp [sub_eq_add_neg]

/-- The generator ζ. -/
def zeta : Z8 := ⟨0, 1, 0, 0⟩

/-- Rational numbers embed as constants. -/
def ofRat (q : ℚ) : Z8 := ⟨q, 0, 0, 0⟩

/-- Complex conjugation: ζ ↦ ζ⁻¹ = -ζ³. -/
def conj (x : Z8) : Z8 := ⟨x.c0, -x.c3, -x.c2, -x.c1⟩

end Z8

/-- The primitive eighth root of unity e^{iπ/4} = (1 + i) / √2 in ℂ. -/
noncomputable def zetaC : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

lemma sqrt_two_mul_self : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

lemma zetaC_sq : zetaC ^ 2 = Complex.I := by
  have h := sqrt_two_mul_self
  apply Complex.ext <;> simp [zetaC, pow_two]
  nlinarith [h]

lemma zetaC_pow_four : zetaC ^ 4 = -1 := by
  have : zetaC ^ 4 = (zetaC ^ 2) ^ 2 := by ring
  rw [this, zetaC_sq]; simp

lemma zetaC_eq_exp : zetaC = Complex.exp (↑(Real.pi / 4) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  apply Complex.ext <;> simp [zetaC]

lemma star_zetaC : star zetaC = -zetaC ^ 3 := by
  have h := sqrt_two_mul_self
  apply Complex.ext <;> simp [zetaC, pow_succ] <;> nlinarith [h]

namespace Z8

/-- The embedding of Q(ζ) into ℂ, as a function. -/
noncomputable def toComplexFun (x : Z8) : ℂ :=
  (x.c0 : ℂ) + x.c1 * zetaC + x.c2 * zetaC ^ 2 + x.c3 * zetaC ^ 3

lemma toComplexFun_add (x y : Z8) :
    toComplexFun (x + y) = toComplexFun x + toComplexFun y := by
  simp only [toComplexFun, c0_add, c1_add, c2_add, c3_add, Rat.cast_add]; ring

lemma toComplexFun_mul (x y : Z8) :
    toComplexFun (x * y) = toComplexFun x * toComplexFun y := by
  have h := zetaC_pow_four
  simp only [toComplexFun, c0_mul, c1_mul, c2_mul, c3_mul, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul]
  linear_combination (-((x.c1 : ℂ) * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) +
    ((x.c2 : ℂ) * y.c3 + x.c3 * y.c2) * zetaC * (-1) + (x.c3 * y.c3) * zetaC ^ 2 * (-1)) * h

lemma toComplexFun_one : toComplexFun 1 = 1 := by simp [toComplexFun]

lemma toComplexFun_zero : toComplexFun 0 = 0 := by simp [toComplexFun]

/-- The injective ring homomorphism Q(ζ) → ℂ sending ζ to e^{iπ/4}. -/
noncomputable def toComplex : Z8 →+* ℂ where
  toFun := toComplexFun
  map_one' := toComplexFun_one
  map_mul' := toComplexFun_mul
  map_zero' := toComplexFun_zero
  map_add' := toComplexFun_add

lemma toComplex_apply (x : Z8) : toComplex x = toComplexFun x := rfl

lemma toComplex_re (x : Z8) :
    (toComplex x).re = x.c0 + (x.c1 - x.c3) * (Real.sqrt 2 / 2) := by
  have h3 : zetaC ^ 3 = Complex.I * zetaC := by rw [pow_succ, zetaC_sq]
  rw [toComplex_apply, toComplexFun, zetaC_sq, h3]
  simp [zetaC]
  ring

lemma toComplex_im (x : Z8) :
    (toComplex x).im = x.c2 + (x.c1 + x.c3) * (Real.sqrt 2 / 2) := by
  have h3 : zetaC ^ 3 = Complex.I * zetaC := by rw [pow_succ, zetaC_sq]
  rw [toComplex_apply, toComplexFun, zetaC_sq, h3]
  simp [zetaC]
  ring

lemma rat_add_mul_sqrt_two_eq_zero (u v : ℚ) (h : (u : ℝ) + v * Real.sqrt 2 = 0) :
    u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · subst hv
    simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    refine irrational_sqrt_two ⟨-u / v, ?_⟩
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
    push_cast
    field_simp
    linarith

/-- `toComplex` is injective. -/
theorem toComplex_injective : Function.Injective toComplex := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hre := toComplex_re x
  have him := toComplex_im x
  rw [hx] at hre him
  simp only [Complex.zero_re, Complex.zero_im] at hre him
  obtain ⟨h0, h13⟩ := rat_add_mul_sqrt_two_eq_zero x.c0 ((x.c1 - x.c3) / 2) (by
    push_cast; linarith)
  obtain ⟨h2, h13'⟩ := rat_add_mul_sqrt_two_eq_zero x.c2 ((x.c1 + x.c3) / 2) (by
    push_cast; linarith)
  ext <;> simp <;> linarith

/-- Equality of two elements of Q(ζ) is equality of their images in ℂ. -/
theorem toComplex_inj {x y : Z8} : toComplex x = toComplex y ↔ x = y :=
  toComplex_injective.eq_iff

/-- Conjugation of Q(ζ) is complex conjugation on the image. -/
theorem toComplex_conj (x : Z8) : toComplex (conj x) = star (toComplex x) := by
  have h := zetaC_pow_four
  simp only [toComplex_apply, toComplexFun, conj, star_add, star_mul, star_pow, star_zetaC,
    Complex.star_def, map_ratCast, Rat.cast_neg]
  linear_combination (-(x.c2 : ℂ) * zetaC ^ 2 + (x.c3 : ℂ) * zetaC * (zetaC ^ 4 - 1)) * h

@[simp] lemma conj_conj (x : Z8) : conj (conj x) = x := by ext <;> simp [conj]

lemma conj_mul (x y : Z8) : conj (x * y) = conj x * conj y := by
  apply toComplex_injective
  simp [toComplex_conj]

lemma conj_add (x y : Z8) : conj (x + y) = conj x + conj y := by
  ext <;> simp [conj] <;> ring

lemma conj_neg (x : Z8) : conj (-x) = -conj x := by ext <;> simp [conj]

lemma conj_sub (x y : Z8) : conj (x - y) = conj x - conj y := by
  simp [sub_eq_add_neg, conj_add, conj_neg]

@[simp] lemma conj_zero : conj (0 : Z8) = 0 := by ext <;> simp [conj]

/-- A real element equals its conjugate. -/
def IsReal (x : Z8) : Prop := conj x = x

instance (x : Z8) : Decidable (IsReal x) := inferInstanceAs (Decidable (conj x = x))

lemma isReal_iff (x : Z8) : IsReal x ↔ x.c2 = 0 ∧ x.c3 = -x.c1 := by
  unfold IsReal
  rw [Z8.ext_iff]
  simp only [conj]
  constructor
  · rintro ⟨-, h1, h2, -⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h3⟩; refine ⟨trivial, ?_, ?_, ?_⟩ <;> linarith

lemma toComplex_im_of_isReal {x : Z8} (hx : IsReal x) : (toComplex x).im = 0 := by
  obtain ⟨h2, h3⟩ := (isReal_iff x).1 hx
  rw [toComplex_im, h2, h3]; push_cast; ring

lemma toComplex_re_of_isReal {x : Z8} (hx : IsReal x) :
    (toComplex x).re = x.c0 + x.c1 * Real.sqrt 2 := by
  obtain ⟨-, h3⟩ := (isReal_iff x).1 hx
  rw [toComplex_re, h3]; push_cast; ring

/-- Sign of the real number a + b√2, by comparing squares. -/
def signAB (a b : ℚ) : SignType :=
  if 0 ≤ a ∧ 0 ≤ b then (if a = 0 ∧ b = 0 then 0 else 1)
  else if a ≤ 0 ∧ b ≤ 0 then -1
  else if 0 < a then SignType.sign (a * a - 2 * (b * b))
  else SignType.sign (2 * (b * b) - a * a)

/-- Exact sign of a real element a + b√2 of Q(ζ). -/
def signZ8 (x : Z8) : SignType := signAB x.c0 x.c1

lemma sign_ratCast (q : ℚ) : SignType.sign (q : ℝ) = SignType.sign q := by
  rcases lt_trichotomy q 0 with h | h | h
  · rw [sign_neg h, sign_neg (by exact_mod_cast h)]
  · subst h; simp
  · rw [sign_pos h, sign_pos (by exact_mod_cast h)]

lemma signAB_spec (a b : ℚ) :
    signAB a b = SignType.sign ((a : ℝ) + b * Real.sqrt 2) := by
  have h2 := sqrt_two_mul_self
  have hs : 0 < Real.sqrt 2 := by positivity
  unfold signAB
  split_ifs with h1 h2' h3 h4
  · obtain ⟨rfl, rfl⟩ := h2'; simp
  · have ha : (0 : ℝ) ≤ a := by exact_mod_cast h1.1
    have hb : (0 : ℝ) ≤ b := by exact_mod_cast h1.2
    have hpos : 0 < (a : ℝ) + b * Real.sqrt 2 := by
      by_cases ha0 : a = 0
      · have hb0 : (0 : ℝ) < b := by
          exact_mod_cast lt_of_le_of_ne h1.2 (fun h => h2' ⟨ha0, h.symm⟩)
        rw [ha0]; simp only [Rat.cast_zero, zero_add]; positivity
      · have : (0 : ℝ) < a := by exact_mod_cast lt_of_le_of_ne h1.1 (Ne.symm ha0)
        nlinarith [mul_nonneg hb hs.le]
    exact (sign_pos hpos).symm
  · have ha : (a : ℝ) ≤ 0 := by exact_mod_cast h3.1
    have hb : (b : ℝ) ≤ 0 := by exact_mod_cast h3.2
    have hneg : (a : ℝ) + b * Real.sqrt 2 < 0 := by
      by_cases ha0 : a = 0
      · have hb0 : (b : ℝ) < 0 := by
          have : b < 0 := lt_of_le_of_ne h3.2 (fun h => h1 ⟨ha0 ▸ le_refl _, h ▸ le_refl _⟩)
          exact_mod_cast this
        rw [ha0]; simp only [Rat.cast_zero, zero_add]; nlinarith
      · have : (a : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne h3.1 ha0
        nlinarith [mul_nonneg (neg_nonneg.2 hb) hs.le]
    exact (sign_neg hneg).symm
  · have ha : (0 : ℝ) < a := by exact_mod_cast h4
    have hb : (b : ℝ) < 0 := by
      have : b < 0 := by
        by_contra hb'
        exact h1 ⟨h4.le, not_lt.1 hb'⟩
      exact_mod_cast this
    have key : (((a * a - 2 * (b * b) : ℚ)) : ℝ) =
        ((a : ℝ) + b * Real.sqrt 2) * ((a : ℝ) - b * Real.sqrt 2) := by
      push_cast; linear_combination (b : ℝ) ^ 2 * h2
    have hp : 0 < (a : ℝ) - b * Real.sqrt 2 := by
      nlinarith [mul_pos_of_neg_of_neg hb (neg_neg_of_pos hs)]
    rw [← sign_ratCast, key, sign_mul, sign_pos hp, mul_one]
  · have hbq : 0 < b := by
      by_contra hb'
      exact h3 ⟨not_lt.1 h4, not_lt.1 hb'⟩
    have haq : a < 0 := by
      by_contra ha'
      exact h1 ⟨not_lt.1 ha', hbq.le⟩
    have ha : (a : ℝ) < 0 := by exact_mod_cast haq
    have hb : (0 : ℝ) < b := by exact_mod_cast hbq
    have key : (((2 * (b * b) - a * a : ℚ)) : ℝ) =
        ((a : ℝ) + b * Real.sqrt 2) * (b * Real.sqrt 2 - a) := by
      push_cast; linear_combination (-(b : ℝ) ^ 2) * h2
    have hp : 0 < (b : ℝ) * Real.sqrt 2 - a := by nlinarith [mul_pos hb hs]
    rw [← sign_ratCast, key, sign_mul, sign_pos hp, mul_one]


/-- The exact sign of a real element agrees with the sign of the real part of its image. -/
theorem signZ8_spec {x : Z8} (hx : IsReal x) :
    signZ8 x = SignType.sign (toComplex x).re := by
  rw [toComplex_re_of_isReal hx]
  exact signAB_spec x.c0 x.c1

end Z8

end QPredSat

/-! ## `Z8` as the base phase ring -/

section PhaseRingZ8

open QPredSat

/-- The root `zetaC = exp(iπ/4)` of `Z8` is `rootC 3`. -/
theorem zetaC_eq_rootC : zetaC = rootC 3 := by
  rw [zetaC_eq_exp, rootC]
  congr 1
  push_cast
  ring

/-- `Z8.ofRat q` maps to the rational `q`. -/
theorem toComplex_ofRat_Z8 (q : ℚ) : Z8.toComplex (Z8.ofRat q) = (q : ℂ) := by
  simp [Z8.toComplex_apply, Z8.toComplexFun, Z8.ofRat]

/-- The computable phase data of `Z8`: level 3, root `ζ₈`. -/
instance instPhaseDataZ8 : PhaseData Z8 where
  __ := (inferInstance : CommRing Z8)
  lvl := 3
  zeta := Z8.zeta
  conj := Z8.conj
  sign := Z8.signZ8
  ofRat := Z8.ofRat

/-- `Z8` is a phase ring of level 3. -/
noncomputable instance instPhaseRingZ8 : PhaseRing Z8 where
  __ := instPhaseDataZ8
  three_le := le_rfl
  toComplex := Z8.toComplex
  toComplex_zeta := by
    change Z8.toComplex Z8.zeta = rootC 3
    rw [← zetaC_eq_rootC]
    simp [Z8.toComplex_apply, Z8.toComplexFun, Z8.zeta]
  toComplex_ofRat := toComplex_ofRat_Z8
  toComplex_injective := Z8.toComplex_injective
  toComplex_conj := Z8.toComplex_conj
  sign_spec := fun _ hx => Z8.signZ8_spec hx

/-- Unfolding lemma of the instance `instPhaseRingZ8` (by `rfl`): its embedding is
`Z8.toComplex`. -/
@[simp] theorem toComplex_Z8 : (PhaseRing.toComplex : Z8 →+* ℂ) = Z8.toComplex := rfl

/-- Unfolding lemma of the instance `instPhaseDataZ8` (by `rfl`): its sign is
`Z8.signZ8`. -/
@[simp] theorem sign_Z8 (x : Z8) : PhaseData.sign x = Z8.signZ8 x := rfl

/-- Unfolding lemma of the instance `instPhaseDataZ8` (by `rfl`): its conjugation is
`Z8.conj`. -/
@[simp] theorem conj_Z8 (x : Z8) : PhaseData.conj x = Z8.conj x := rfl

end PhaseRingZ8

namespace QPredSat

open scoped ComplexOrder

/-- Schur step: a Hermitian matrix with positive real pivot is positive semidefinite when the
pivot-scaled Schur complement is. -/
lemma posSemidef_of_schur {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hH : M.IsHermitian)
    (p : ℝ) (hp : 0 < p) (h00 : M 0 0 = p)
    (hS : (Matrix.of fun i j : Fin k =>
      M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).PosSemidef) :
    M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hS ⊢
  refine ⟨hH, fun x => ?_⟩
  set y : Fin k → ℂ := fun i => x i.succ with hy
  set u : ℂ := ∑ j, M 0 j.succ * y j with hu
  set E : ℂ := ∑ i, ∑ j, star (y i) * M i.succ j.succ * y j with hE
  have hA : ∑ i, star (y i) * M i.succ 0 = star u := by
    rw [hu, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul', hH.apply, mul_comm]
  have hQ : star x ⬝ᵥ M.mulVec x =
      star (x 0) * M 0 0 * x 0 + star (x 0) * u + star u * x 0 + E := by
    have e2 : ∑ i, star (y i) * (M i.succ 0 * x 0 + ∑ j, M i.succ j.succ * y j) =
        star u * x 0 + E := by
      rw [← hA, Finset.sum_mul, hE, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_add, Finset.mul_sum, mul_assoc]
      simp only [mul_assoc]
    have e1 : star x ⬝ᵥ M.mulVec x = star (x 0) * (M 0 0 * x 0 + ∑ j, M 0 j.succ * y j) +
        ∑ i, star (y i) * (M i.succ 0 * x 0 + ∑ j, M i.succ j.succ * y j) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, hy]
    rw [e1, e2]; ring
  have hSf : star y ⬝ᵥ (Matrix.of fun i j : Fin k =>
      M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).mulVec y = M 0 0 * E - star u * u := by
    rw [← hA, hu, Finset.sum_mul_sum, hE, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply]
    ring
  have key : (p : ℂ) * (star x ⬝ᵥ M.mulVec x) = star ((p : ℂ) * x 0 + u) * ((p : ℂ) * x 0 + u) +
      star y ⬝ᵥ (Matrix.of fun i j : Fin k =>
        M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ).mulVec y := by
    rw [hQ, hSf, h00]; simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hnn : 0 ≤ (p : ℂ) * (star x ⬝ᵥ M.mulVec x) := by
    rw [key]; exact add_nonneg (star_mul_self_nonneg _) (hS.2 y)
  have hinv : (0 : ℂ) ≤ (p : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.2 (inv_nonneg.2 hp.le)
  have := mul_nonneg hinv hnn
  rwa [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hp.ne'), one_mul] at this

/-- Zero-pivot step: a Hermitian matrix with zero first row is positive semidefinite when the
trailing block is. -/
lemma posSemidef_of_zero_row {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (hH : M.IsHermitian) (h00 : M 0 0 = 0) (hrow : ∀ j : Fin k, M 0 j.succ = 0)
    (hD : (M.submatrix Fin.succ Fin.succ).PosSemidef) : M.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hD ⊢
  refine ⟨hH, fun x => ?_⟩
  have hcol : ∀ i : Fin k, M i.succ 0 = 0 := fun i => by
    rw [← hH.apply, hrow, star_zero]
  have := hD.2 (fun i => x i.succ)
  simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, h00, hrow, hcol] using this

section Generic

open PhaseData PhaseRing

/-- The complex matrix of a matrix over a phase ring. -/
noncomputable def toC {F : Type} [PhaseRing F] {k : ℕ} (T : Fin k → Fin k → F) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => PhaseRing.toComplex (F := F) (T i j)

/-- Exact Hermitian test: each entry is the conjugate of the transposed entry. -/
def hermCheck {F : Type} [PhaseData F] [DecidableEq F] {k : ℕ} (T : Fin k → Fin k → F) :
    Bool :=
  decide (∀ i j, T i j = conj (T j i))

/-- Exact LDL elimination for a matrix already known to be Hermitian. A positive pivot `p`
passes to the pivot-scaled Schur complement `p • D - c bᴴ`; a zero pivot is allowed only when
its row is zero and passes to the trailing block; a negative pivot fails. -/
def psdElim {F : Type} [PhaseData F] [DecidableEq F] : (k : ℕ) → (Fin k → Fin k → F) → Bool
  | 0, _ => true
  | k + 1, T =>
    match sign (T 0 0) with
    | .pos => psdElim k fun i j => T 0 0 * T i.succ j.succ - T i.succ 0 * T 0 j.succ
    | .zero => decide (∀ j : Fin k, T 0 j.succ = 0) && psdElim k fun i j => T i.succ j.succ
    | .neg => false

/-- The positivity check: Hermitian test followed by exact LDL elimination. -/
def psdCheck {F : Type} [PhaseData F] [DecidableEq F] (k : ℕ) (T : Fin k → Fin k → F) :
    Bool :=
  hermCheck T && psdElim k T

variable {F : Type} [PhaseRing F]

/-- An element fixed by conjugation has a real image. -/
lemma toComplex_im_of_conj_eq {x : F} (hx : conj x = x) : (toComplex (F := F) x).im = 0 := by
  have h := toComplex_conj (F := F) x
  rw [hx, Complex.star_def] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- A passing Hermitian test gives a Hermitian complex matrix. -/
lemma toC_isHermitian_of_hermCheck [DecidableEq F] {k : ℕ} {T : Fin k → Fin k → F}
    (h : hermCheck T = true) :
    (toC T).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  have hh := of_decide_eq_true h i j
  simp only [toC, Matrix.of_apply, ← toComplex_conj]
  exact congrArg _ hh.symm

/-- Soundness of the elimination on Hermitian input. -/
theorem psdElim_sound [DecidableEq F] : ∀ (k : ℕ) (T : Fin k → Fin k → F),
    (toC T).IsHermitian → psdElim k T = true → (toC T).PosSemidef
  | 0, T, hH, _ => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨hH, fun x => by simp⟩
  | k + 1, T, hH, hE => by
    have hst : ∀ a b, star (toComplex (F := F) (T a b)) = toComplex (F := F) (T b a) :=
      fun a b => by simpa [toC] using hH.apply b a
    have hreal : conj (T 0 0) = T 0 0 := by
      apply toComplex_injective (F := F)
      rw [toComplex_conj]; exact hst 0 0
    have hre := sign_spec (T 0 0) hreal
    have him := toComplex_im_of_conj_eq hreal
    unfold psdElim at hE
    split at hE
    · rename_i hs
      have hp : 0 < (toComplex (F := F) (T 0 0)).re := by
        rw [hs] at hre; exact sign_eq_one_iff.1 hre.symm
      have hM00 : toC T 0 0 = ((toComplex (F := F) (T 0 0)).re : ℂ) :=
        Complex.ext (by simp [toC]) (by simp [toC, him])
      have hHS : (toC fun i j : Fin k => T 0 0 * T i.succ j.succ -
          T i.succ 0 * T 0 j.succ).IsHermitian := by
        refine Matrix.IsHermitian.ext fun i j => ?_
        simp only [toC, Matrix.of_apply, map_sub, map_mul, star_sub, star_mul', hst]
        ring
      have hIH := psdElim_sound k _ hHS hE
      refine posSemidef_of_schur (toC T) hH _ hp hM00 ?_
      convert hIH using 1
      ext i j
      simp [toC]
    · rename_i hs
      have hre0 : (toComplex (F := F) (T 0 0)).re = 0 := by
        rw [hs] at hre; exact sign_eq_zero_iff.1 hre.symm
      have hM00 : toC T 0 0 = 0 :=
        Complex.ext (by simpa [toC] using hre0) (by simp [toC, him])
      rw [Bool.and_eq_true, decide_eq_true_eq] at hE
      have hrow : ∀ j : Fin k, toC T 0 j.succ = 0 := fun j => by
        simp [toC, hE.1 j]
      have hHD : (toC fun i j : Fin k => T i.succ j.succ).IsHermitian :=
        hH.submatrix Fin.succ
      have hIH := psdElim_sound k _ hHD hE.2
      exact posSemidef_of_zero_row (toC T) hH hM00 hrow hIH
    · exact absurd hE (by simp)

/-- A passing check certifies a Hermitian positive semidefinite complex matrix. -/
theorem psdCheck_sound [DecidableEq F] (k : ℕ) (T : Fin k → Fin k → F) (h : psdCheck k T = true) :
    (toC T).IsHermitian ∧ (toC T).PosSemidef := by
  rw [psdCheck, Bool.and_eq_true] at h
  have hH := toC_isHermitian_of_hermCheck h.1
  exact ⟨hH, psdElim_sound k T hH h.2⟩

end Generic

/-- The Bell-state projector |Φ⁺⟩⟨Φ⁺| on two qubits, entries in {0, 1/2}. -/
def bellProj : Fin 4 → Fin 4 → Z8 := fun i j =>
  if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then Z8.ofRat (1 / 2) else 0

/-- The rank-one matrix v vᴴ for v = (1, ζ, ζ²), with entries in Z[ζ]. -/
def rankOne : Fin 3 → Fin 3 → Z8 := fun i j =>
  ![(1 : Z8), Z8.zeta, Z8.zeta ^ 2] i * Z8.conj (![(1 : Z8), Z8.zeta, Z8.zeta ^ 2] j)

/-- A Hermitian matrix with a negative Schur complement. -/
def notPsd : Fin 2 → Fin 2 → Z8 := fun i j => if i = j then 1 else Z8.ofRat 2

theorem bellProj_check : psdCheck 4 bellProj = true := by decide +kernel

theorem rankOne_check : psdCheck 3 rankOne = true := by decide +kernel

theorem notPsd_check : psdCheck 2 notPsd = false := by decide +kernel

/-- The Bell-state projector is positive semidefinite. -/
theorem bellProj_posSemidef :
    (Matrix.of fun i j => Z8.toComplex (bellProj i j)).PosSemidef :=
  (psdCheck_sound 4 bellProj bellProj_check).2

/-- A singular positive semidefinite 3 × 3 matrix over Z[ζ]. -/
theorem rankOne_posSemidef :
    (Matrix.of fun i j => Z8.toComplex (rankOne i j)).PosSemidef :=
  (psdCheck_sound 3 rankOne rankOne_check).2

end QPredSat

end CatCrypt.Quantum
