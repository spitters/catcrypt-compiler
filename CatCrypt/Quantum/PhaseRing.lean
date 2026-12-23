/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Exact phase rings and their tower of quadratic extensions

An exact phase ring is a computable commutative ring with a distinguished element `zeta` and an
injective ring homomorphism into ℂ sending `zeta` to `exp(2πi/2^lvl)`, together with a
conjugation and an exact sign on real elements. The exact checkers of quantum predicates are
stated over such a ring.

## Main definitions

* `rootC l`: the primitive `2^l`-th root of unity `exp(2πi/2^l)` in ℂ.
* `PhaseData`: the computable part (ring, level, root, conjugation, sign, rational constants).
* `PhaseRing`: `PhaseData` with the embedding into ℂ and its laws.
* `PhaseSpan`: the image of the embedding is the field `ℚ(exp(2πi/2^lvl))`.
* `QExt R d`: the quadratic extension `R[ω]/(ω² = d)`, a commutative ring, with
  `QExt.lift` extending a ring homomorphism into ℂ.
* `QExt.instPhaseData`, `QExt.instPhaseRing`, `QExt.instPhaseSpan`: `F[ω]/(ω² = zeta)` is a phase
  ring of the next level.

## Main results

* `rootC_succ_sq`: `rootC (l + 1) ^ 2 = rootC l`.
* `finrank_adjoin_rootC`: `ℚ(rootC l)` has degree `2^(l-1)` over ℚ.
* `QExt.toComplexE_injective`, `QExt.toComplexE_conjE`, `QExt.signE_spec`: the laws of the step.
-/

@[expose] public section

set_option autoImplicit false

open IntermediateField

namespace CatCrypt.Quantum

/-! ## The roots of unity of order a power of two -/

/-- The primitive `2^l`-th root of unity `exp(2πi/2^l)`. -/
noncomputable def rootC (l : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 ^ l : ℕ) : ℂ))

/-- `rootC l` is a primitive `2^l`-th root of unity. -/
theorem rootC_prim (l : ℕ) : IsPrimitiveRoot (rootC l) (2 ^ l) :=
  Complex.isPrimitiveRoot_exp (2 ^ l) (by positivity)

/-- The square of `rootC (l + 1)` is `rootC l`. -/
theorem rootC_succ_sq (l : ℕ) : rootC (l + 1) ^ 2 = rootC l := by
  rw [rootC, rootC, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  rw [pow_succ]
  field_simp

/-- `rootC l` lies on the unit circle. -/
theorem rootC_mul_star (l : ℕ) : rootC l * star (rootC l) = 1 := by
  have h := (rootC_prim l).norm'_eq_one (by positivity)
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  simp

/-- The real part of `rootC l` is positive for `3 ≤ l`. -/
theorem rootC_re_pos (l : ℕ) (hl : 3 ≤ l) : 0 < (rootC l).re := by
  have e : rootC l = Complex.exp (((2 * Real.pi / 2 ^ l : ℝ) : ℂ) * Complex.I) := by
    rw [rootC]; congr 1; push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re]
  have h8 : (8 : ℝ) ≤ 2 ^ l := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
  have hp : 0 < 2 * Real.pi / 2 ^ l := by positivity
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

/-- `rootC l` is integral over ℚ. -/
theorem rootC_isIntegral (l : ℕ) : IsIntegral ℚ (rootC l) :=
  ((rootC_prim l).isIntegral (by positivity)).tower_top

/-- The field `ℚ(rootC l)` has degree `2^(l-1)` over ℚ. -/
theorem finrank_adjoin_rootC (l : ℕ) (hl : 1 ≤ l) :
    Module.finrank ℚ ℚ⟮rootC l⟯ = 2 ^ (l - 1) := by
  rw [IntermediateField.adjoin.finrank (rootC_isIntegral l),
    ← Polynomial.cyclotomic_eq_minpoly_rat (rootC_prim l) (by positivity),
    Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_two (by omega)]
  simp

/-- `ℚ(rootC l)` is contained in `ℚ(rootC (l + 1))`. -/
theorem adjoin_rootC_le_succ (l : ℕ) : ℚ⟮rootC l⟯ ≤ ℚ⟮rootC (l + 1)⟯ := by
  rw [IntermediateField.adjoin_simple_le_iff]
  have h := pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (rootC (l + 1))) 2
  rwa [rootC_succ_sq] at h

/-- `rootC (l + 1)` does not lie in `ℚ(rootC l)` for `1 ≤ l`. -/
theorem rootC_succ_not_mem (l : ℕ) (hl : 1 ≤ l) : rootC (l + 1) ∉ ℚ⟮rootC l⟯ := by
  intro hmem
  have heq : ℚ⟮rootC (l + 1)⟯ = ℚ⟮rootC l⟯ :=
    le_antisymm (IntermediateField.adjoin_simple_le_iff.2 hmem) (adjoin_rootC_le_succ l)
  have h := congrArg (fun K : IntermediateField ℚ ℂ => Module.finrank ℚ K) heq
  simp only [finrank_adjoin_rootC (l + 1) (by omega), finrank_adjoin_rootC l hl] at h
  have e : l + 1 - 1 = l - 1 + 1 := by omega
  rw [e, pow_succ] at h
  have : 0 < 2 ^ (l - 1) := by positivity
  omega

/-! ## The classes -/

/-- The computable part of an exact phase ring: the ring, the level `lvl` (the root `zeta` has
order `2^lvl`), conjugation, the exact sign of real elements and the rational constants. -/
class PhaseData (F : Type) extends CommRing F where
  /-- The level: `zeta` is a primitive `2^lvl`-th root of unity. -/
  lvl : ℕ
  /-- The distinguished root of unity. -/
  zeta : F
  /-- Conjugation. -/
  conj : F → F
  /-- The exact sign of a real element. -/
  sign : F → SignType
  /-- The embedding of the rationals. -/
  ofRat : ℚ → F

/-- An exact phase ring: `PhaseData` with an injective ring homomorphism into ℂ that sends
`zeta` to `rootC lvl`, intertwines conjugation and complex conjugation, and under which
`sign` is the sign of the real part on elements fixed by conjugation. -/
class PhaseRing (F : Type) extends PhaseData F where
  /-- The level is at least three, so that the eighth roots of unity are present. -/
  three_le : 3 ≤ lvl
  /-- The embedding into ℂ. -/
  toComplex : F →+* ℂ
  /-- `zeta` maps to `exp(2πi/2^lvl)`. -/
  toComplex_zeta : toComplex zeta = rootC lvl
  /-- `ofRat` maps to the rational. -/
  toComplex_ofRat : ∀ q : ℚ, toComplex (ofRat q) = (q : ℂ)
  /-- The embedding is injective. -/
  toComplex_injective : Function.Injective toComplex
  /-- Conjugation is complex conjugation on the image. -/
  toComplex_conj : ∀ x, toComplex (conj x) = star (toComplex x)
  /-- The sign of a real element is the sign of its real part. -/
  sign_spec : ∀ x, conj x = x → sign x = SignType.sign (toComplex x).re

/-- The image of the embedding of a phase ring is the cyclotomic field `ℚ(rootC lvl)`. -/
class PhaseSpan (F : Type) [PhaseRing F] : Prop where
  /-- The image of `toComplex` is `ℚ(rootC lvl)`. -/
  toComplex_range : ∀ z : ℂ,
    z ∈ ℚ⟮rootC (PhaseData.lvl F)⟯ ↔ ∃ x : F, PhaseRing.toComplex (F := F) x = z

namespace PhaseRing

open PhaseData

variable {F : Type} [PhaseRing F]

/-- An element whose image is real is fixed by conjugation. -/
theorem conj_eq_self_of_toComplex_eq (y : F) (r : ℝ) (h : toComplex (F := F) y = (r : ℂ)) :
    conj y = y :=
  toComplex_injective (by rw [toComplex_conj, h, Complex.star_def, Complex.conj_ofReal])

/-- The sign of an element whose image is the real `r` is the sign of `r`. -/
theorem sign_eq_of_toComplex_eq (y : F) (r : ℝ) (h : toComplex (F := F) y = (r : ℂ)) :
    sign y = SignType.sign r := by
  rw [sign_spec y (conj_eq_self_of_toComplex_eq y r h), h, Complex.ofReal_re]

/-- Every element of `ℚ(rootC lvl)` is in the image of the embedding. -/
theorem exists_toComplex_eq_of_mem (z : ℂ) (hz : z ∈ ℚ⟮rootC (lvl F)⟯) :
    ∃ x : F, toComplex (F := F) x = z := by
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (rootC_isIntegral _).isAlgebraic] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rw [Set.mem_singleton_iff.1 hz]
    exact ⟨zeta, toComplex_zeta⟩
  | algebraMap q => exact ⟨ofRat q, by rw [toComplex_ofRat, eq_ratCast]⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩
  | mul z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ * x₂, map_mul _ _ _⟩

end PhaseRing

/-- A phase ring whose image lies in `ℚ(rootC lvl)` satisfies `PhaseSpan`. -/
theorem PhaseSpan.of_mem {F : Type} [PhaseRing F]
    (h : ∀ x : F, PhaseRing.toComplex (F := F) x ∈ ℚ⟮rootC (PhaseData.lvl F)⟯) : PhaseSpan F where
  toComplex_range z := ⟨PhaseRing.exists_toComplex_eq_of_mem z, fun ⟨x, hx⟩ => hx ▸ h x⟩

/-! ## The quadratic extension -/

/-- The quadratic extension `R[ω]/(ω² = d)`: the element `re + im·ω`. -/
@[ext] structure QExt (R : Type) [CommRing R] (d : R) where
  /-- The coefficient of 1. -/
  re : R
  /-- The coefficient of ω. -/
  im : R
  deriving DecidableEq

namespace QExt

variable {R : Type} [CommRing R] {d : R}

instance : Zero (QExt R d) := ⟨⟨0, 0⟩⟩
instance : One (QExt R d) := ⟨⟨1, 0⟩⟩
instance : Add (QExt R d) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (QExt R d) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul (QExt R d) :=
  ⟨fun x y => ⟨x.re * y.re + d * (x.im * y.im), x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma re_zero : (0 : QExt R d).re = 0 := rfl
@[simp] lemma im_zero : (0 : QExt R d).im = 0 := rfl
@[simp] lemma re_one : (1 : QExt R d).re = 1 := rfl
@[simp] lemma im_one : (1 : QExt R d).im = 0 := rfl
@[simp] lemma re_add (x y : QExt R d) : (x + y).re = x.re + y.re := rfl
@[simp] lemma im_add (x y : QExt R d) : (x + y).im = x.im + y.im := rfl
@[simp] lemma re_neg (x : QExt R d) : (-x).re = -x.re := rfl
@[simp] lemma im_neg (x : QExt R d) : (-x).im = -x.im := rfl
@[simp] lemma re_mul (x y : QExt R d) : (x * y).re = x.re * y.re + d * (x.im * y.im) := rfl
@[simp] lemma im_mul (x y : QExt R d) : (x * y).im = x.re * y.im + x.im * y.re := rfl

/-- `QExt R d` is a commutative ring. -/
instance instCommRing : CommRing (QExt R d) where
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

/-- The adjoined square root ω of `d`. -/
def omega : QExt R d := ⟨0, 1⟩

/-- The base ring embedded as constants. -/
def ofBase (a : R) : QExt R d := ⟨a, 0⟩

/-- The ring homomorphism into ℂ extending `f` by `ω ↦ w`, for `w² = f d`. -/
noncomputable def lift (f : R →+* ℂ) (w : ℂ) (hw : w ^ 2 = f d) : QExt R d →+* ℂ where
  toFun x := f x.re + f x.im * w
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp only [re_add, im_add, map_add]; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, map_add, map_mul]
    linear_combination (f x.im * f y.im) * hw.symm

/-- Unfolding lemma for `lift`. -/
@[simp] lemma lift_apply (f : R →+* ℂ) (w : ℂ) (hw : w ^ 2 = f d) (x : QExt R d) :
    lift f w hw x = f x.re + f x.im * w := rfl

/-! ## The step of the tower -/

section Data

variable {F : Type} [PhaseData F]

open PhaseData

/-- Conjugation on `F[ω]`: `ω ↦ ω⁻¹ = conj zeta · ω`. -/
def conjE (x : QExt F (zeta : F)) : QExt F (zeta : F) := ⟨conj x.re, conj x.im * conj zeta⟩

/-- The sign of a real element `a + s`, `s = bω`. The sign of `s` is that of
`s·(ω + ω⁻¹) = b(1 + zeta)`; for opposite signs the sign of `a + s` is
`sign a · sign (a² - s²)`, with `s² = zeta·b²`. -/
def signE (x : QExt F (zeta : F)) : SignType :=
  let sa := sign x.re
  let ss := sign (x.im * (1 + zeta))
  if ss = 0 then sa else if sa = 0 then ss else if sa = ss then sa
  else sa * sign (x.re * x.re - zeta * (x.im * x.im))

/-- The computable data of the step: level `lvl + 1`, root ω. -/
instance instPhaseData : PhaseData (QExt F (zeta : F)) where
  __ := instCommRing
  lvl := lvl F + 1
  zeta := omega
  conj := conjE
  sign := signE
  ofRat q := ofBase (ofRat q)

end Data

section Laws

variable {F : Type} [PhaseRing F]

open PhaseData PhaseRing

/-- The embedding of `F[ω]` into ℂ: `ω ↦ rootC (lvl + 1)`. -/
noncomputable def toComplexE : QExt F (zeta : F) →+* ℂ :=
  lift toComplex (rootC (lvl F + 1)) (by rw [rootC_succ_sq, toComplex_zeta])

/-- Unfolding lemma for `toComplexE`. -/
lemma toComplexE_apply (x : QExt F (zeta : F)) :
    toComplexE x = toComplex (F := F) x.re + toComplex (F := F) x.im * rootC (lvl F + 1) := rfl

/-- A sign identity on the reals: the case analysis of `signE`. -/
theorem sign_add_cases (α σ : ℝ) :
    (if SignType.sign σ = 0 then SignType.sign α else if SignType.sign α = 0 then SignType.sign σ
      else if SignType.sign α = SignType.sign σ then SignType.sign α
      else SignType.sign α * SignType.sign (α * α - σ * σ)) = SignType.sign (α + σ) := by
  have e : α * α - σ * σ = (α + σ) * (α - σ) := by ring
  rw [e, sign_mul]
  rcases lt_trichotomy α 0 with ha | ha | ha <;> rcases lt_trichotomy σ 0 with hs | hs | hs
  · simp [sign_neg ha, sign_neg hs, sign_neg (by linarith : α + σ < 0)]
  · simp [sign_neg ha, hs]
  · simp [sign_neg ha, sign_pos hs, sign_neg (by linarith : α - σ < 0)]
  · simp [ha, sign_neg hs]
  · simp [ha, hs]
  · simp [ha, sign_pos hs]
  · simp [sign_pos ha, sign_neg hs, sign_pos (by linarith : 0 < α - σ)]
  · simp [sign_pos ha, hs]
  · simp [sign_pos ha, sign_pos hs, sign_pos (by linarith : 0 < α + σ)]

/-- The step embedding is injective. -/
theorem toComplexE_injective [PhaseSpan F] : Function.Injective (toComplexE (F := F)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [toComplexE_apply] at hx
  by_cases hb : toComplex (F := F) x.im = 0
  · have hb' : x.im = 0 := toComplex_injective (by rw [hb, map_zero])
    have ha : toComplex (F := F) x.re = 0 := by rw [hb, zero_mul, add_zero] at hx; exact hx
    have ha' : x.re = 0 := toComplex_injective (by rw [ha, map_zero])
    ext
    · exact ha'
    · exact hb'
  · exfalso
    have hw : rootC (lvl F + 1) = -toComplex (F := F) x.re / toComplex (F := F) x.im := by
      field_simp
      linear_combination hx
    apply rootC_succ_not_mem (lvl F) (by have := three_le (F := F); omega)
    rw [hw]
    exact div_mem (neg_mem (((PhaseSpan.toComplex_range _).2 ⟨_, rfl⟩)))
      ((PhaseSpan.toComplex_range _).2 ⟨_, rfl⟩)

/-- Conjugation of `F[ω]` is complex conjugation on the image. -/
theorem toComplexE_conjE (x : QExt F (zeta : F)) :
    toComplexE (conjE x) = star (toComplexE x) := by
  have h := rootC_mul_star (lvl F + 1)
  simp only [toComplexE_apply, conjE, map_mul, toComplex_conj, toComplex_zeta, star_add,
    star_mul']
  rw [← rootC_succ_sq (lvl F), star_pow]
  linear_combination (star (toComplex (F := F) x.im) * star (rootC (lvl F + 1))) * h

/-- The sign recursion `signE` computes the sign of the real part on real elements. -/
theorem signE_spec (x : QExt F (zeta : F)) (hx : conjE x = x) :
    signE x = SignType.sign (toComplexE x).re := by
  have hre : conj x.re = x.re := congrArg QExt.re hx
  have him : conj x.im * conj zeta = x.im := congrArg QExt.im hx
  have hl : 3 ≤ lvl F := three_le (F := F)
  set A := toComplex (F := F) x.re with hA
  set B := toComplex (F := F) x.im with hB
  set w := rootC (lvl F + 1) with hw
  have hn : w * star w = 1 := rootC_mul_star _
  have hzeta : toComplex (F := F) zeta = w ^ 2 := by rw [toComplex_zeta, hw, rootC_succ_sq]
  have hAs : star A = A := by rw [hA, ← toComplex_conj, hre]
  have hBs : star B * star w ^ 2 = B := by
    rw [hB, ← toComplex_conj, ← star_pow, ← hzeta, ← toComplex_conj, ← map_mul, him]
  have hss : star (B * w) = B * w := by
    rw [star_mul']
    linear_combination (-(star B * star w)) * hn + w * hBs
  have hA' : A = (A.re : ℂ) := by
    rw [Complex.star_def] at hAs
    exact (Complex.conj_eq_iff_re.1 hAs).symm
  have hs' : B * w = ((B * w).re : ℂ) := by
    rw [Complex.star_def] at hss
    exact (Complex.conj_eq_iff_re.1 hss).symm
  set α := A.re with hα
  set σ := (B * w).re with hσ
  have hwr : w + star w = ((2 * w.re : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.add_conj]
  have hwpos : (0 : ℝ) < 2 * w.re := by
    have := rootC_re_pos (lvl F + 1) (by omega)
    linarith
  have h1 : sign x.re = SignType.sign α := sign_eq_of_toComplex_eq x.re α hA'
  have h2 : sign (x.im * (1 + zeta)) = SignType.sign σ := by
    have e : toComplex (F := F) (x.im * (1 + zeta)) = ((σ * (2 * w.re) : ℝ) : ℂ) := by
      have e0 : toComplex (F := F) (x.im * (1 + zeta)) = B * w * (w + star w) := by
        rw [map_mul, map_add, map_one, hzeta]
        linear_combination (-B) * hn
      rw [e0, hwr, hs']
      push_cast
      ring
    rw [sign_eq_of_toComplex_eq _ _ e, sign_mul, sign_pos hwpos, mul_one]
  have h3 : sign (x.re * x.re - zeta * (x.im * x.im)) =
      SignType.sign (α * α - σ * σ) := by
    have e : toComplex (F := F) (x.re * x.re - zeta * (x.im * x.im)) =
        ((α * α - σ * σ : ℝ) : ℂ) := by
      have e0 : toComplex (F := F) (x.re * x.re - zeta * (x.im * x.im)) =
          A * A - (B * w) * (B * w) := by
        rw [map_sub, map_mul, map_mul, map_mul, hzeta]
        ring
      rw [e0, hs', hA']
      push_cast
      ring
    exact sign_eq_of_toComplex_eq _ _ e
  have h4 : toComplexE x = ((α + σ : ℝ) : ℂ) := by
    rw [toComplexE_apply, ← hA, ← hB, ← hw, hs', hA']
    push_cast
    ring
  simp only [signE]
  rw [h1, h2, h3, h4, Complex.ofReal_re]
  exact sign_add_cases _ _

/-- The image of the step embedding lies in `ℚ(rootC (lvl + 1))`. -/
theorem toComplexE_mem [PhaseSpan F] (x : QExt F (zeta : F)) :
    toComplexE x ∈ ℚ⟮rootC (lvl F + 1)⟯ := by
  have hm : ∀ y : F, toComplex (F := F) y ∈ ℚ⟮rootC (lvl F + 1)⟯ := fun y =>
    adjoin_rootC_le_succ _ ((PhaseSpan.toComplex_range _).2 ⟨y, rfl⟩)
  rw [toComplexE_apply]
  exact add_mem (hm _) (mul_mem (hm _) (IntermediateField.mem_adjoin_simple_self ℚ _))

/-- The step `F[ω]/(ω² = zeta)` is a phase ring of level `lvl + 1`. -/
noncomputable instance instPhaseRing [PhaseSpan F] : PhaseRing (QExt F (zeta : F)) where
  __ := instPhaseData
  three_le := Nat.le_succ_of_le (three_le (F := F))
  toComplex := toComplexE
  toComplex_zeta := by
    change toComplexE omega = rootC (lvl F + 1)
    simp [toComplexE_apply, omega]
  toComplex_ofRat q := by
    change toComplexE (ofBase (ofRat q)) = (q : ℂ)
    simpa [toComplexE_apply, ofBase] using toComplex_ofRat (F := F) q
  toComplex_injective := toComplexE_injective
  toComplex_conj := toComplexE_conjE
  sign_spec := signE_spec

/-- The step satisfies `PhaseSpan`. -/
instance instPhaseSpan [PhaseSpan F] : PhaseSpan (QExt F (zeta : F)) :=
  PhaseSpan.of_mem toComplexE_mem

end Laws

end QExt

end CatCrypt.Quantum
