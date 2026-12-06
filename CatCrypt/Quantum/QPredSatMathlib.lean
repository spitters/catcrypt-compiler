/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredSat
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# The computable field Z8 is the cyclotomic field of order eight

`Z8` is the computable model of Q(ζ), ζ = e^{iπ/4}. This file identifies it with Mathlib's
`CyclotomicField 8 ℚ` and shows that the embedding into ℂ factors through the identification.

## Main definitions

* `zetaK`: the primitive eighth root of unity of `CyclotomicField 8 ℚ`.
* `Z8.toCyclotomicFun`, `Z8.toCyclotomic`: the ring homomorphism sending
  `(c0, c1, c2, c3)` to `c0 + c1 ζ + c2 ζ² + c3 ζ³`.
* `Z8EquivCyclotomic`: the ring isomorphism `Z8 ≃+* CyclotomicField 8 ℚ`.
* `cyclotomicToComplex`: the embedding `CyclotomicField 8 ℚ →+* ℂ` sending `zetaK` to `zetaC`,
  obtained from `IsPrimitiveRoot.embeddingsEquivPrimitiveRoots`.

## Main results

* `toCyclotomic_bijective`: the ring homomorphism is bijective (injective through `toComplex`,
  surjective by the dimension of the cyclotomic field).
* `toComplex_eq_comp`, `toComplex_eq_cyclotomicToComplex_comp_equiv`: `Z8.toComplex` is the
  embedding of the cyclotomic field composed with the isomorphism.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.QPredSat

/-- The cyclotomic field of order eight over the rationals. -/
abbrev K8 : Type := CyclotomicField 8 ℚ

instance instCyclotomic8 : IsCyclotomicExtension {8} ℚ K8 :=
  CyclotomicField.isCyclotomicExtension 8 ℚ

/-- The primitive eighth root of unity of `CyclotomicField 8 ℚ`. -/
noncomputable def zetaK : K8 := IsCyclotomicExtension.zeta 8 ℚ K8

lemma zetaK_prim : IsPrimitiveRoot zetaK 8 := IsCyclotomicExtension.zeta_spec 8 ℚ K8

lemma zetaK_pow_four : zetaK ^ 4 = -1 := by
  have h2 : zetaK ^ 4 * zetaK ^ 4 = 1 := by rw [← pow_add]; exact zetaK_prim.pow_eq_one
  have hne : zetaK ^ 4 ≠ 1 := zetaK_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  exact (mul_self_eq_one_iff.mp h2).resolve_left hne

namespace Z8

/-- The map `(c0, c1, c2, c3) ↦ c0 + c1 ζ + c2 ζ² + c3 ζ³` into the cyclotomic field. -/
noncomputable def toCyclotomicFun (x : Z8) : K8 :=
  (x.c0 : K8) + x.c1 * zetaK + x.c2 * zetaK ^ 2 + x.c3 * zetaK ^ 3

lemma toCyclotomicFun_mul (x y : Z8) :
    toCyclotomicFun (x * y) = toCyclotomicFun x * toCyclotomicFun y := by
  have h := zetaK_pow_four
  simp only [toCyclotomicFun, c0_mul, c1_mul, c2_mul, c3_mul, Rat.cast_add, Rat.cast_sub,
    Rat.cast_mul]
  linear_combination (-((x.c1 : K8) * y.c3 + x.c2 * y.c2 + x.c3 * y.c1) +
    ((x.c2 : K8) * y.c3 + x.c3 * y.c2) * zetaK * (-1) + (x.c3 * y.c3) * zetaK ^ 2 * (-1)) * h

/-- The ring homomorphism from `Z8` into the cyclotomic field. -/
noncomputable def toCyclotomic : Z8 →+* K8 where
  toFun := toCyclotomicFun
  map_one' := by simp [toCyclotomicFun]
  map_mul' := toCyclotomicFun_mul
  map_zero' := by simp [toCyclotomicFun]
  map_add' x y := by
    simp only [toCyclotomicFun, c0_add, c1_add, c2_add, c3_add, Rat.cast_add]; ring

end Z8

lemma zetaC_prim : IsPrimitiveRoot zetaC 8 := by
  have h := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have e : zetaC = Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) := by
    rw [zetaC_eq_exp]; congr 1; push_cast; ring
  rw [e]; exact h

lemma irreducible_cyclotomic_eight : Irreducible (Polynomial.cyclotomic 8 ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by norm_num)

/-- The embedding of the cyclotomic field into ℂ sending `zetaK` to `zetaC`. It is the algebra
homomorphism that `IsPrimitiveRoot.embeddingsEquivPrimitiveRoots` attaches to the primitive
root `zetaC`. -/
noncomputable def cyclotomicToComplex : K8 →+* ℂ :=
  ((zetaK_prim.embeddingsEquivPrimitiveRoots ℂ irreducible_cyclotomic_eight).symm
    ⟨zetaC, (mem_primitiveRoots (by norm_num)).mpr zetaC_prim⟩ : K8 →ₐ[ℚ] ℂ).toRingHom

lemma cyclotomicToComplex_zetaK : cyclotomicToComplex zetaK = zetaC := by
  have := (zetaK_prim.embeddingsEquivPrimitiveRoots ℂ irreducible_cyclotomic_eight).apply_symm_apply
    ⟨zetaC, (mem_primitiveRoots (by norm_num)).mpr zetaC_prim⟩
  exact congrArg Subtype.val this

lemma cyclotomicToComplex_toCyclotomic (x : Z8) :
    cyclotomicToComplex (Z8.toCyclotomic x) = Z8.toComplex x := by
  simp [Z8.toCyclotomic, Z8.toCyclotomicFun, Z8.toComplex_apply, Z8.toComplexFun,
    cyclotomicToComplex_zetaK]

lemma toComplex_eq_comp : Z8.toComplex = cyclotomicToComplex.comp Z8.toCyclotomic :=
  RingHom.ext fun x => (cyclotomicToComplex_toCyclotomic x).symm

lemma toCyclotomic_injective : Function.Injective Z8.toCyclotomic := by
  intro x y h
  apply Z8.toComplex_injective
  rw [← cyclotomicToComplex_toCyclotomic, ← cyclotomicToComplex_toCyclotomic, h]

/-- The ℚ-linear map from four rational coordinates to the cyclotomic field. -/
noncomputable def coordLinear : (Fin 4 → ℚ) →ₗ[ℚ] K8 where
  toFun v := Z8.toCyclotomic ⟨v 0, v 1, v 2, v 3⟩
  map_add' u v := by
    rw [← map_add]; rfl
  map_smul' c v := by
    simp only [Z8.toCyclotomic, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Z8.toCyclotomicFun, Pi.smul_apply, smul_eq_mul, Rat.cast_mul,
      Algebra.smul_def, eq_ratCast, Rat.cast_id]
    ring

lemma toCyclotomic_surjective : Function.Surjective Z8.toCyclotomic := by
  have hinj : Function.Injective coordLinear := by
    intro u v h
    have := toCyclotomic_injective h
    have h0 := congrArg Z8.c0 this
    have h1 := congrArg Z8.c1 this
    have h2 := congrArg Z8.c2 this
    have h3 := congrArg Z8.c3 this
    funext i; fin_cases i <;> assumption
  have hrank : Module.finrank ℚ (Fin 4 → ℚ) = Module.finrank ℚ K8 := by
    rw [IsCyclotomicExtension.finrank K8 irreducible_cyclotomic_eight]
    simp only [Module.finrank_fin_fun]
    decide +kernel
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj
  intro y
  obtain ⟨v, hv⟩ := hsurj y
  exact ⟨⟨v 0, v 1, v 2, v 3⟩, hv⟩

lemma toCyclotomic_bijective : Function.Bijective Z8.toCyclotomic :=
  ⟨toCyclotomic_injective, toCyclotomic_surjective⟩

/-- The ring isomorphism between `Z8` and `CyclotomicField 8 ℚ`. -/
noncomputable def Z8EquivCyclotomic : Z8 ≃+* K8 :=
  RingEquiv.ofBijective Z8.toCyclotomic toCyclotomic_bijective

/-- Unfolding lemma for `Z8EquivCyclotomic`. -/
lemma Z8EquivCyclotomic_apply (x : Z8) :
    Z8EquivCyclotomic x = (x.c0 : K8) + x.c1 * zetaK + x.c2 * zetaK ^ 2 + x.c3 * zetaK ^ 3 := rfl

/-- The embedding of `Z8` into ℂ is the embedding of the cyclotomic field composed with the
isomorphism. -/
theorem toComplex_eq_cyclotomicToComplex_comp_equiv :
    Z8.toComplex = cyclotomicToComplex.comp Z8EquivCyclotomic.toRingHom := toComplex_eq_comp

end CatCrypt.Quantum.QPredSat
