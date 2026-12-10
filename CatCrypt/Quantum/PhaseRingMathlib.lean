/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.PhaseTower
public import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Exact phase rings are cyclotomic fields

A phase ring `F` of level `l` whose embedding into ℂ has image `ℚ(exp(2πi/2^l))`
(`PhaseSpan F`) is isomorphic as a ring to `CyclotomicField (2^l) ℚ`. The isomorphism is the
embedding with its codomain restricted to the image, followed by the uniqueness of cyclotomic
extensions up to isomorphism.

## Main definitions

* `PhaseRing.toAdjoin`: the embedding of `F` with codomain `ℚ(rootC lvl)`.
* `PhaseRing.equivAdjoin`: the ring isomorphism `F ≃+* ℚ(rootC lvl)`.
* `PhaseRing.equivCyclotomic`: the ring isomorphism `F ≃+* CyclotomicField (2^lvl) ℚ`.
* `Z16EquivCyclotomic`, `Z32EquivCyclotomic`, `Z64EquivCyclotomic`: its instances on the
  tower over `Z8`.

## Main results

* `PhaseRing.isPrimitiveRoot_zeta`: `zeta` is a primitive `2^lvl`-th root of unity in `F`.
* `PhaseRing.isPrimitiveRoot_equivCyclotomic_zeta`: the isomorphism sends `zeta` to a primitive
  `2^lvl`-th root of unity of the cyclotomic field.
-/

@[expose] public section

set_option autoImplicit false

open IntermediateField

namespace CatCrypt.Quantum

namespace PhaseRing

open PhaseData

variable (F : Type) [PhaseRing F] [PhaseSpan F]

/-- The embedding of `F` into ℂ with codomain its image `ℚ(rootC lvl)`. -/
noncomputable def toAdjoin : F →+* ℚ⟮rootC (lvl F)⟯ :=
  (toComplex (F := F)).codRestrict ℚ⟮rootC (lvl F)⟯
    fun x => (PhaseSpan.toComplex_range _).2 ⟨x, rfl⟩

/-- Unfolding lemma for `toAdjoin`. -/
@[simp] lemma coe_toAdjoin (x : F) : (toAdjoin F x : ℂ) = toComplex (F := F) x := rfl

/-- The corestricted embedding is bijective. -/
theorem toAdjoin_bijective : Function.Bijective (toAdjoin F) := by
  constructor
  · intro x y h
    exact toComplex_injective (congrArg Subtype.val h)
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx⟩ := (PhaseSpan.toComplex_range z).1 hz
    exact ⟨x, Subtype.ext hx⟩

/-- The ring isomorphism between a phase ring and `ℚ(rootC lvl)`. -/
noncomputable def equivAdjoin : F ≃+* ℚ⟮rootC (lvl F)⟯ :=
  RingEquiv.ofBijective (toAdjoin F) (toAdjoin_bijective F)

/-- `ℚ(rootC l)` is a cyclotomic extension of ℚ of order `2^l`. -/
instance isCyclotomicExtension_adjoin_rootC (l : ℕ) :
    IsCyclotomicExtension {2 ^ l} ℚ ℚ⟮rootC l⟯ :=
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  (rootC_prim l).intermediateField_adjoin_isCyclotomicExtension ℚ

/-- The ring isomorphism between a phase ring of level `l` and `CyclotomicField n ℚ`, for
`n = 2^l` given as a numeral or another term equal to `2^l`. -/
noncomputable def equivCyclotomicOf (n : ℕ) (h : 2 ^ lvl F = n) :
    F ≃+* CyclotomicField n ℚ :=
  have : NeZero n := ⟨h ▸ by positivity⟩
  have : IsCyclotomicExtension {n} ℚ ℚ⟮rootC (lvl F)⟯ := h ▸ inferInstance
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  (equivAdjoin F).trans
    (IsCyclotomicExtension.algEquiv {n} ℚ ℚ⟮rootC (lvl F)⟯ (CyclotomicField n ℚ)).toRingEquiv

/-- The ring isomorphism between a phase ring of level `l` and `CyclotomicField (2^l) ℚ`. -/
noncomputable def equivCyclotomic : F ≃+* CyclotomicField (2 ^ lvl F) ℚ :=
  equivCyclotomicOf F _ rfl

omit [PhaseSpan F] in
/-- `zeta` is a primitive `2^lvl`-th root of unity of the phase ring. -/
theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta : F) (2 ^ lvl F) := by
  have h := rootC_prim (lvl F)
  rw [← toComplex_zeta (F := F)] at h
  exact h.of_map_of_injective toComplex_injective

/-- The isomorphism sends `zeta` to a primitive `2^lvl`-th root of unity. -/
theorem isPrimitiveRoot_equivCyclotomic_zeta :
    IsPrimitiveRoot (equivCyclotomic F zeta) (2 ^ lvl F) :=
  (isPrimitiveRoot_zeta F).map_of_injective (equivCyclotomic F).injective

end PhaseRing

/-- The ring isomorphism `Z16 ≃+* CyclotomicField 16 ℚ`. -/
noncomputable def Z16EquivCyclotomic : Z16 ≃+* CyclotomicField 16 ℚ :=
  PhaseRing.equivCyclotomicOf Z16 16 (by decide)

/-- The ring isomorphism `Z32 ≃+* CyclotomicField 32 ℚ`. -/
noncomputable def Z32EquivCyclotomic : Z32 ≃+* CyclotomicField 32 ℚ :=
  PhaseRing.equivCyclotomicOf Z32 32 (by decide)

/-- The ring isomorphism `Z64 ≃+* CyclotomicField 64 ℚ`. -/
noncomputable def Z64EquivCyclotomic : Z64 ≃+* CyclotomicField 64 ℚ :=
  @PhaseRing.equivCyclotomicOf Z64 (QExt.instPhaseRing (F := Z32)) (QExt.instPhaseSpan (F := Z32))
    64 (by decide)

end CatCrypt.Quantum
