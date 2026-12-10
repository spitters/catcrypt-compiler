/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredSat
public import CatCrypt.Quantum.PhaseRing

/-!
# The tower of exact phase rings over the eighth roots of unity

`Z8 = ℚ(ζ₈)` is the base phase ring of level 3; each quadratic extension `QExt F zeta` adjoins a
square root of the root of the level below.

## Main definitions

* `instPhaseDataZ8`, `instPhaseRingZ8`, `instPhaseSpanZ8`: `Z8` is a phase ring of level 3.
* `Z16`, `Z32`, `Z64`: the phase rings `ℚ(ζ₁₆)`, `ℚ(ζ₃₂)`, `ℚ(ζ₆₄)` of levels 4, 5, 6.

## Main results

* `zetaC_eq_rootC`: the root `zetaC` of `Z8` is `rootC 3`.
* Kernel-checked evaluations of roots, conjugation and exact signs in `Z16`, `Z32`, `Z64`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum

open QPredSat IntermediateField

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

/-- The image of `Z8` in ℂ is `ℚ(rootC 3)`. -/
instance instPhaseSpanZ8 : PhaseSpan Z8 :=
  PhaseSpan.of_mem fun x => by
    change Z8.toComplex x ∈ ℚ⟮rootC 3⟯
    have hz : zetaC ∈ ℚ⟮rootC 3⟯ := zetaC_eq_rootC ▸ mem_adjoin_simple_self ℚ (rootC 3)
    have hq : ∀ q : ℚ, (q : ℂ) ∈ ℚ⟮rootC 3⟯ := fun q => SubfieldClass.ratCast_mem _ q
    rw [Z8.toComplex_apply, Z8.toComplexFun]
    exact add_mem (add_mem (add_mem (hq _) (mul_mem (hq _) hz)) (mul_mem (hq _) (pow_mem hz 2)))
      (mul_mem (hq _) (pow_mem hz 3))

/-- The cyclotomic field `ℚ(ζ₁₆)`, level 4. -/
abbrev Z16 : Type := QExt Z8 (PhaseData.zeta : Z8)

/-- The cyclotomic field `ℚ(ζ₃₂)`, level 5. -/
abbrev Z32 : Type := QExt Z16 (PhaseData.zeta : Z16)

/-- The cyclotomic field `ℚ(ζ₆₄)`, level 6. -/
abbrev Z64 : Type := QExt Z32 (PhaseData.zeta : Z32)

namespace PhaseTower

open PhaseData

/-- `2cos(π/8) = ζ₁₆ + ζ₁₆⁻¹` in `Z16`. -/
def c16 : Z16 := zeta + conj zeta

/-- `2cos(π/16) = ζ₃₂ + ζ₃₂⁻¹` in `Z32`. -/
def c32 : Z32 := zeta + conj zeta

example : lvl Z64 = 6 := by decide +kernel
example : (zeta : Z16) ^ 8 = -1 := by decide +kernel
example : (zeta : Z16) ^ 4 ≠ -1 := by decide +kernel
example : (zeta : Z64) ^ 32 = -1 := by decide +kernel
example : conj c16 = c16 := by decide +kernel
example : sign c16 = 1 := by decide +kernel
example : sign (-c16) = -1 := by decide +kernel
example : sign (c16 - ofRat (18477 / 10000)) = 1 := by decide +kernel
example : sign (c16 - ofRat (18478 / 10000)) = -1 := by decide +kernel
example : sign (c16 * c16 - QExt.ofBase (⟨2, 1, 0, -1⟩ : Z8)) = 0 := by decide +kernel
example : sign (c32 - ofRat (196157 / 100000)) = 1 := by decide +kernel
example : sign (c32 - ofRat (196158 / 100000)) = -1 := by decide +kernel

end PhaseTower

end CatCrypt.Quantum
