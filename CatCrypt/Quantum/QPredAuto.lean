/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredCheck
public import CatCrypt.Quantum.GateUnitarity
public import CatCrypt.Quantum.ControlledProjections
public import CatCryptCore.Tactics.AutoDispatchCore

/-!
# Closing concrete gate identities by exact evaluation

An identity between complex matrices built from the constant gate matrices of the codebase by
products, sums, differences, rational scalars and the conjugate transpose is read as the image
under `toC` of an identity between matrices over `Z8 = Q(ζ)`, which `decide +kernel` checks
exactly.

## Main definitions

* `z8_decide` — the tactic: rewrite each constant and operation to its `Z8` form, apply
  `congrArg toC`, and close the equality of `Z8` matrices by `decide +kernel`.

## Main results

* `toC_hadamardZ`, `toC_pauliXZ`, `toC_pauliYZ`, `toC_pauliZZ`, `toC_phaseSZ`, `toC_tGateZ`,
  `toC_proj0Z`, `toC_proj1Z`, `toC_czZ`, `toC_cnotZ` — the `Z8` matrices of the gate constants
  have the constants as their image under `toC`.
* `toC_negOneZ8` — `toC` of the negation scaling is the scalar `(-1 : ℂ)`.
* `pauliX_mul_self_z8`, `pauliZ_mul_pauliX_z8`, `phaseS_mul_pauliZ_z8`,
  `pauliX_proj0_pauliX_z8`, `czGate_mul_self_z8`, `tGate_sq_eq_phaseS_z8`,
  `hadamard_pauliX_hadamard_z8`, `hadamard_pauliZ_hadamard_z8`, `hadamard_sq_z8` — the
  identities of `GottesmanKnill`, `ControlledProjections` and `GateUnitarity` re-proved by
  `z8_decide`.
* `pauliX_mul_self_auto`, `czGate_mul_self_auto`, `hadamard_pauliX_hadamard_auto` — three of
  these identities re-proved by `catcrypt_auto`, which reaches `z8_decide` through the shape
  "Z8 gate identity".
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
theorem toC_czZ : toC czZ = czGate :=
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

/-! ## The tactic -/

/-- Close an equation between complex matrices built from the gate constants by `*`, `+`, `-`,
`1`, `(-1 : ℂ) •` and conjugate transpose: rewrite to `Z8` matrices, then `decide +kernel`. -/
macro "z8_decide" : tactic =>
  `(tactic| (
    simp only [← CatCrypt.Quantum.QPredAuto.toC_hadamardZ,
      ← CatCrypt.Quantum.QPredAuto.toC_pauliXZ, ← CatCrypt.Quantum.QPredAuto.toC_pauliYZ,
      ← CatCrypt.Quantum.QPredAuto.toC_pauliZZ, ← CatCrypt.Quantum.QPredAuto.toC_phaseSZ,
      ← CatCrypt.Quantum.QPredAuto.toC_tGateZ, ← CatCrypt.Quantum.QPredAuto.toC_czZ,
      ← CatCrypt.Quantum.QPredAuto.toC_cnotZ, ← CatCrypt.Quantum.QPredAuto.toC_proj0Z,
      ← CatCrypt.Quantum.QPredAuto.toC_proj1Z, ← CatCrypt.Quantum.QPredAuto.toC_negOneZ8,
      ← CatCrypt.Quantum.QPredCheck.toC_mul, ← CatCrypt.Quantum.QPredCheck.toC_add,
      ← CatCrypt.Quantum.QPredCheck.toC_one, ← CatCrypt.Quantum.QPredCheck.toC_adjZ8]
    apply CatCrypt.Quantum.QPredAuto.toC_congr
    decide +kernel))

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
theorem czGate_mul_self_z8 : czGate * czGate = 1 := by z8_decide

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
  all [app Eq/3, mentions [CatCrypt.Quantum.Programs.Qubit.hadamard,
    CatCrypt.Quantum.Programs.Qubit.pauliX, CatCrypt.Quantum.Programs.Qubit.pauliY,
    CatCrypt.Quantum.Programs.Qubit.pauliZ, CatCrypt.Quantum.Programs.Qubit.phaseS,
    CatCrypt.Quantum.Programs.Qubit.tGate, CatCrypt.Quantum.QCircuit.czGate,
    CatCrypt.Quantum.Programs.Qubit.cnot, CatCrypt.Quantum.ControlledGates.proj0,
    CatCrypt.Quantum.ControlledGates.proj1]]

catcrypt_auto_arm "Z8 gate identity" order 10 := "z8_decide"

/-- `pauliX_mul_self`; `catcrypt_auto?` selects `z8_decide`. -/
theorem pauliX_mul_self_auto : pauliX * pauliX = 1 := by z8_decide

/-- `czGate_mul_self`; `catcrypt_auto?` selects `z8_decide`. -/
theorem czGate_mul_self_auto : czGate * czGate = 1 := by z8_decide

/-- `hadamard_pauliX_hadamard`; `catcrypt_auto?` selects `z8_decide`. -/
theorem hadamard_pauliX_hadamard_auto :
    hadamard * pauliX * hadamard = (pauliZ : Matrix (Fin 2) (Fin 2) ℂ) := by z8_decide

end CatCrypt.Quantum.QPredAuto
