/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.PiLin

/-!
# The T-cost of an angle

## Main definitions

* `angleTCost`: the T-cost of a rotation by an angle, the estimate of the T gates of its
  Clifford+T synthesis.

## Main results

* `angleTCost_eq`: `angleTCost θ` is `θ.tCost` at a multiple of `π/4` and `100` otherwise.
* `angleTCost_neg`, `angleTCost_one`, `angleTCost_half`, `angleTCost_quarter`: its values
  at `-θ`, `π`, `π/2` and `π/4`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-- The T-cost of a rotation by `θ`: `0` at a multiple of `π/2` (a Clifford rotation), `1` at an
odd multiple of `π/4` (a T gate up to Clifford gates) and `100` at any other angle, the estimate
of the T gates of its Clifford+T synthesis. -/
def angleTCost (θ : PiLin) : ℕ :=
  let q := 4 * θ.b
  if θ.a = 0 ∧ q.den = 1 then (if q.num % 2 = 0 then 0 else 1) else 100

/-- A rational `q` with `4 * q` an integer has denominator `4` exactly when `4 * q` is odd. -/
theorem den_eq_four_iff_of_den_four_mul {q : ℚ} (hq : (4 * q).den = 1) :
    q.den = 4 ↔ (4 * q).num % 2 ≠ 0 := by
  have hk : (((4 * q).num : ℤ) : ℚ) = 4 * q := Rat.intCast_num_of_den_eq_one hq
  have hq' : q = (((4 * q).num : ℤ) : ℚ) / 4 := by grind
  generalize (4 * q).num = k at hq' ⊢
  subst hq'
  obtain ⟨m, r, hr0, hr4, rfl⟩ : ∃ m r : ℤ, 0 ≤ r ∧ r < 4 ∧ k = 4 * m + r :=
    ⟨k / 4, k % 4, by omega, by omega, by omega⟩
  have he : (((4 * m + r : ℤ) : ℚ)) / 4 = (r : ℚ) / 4 + (m : ℚ) := by push_cast; ring
  rw [he, Rat.add_intCast_den]
  interval_cases r <;> norm_num <;> omega

/-- The T-cost of a rotation is the T count of its phase at a multiple of `π/4`, and `100`
otherwise. -/
theorem angleTCost_eq (θ : PiLin) :
    angleTCost θ = if θ.isPiQuarterMul then θ.tCost else 100 := by
  unfold angleTCost PiLin.isPiQuarterMul PiLin.tCost
  have := @den_eq_four_iff_of_den_four_mul θ.b
  grind

/-- The T-cost of a rotation by `-θ` is that of the rotation by `θ`. -/
theorem angleTCost_neg (θ : PiLin) : angleTCost (-θ) = angleTCost θ := by
  simp [angleTCost, Int.neg_emod_two]

/-- A rotation by `π` is Clifford. -/
theorem angleTCost_one : angleTCost 1 = 0 := by
  simp [angleTCost]

/-- A rotation by `π / 2` is Clifford. -/
theorem angleTCost_half : angleTCost (1 / 2) = 0 := by
  decide +kernel

/-- A rotation by `π / 4` costs one T gate. -/
theorem angleTCost_quarter : angleTCost (1 / 4) = 1 := by
  simp [angleTCost]

end CatCrypt.Quantum.Dialect
