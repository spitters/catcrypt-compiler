/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.AngleQ
public import CatCrypt.Quantum.Optimization.FusionSound
public import CatCrypt.Quantum.Optimization.ZXBridge
public import CatCrypt.Quantum.ZXGraphDenote
public import CatCrypt.Quantum.Optimization.TCountOpt

/-!
# Rotations carried as rational multiples of `π`

`Gate.Rz` carries a real, and that one field is what stops three separate
things. The template matcher had to decide gate equality classically. The
template `T†;T† ↦ Rz (-(π/2))` names a real and so does not evaluate. The
phase-polynomial pass tests `θ = 0` and resynthesises `Rz q θ`, and neither
step computes. The ZX front declines a rotation by `π/2` even though `π/2`
names a residue, because it must read the constructor rather than the angle.

`AngleQ` is the angle type of the discrete gate set — the rational `q` denoting
`q · π` — and it is the representation VOQC's `RzQ` gate set and PyZX's
`Fraction` phases both use. This module spends it: `rzqGates` turns a rotation
by a rational multiple of `π/4` into `Z`, `S` and `T` gates, which are `Gate`
constructors, evaluate, and lie in the fragment the ZX front accepts. An angle
outside that set falls back to `Gate.Rz` and is left alone.

## Main definitions

* `quarterTurns` — the numerator of `a` in quarter turns, when there is one.
* `rzqGates` — the gates realizing a rotation by `a`.

## Main results

* `rzqGates_unitary` — the gates realize the rotation they came from.
* `unitaryDenote_rzqGates` — and therefore denote the same channel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.RzQGates

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.FusionSound
open CatCrypt.Quantum.Optimization.ZXBridge

variable {n : ℕ}

/-! ## The three Clifford rotations as `rzGate` -/

theorem tGate_eq_rz : tGate = rzGate (Real.pi / 4) := rfl

theorem exp_I_pi_div_two : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I :=
  CatCrypt.Quantum.ZXGraph.exp_pi_div_two_eq_I

theorem exp_I_pi : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
  rw [show Complex.I * ((Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I from by ring]
  exact Complex.exp_pi_mul_I

theorem phaseS_eq_rz : phaseS = rzGate (Real.pi / 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseS, rzGate, Matrix.of_apply]
  rw [show (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I * (((Real.pi / 2 : ℝ)) : ℂ) from by
    push_cast; ring, exp_I_pi_div_two]

theorem pauliZ_eq_rz : pauliZ = rzGate Real.pi := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, rzGate, Matrix.of_apply]
  exact exp_I_pi.symm

/-! ## The decomposition -/

/-- The numerator of `a` in quarter turns, when `a` is a whole number of them.
    `a` denotes `a · π`, so `a = k/4` denotes `k · π/4`. -/
def quarterTurns (a : AngleQ) : Option ℤ :=
  if (4 * a).den = 1 then some (4 * a).num else none

/-- The gates realizing `Rz` at `k` quarter turns: one `Z` for the `π` bit of
    the residue, one `S` for the `π/2` bit, one `T` for the `π/4` bit. The
    T-count of the result is therefore `1` when `k` is odd and `0` when it is
    even, which is the least a rotation by `k · π/4` can cost. -/
def quarterGates (q : Fin n) (k : ℤ) : List (Gate n) :=
  let r := (k % 8).toNat
  (if r / 4 % 2 = 1 then [Gate.Z q] else []) ++
    (if r / 2 % 2 = 1 then [Gate.S q] else []) ++
      (if r % 2 = 1 then [Gate.T q] else [])

/-- **The gates a rotation by `a` becomes**, when `a` is a whole number of
    quarter turns: `Z`/`S`/`T` gates, which evaluate and lie in the fragment the
    ZX front accepts. `none` outside that set, so a caller that must keep the
    rotation writes the `Gate.Rz` itself rather than being handed one. -/
def rzqGates (q : Fin n) (a : AngleQ) : Option (List (Gate n)) :=
  (quarterTurns a).map (quarterGates q)

/-! ## What the decomposition costs -/

open CatCrypt.Quantum.Optimization.TCountOpt in
/-- A rotation by an even number of quarter turns is Clifford and costs no
    `T`; an odd one costs exactly one. -/
theorem tCount_quarterGates (q : Fin n) (k : ℤ) :
    tCount (Circuit.ofList (quarterGates q k)) = (k % 8).toNat % 2 := by
  show tCount (Circuit.ofList
    ((if (k % 8).toNat / 4 % 2 = 1 then [Gate.Z q] else []) ++
      (if (k % 8).toNat / 2 % 2 = 1 then [Gate.S q] else []) ++
        (if (k % 8).toNat % 2 = 1 then [Gate.T q] else []))) = _
  have hk : (k % 8).toNat % 2 = 0 ∨ (k % 8).toNat % 2 = 1 := by omega
  rcases hk with h | h <;>
    split_ifs <;>
      simp_all [Circuit.ofList, tCount, isT]

#guard quarterTurns (1 / 4) = some 1
#guard quarterTurns (1 / 2) = some 2
#guard quarterTurns 1 = some 4
#guard quarterTurns (-(1 / 4)) = some (-1)
#guard quarterTurns (1 / 8) = none

-- `T` is one quarter turn and stays one gate.
#guard (quarterGates (0 : Fin 1) 1).length = 1

-- `S` is two, and is one gate rather than two `T`s.
#guard (quarterGates (0 : Fin 1) 2).length = 1

-- `S†` is six: `Z` then `S`, two gates, and no `T`.
#guard (quarterGates (0 : Fin 1) 6).length = 2

-- Three quarter turns is `S` then `T`.
#guard (quarterGates (0 : Fin 1) 3).length = 2

-- A whole turn is `Z`.
#guard (quarterGates (0 : Fin 1) 4).length = 1

-- Two whole turns is the identity and emits nothing.
#guard (quarterGates (0 : Fin 1) 8).length = 0

/-! ## The decomposition realizes the rotation -/

theorem rzGate_zero : rzGate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rzGate, Matrix.of_apply]

/-- **The emitted gates are the rotation**, at the residue of `k` mod eight. -/
theorem quarterGates_unitary (q : Fin n) (k : ℤ) :
    circuitUnitaryN (Circuit.ofList (quarterGates q k))
      = embedGate1 n q (rzGate (((k % 8).toNat : ℝ) * (Real.pi / 4))) := by
  have h0 : 0 ≤ k % 8 := Int.emod_nonneg k (by norm_num)
  have h8 : k % 8 < 8 := Int.emod_lt_of_pos k (by norm_num)
  have hb : (k % 8).toNat < 8 := by omega
  show circuitUnitaryN (Circuit.ofList
      ((if (k % 8).toNat / 4 % 2 = 1 then [Gate.Z q] else []) ++
        (if (k % 8).toNat / 2 % 2 = 1 then [Gate.S q] else []) ++
          (if (k % 8).toNat % 2 = 1 then [Gate.T q] else []))) = _
  interval_cases h : (k % 8).toNat <;>
    norm_num [Circuit.ofList, circuitUnitaryN, gateEmbedding, embedGate1_one,
      embedGate1_mul, tGate_eq_rz, phaseS_eq_rz, pauliZ_eq_rz, rzGate_mul, rzGate_zero]
  all_goals
    first
      | rfl
      | (congr 2; ring)

/-- The angle a whole number of quarter turns denotes. -/
theorem toReal_of_quarterTurns {a : AngleQ} {k : ℤ} (h : quarterTurns a = some k) :
    AngleQ.toReal a = (k : ℝ) * (Real.pi / 4) := by
  rw [quarterTurns] at h
  split at h
  · next hd =>
    have hk : (4 * a).num = k := by simpa using h
    have h4 : (4 : ℚ) * a = (k : ℚ) := by
      rw [← hk]
      exact ((Rat.den_eq_one_iff _).1 hd).symm
    have ha : (a : ℝ) = (k : ℝ) / 4 := by
      have hc := congrArg (fun x : ℚ => (x : ℝ)) h4
      push_cast at hc
      linarith
    show (a : ℝ) * Real.pi = _
    rw [ha]; ring
  · exact absurd h (by simp)

/-- **The gates a rotation becomes realize that rotation.** -/
theorem rzqGates_unitary (q : Fin n) (a : AngleQ) {l : List (Gate n)}
    (h : rzqGates q a = some l) :
    circuitUnitaryN (Circuit.ofList l)
      = circuitUnitaryN (Circuit.single (Gate.Rz q (AngleQ.toReal a))) := by
  rw [show rzqGates q a = (quarterTurns a).map (quarterGates q) from rfl,
    Option.map_eq_some_iff] at h
  obtain ⟨k, hk, rfl⟩ := h
  have h0 : 0 ≤ k % 8 := Int.emod_nonneg k (by norm_num)
  have ht : ((k % 8).toNat : ℤ) = k % 8 := Int.toNat_of_nonneg h0
  have hz : (k : ℤ) = ((k % 8).toNat : ℤ) + (k / 8) * 8 := by omega
  have hsplit : (k : ℝ) = ((k % 8).toNat : ℝ) + ((k / 8 : ℤ) : ℝ) * 8 := by
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) hz
  rw [quarterGates_unitary q k]
  show embedGate1 n q (rzGate (((k % 8).toNat : ℝ) * (Real.pi / 4)))
      = 1 * gateEmbedding (Gate.Rz q (AngleQ.toReal a))
  rw [Matrix.one_mul]
  show embedGate1 n q (rzGate (((k % 8).toNat : ℝ) * (Real.pi / 4)))
      = embedGate1 n q (rzGate (AngleQ.toReal a))
  congr 1
  have hang : AngleQ.toReal a
      = ((k % 8).toNat : ℝ) * (Real.pi / 4) + ((k / 8 : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [toReal_of_quarterTurns hk, hsplit]; ring
  rw [hang, rzGate_add_int_mul_two_pi]

/-- **And therefore denote the same channel.** -/
theorem unitaryDenote_rzqGates (q : Fin n) (a : AngleQ) {l : List (Gate n)}
    (h : rzqGates q a = some l) :
    unitaryDenote (Circuit.ofList l)
      = unitaryDenote (Circuit.single (Gate.Rz q (AngleQ.toReal a))) :=
  unitaryDenote_eq_of_circuitUnitaryN_smul _ _ 1 (by
    rw [rzqGates_unitary q a h, one_smul])

/-! ## The total form

`rzqGates` declines an angle outside the quarter-turn set, which forced every
caller to be `Option`-valued. `Gate.RzQ` carries such an angle, so there is
always something to emit. -/

/-- The gates a rotation by `a` becomes: the `Z`/`S`/`T` decomposition when `a`
    is a whole number of quarter turns, and the rotation itself otherwise. -/
def rzqGatesTotal (q : Fin n) (a : AngleQ) : List (Gate n) :=
  (rzqGates q a).getD [Gate.RzQ q a]

/-- **What it emits is the rotation.** -/
theorem rzqGatesTotal_unitary (q : Fin n) (a : AngleQ) :
    circuitUnitaryN (Circuit.ofList (rzqGatesTotal q a))
      = circuitUnitaryN (Circuit.single (Gate.Rz q (AngleQ.toReal a))) := by
  rw [rzqGatesTotal]
  cases h : rzqGates q a with
  | none =>
    show circuitUnitaryN (Circuit.ofList [Gate.RzQ q a]) = _
    change 1 * embedGate1 n q (rzGate (PiLin.toReal (PiLin.ofPi a)))
      = 1 * embedGate1 n q (rzGate (AngleQ.toReal a))
    rw [PiLin.toReal_ofPi_eq_qasm]
  | some l =>
    show circuitUnitaryN (Circuit.ofList l) = _
    exact rzqGates_unitary q a h

/-- **And therefore denotes the same channel.** -/
theorem unitaryDenote_rzqGatesTotal (q : Fin n) (a : AngleQ) :
    unitaryDenote (Circuit.ofList (rzqGatesTotal q a))
      = unitaryDenote (Circuit.single (Gate.Rz q (AngleQ.toReal a))) :=
  unitaryDenote_eq_of_circuitUnitaryN_smul _ _ 1 (by
    rw [rzqGatesTotal_unitary q a, one_smul])

end CatCrypt.Quantum.RzQGates
