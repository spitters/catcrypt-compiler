/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.CSSCode

/-!
# Correctable Pauli errors of CSS codes

A set `E` of Pauli errors `X(eₓ) Z(e_z)` is correctable by a CSS code in Gottesman's sense when
for any two errors the `X` part `eₓ + e'ₓ` of their product is an `X`-type stabilizer as soon as
it commutes with the `Z`-type stabilizers, and the same holds for the `Z` part. Such a set
satisfies the Knill–Laflamme condition: the code projector compresses the product of two
errors to `0` (a part anticommutes with a stabilizer, which fixes the code space) or to `±P`
(both parts are stabilizers). With `knill_laflamme_iff_correctable` the Pauli error channel of
`E`, with any probabilities, has a completely positive trace-preserving recovery.

## Main definitions

* `CSSCode.Correctable C E` — Gottesman's condition for the Pauli errors `E`.
* `CSSCode.pauliOp e` — the Pauli operator `X(eₓ) Z(e_z)`.
* `CSSCode.pauliErrorSet E p hp` — the Pauli error channel with error `e` of probability `p e`.
* `CSSCode.singleErrors n`, `CSSCode.weight`, `CSSCode.IsLogical` — the errors of weight at most
  one, the weight of a Pauli operator and the logical operators of a code.

## Main results

* `CSSCode.pauliOp_conjTranspose_mul` — the product of two Pauli errors as one Pauli operator.
* `CSSCode.codeProj_sandwich` — `P X(u) Z(w) P` is a multiple of `P` when each part is a
  stabilizer or fails to commute with one.
* `CSSCode.knillLaflamme_of_correctable` — a correctable set of Pauli errors satisfies the
  Knill–Laflamme condition.
* `CSSCode.isCorrectableBy_of_correctable` — its error channel has a recovery channel.

## References

* E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, PRA 55(2), 1997.
* D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, Caltech, 1997.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix NNReal
open Matrix
open CatCrypt.Quantum.QuantumErrorCorrection
open CatCrypt.Quantum.GottesmanKnill (zmod2_cases)

noncomputable section

namespace CatCrypt.Quantum.CSSCode

variable {n : ℕ}

/-- **Gottesman's condition** for a set of Pauli errors `(eₓ, e_z)`: for any two errors, the `X`
part of their product is an `X`-type stabilizer whenever it commutes with the `Z`-type
stabilizers, and the `Z` part is a `Z`-type stabilizer whenever it commutes with the `X`-type
stabilizers. -/
def Correctable (C : CSSCode n) (E : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E,
    ((∀ b ∈ C.Z, (e.1 + e'.1) ⬝ᵥ b = 0) → e.1 + e'.1 ∈ C.X) ∧
    ((∀ a ∈ C.X, (e.2 + e'.2) ⬝ᵥ a = 0) → e.2 + e'.2 ∈ C.Z)

/-- The Pauli operator `X(eₓ) Z(e_z)`. -/
def pauliOp (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  xOp e.1 * zOp e.2

/-- The product of two Pauli errors is a signed Pauli operator. -/
theorem pauliOp_conjTranspose_mul (e e' : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (pauliOp e)ᴴ * pauliOp e' =
      (-1 : ℂ) ^ ((e.1 + e'.1) ⬝ᵥ e.2).val • (xOp (e.1 + e'.1) * zOp (e.2 + e'.2)) := by
  rw [pauliOp, pauliOp, conjTranspose_mul, xOp_conjTranspose, zOp_conjTranspose, mul_assoc,
    ← mul_assoc (xOp e.1), ← xOp_add, ← mul_assoc, zOp_mul_xOp, smul_mul_assoc, mul_assoc,
    ← zOp_add]

/-- A Pauli operator is unitary. -/
theorem pauliOp_conjTranspose_mul_self (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    (pauliOp e)ᴴ * pauliOp e = 1 := by
  rw [pauliOp_conjTranspose_mul, add_self_vec, add_self_vec, zero_dotProduct, xOp_zero, zOp_zero,
    ZMod.val_zero, pow_zero, one_smul, one_mul]

/-- The Pauli error channel of `E`: the error `e` occurs with probability `p e`, with Kraus
operator `√(p e) X(eₓ) Z(e_z)`. -/
def pauliErrorSet (E : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (p : E → ℝ≥0)
    (hp : ∑ e, p e = 1) : ErrorSet (2 ^ n) E.card where
  errors i := ((NNReal.sqrt (p (E.equivFin.symm i)) : ℝ) : ℂ) • pauliOp (E.equivFin.symm i : _)
  tp := by
    simp only [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pauliOp_conjTranspose_mul_self]
    rw [Equiv.sum_comp E.equivFin.symm
      (fun e => (((NNReal.sqrt (p e) : ℝ) : ℂ) * ((NNReal.sqrt (p e) : ℝ) : ℂ)) •
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)), ← Finset.sum_smul]
    have h : ∑ e : E, ((NNReal.sqrt (p e) : ℝ) : ℂ) * ((NNReal.sqrt (p e) : ℝ) : ℂ) = 1 := by
      have h1 : ∀ e : E, ((NNReal.sqrt (p e) : ℝ) : ℂ) * ((NNReal.sqrt (p e) : ℝ) : ℂ)
          = ((p e : ℝ) : ℂ) := fun e => by
        rw [← Complex.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]
      simp_rw [h1]
      exact_mod_cast hp
    rw [h, one_smul]

/-- A sign `x = -x` forces `x = 0` in a complex vector space of matrices. -/
theorem eq_zero_of_eq_neg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (h : M = -M) : M = 0 := by
  have h2 : (2 : ℂ) • M = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel M
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- If an operator `U` fixing the code space conjugates `M` to `-M`, the code projector
compresses `M` to zero. -/
theorem codeProj_sandwich_eq_zero (C : CSSCode n) {U M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hPU : C.codeProj * U = C.codeProj) (hUP : U * C.codeProj = C.codeProj)
    (h : U * M * U = -M) : C.codeProj * M * C.codeProj = 0 := by
  apply eq_zero_of_eq_neg
  calc C.codeProj * M * C.codeProj = C.codeProj * U * M * (U * C.codeProj) := by rw [hPU, hUP]
    _ = C.codeProj * (U * M * U) * C.codeProj := by simp only [mul_assoc]
    _ = -(C.codeProj * M * C.codeProj) := by rw [h, Matrix.mul_neg, Matrix.neg_mul]

/-- **Compression of a Pauli operator.** If the `X` part `u` is a stabilizer whenever it commutes
with the `Z`-type stabilizers, and the `Z` part `w` likewise, then `P X(u) Z(w) P` is a multiple
of `P`: zero when a part anticommutes with a stabilizer, `P` when both parts are stabilizers. -/
theorem codeProj_sandwich (C : CSSCode n) {u w : Fin n → ZMod 2}
    (hu : (∀ b ∈ C.Z, u ⬝ᵥ b = 0) → u ∈ C.X) (hw : (∀ a ∈ C.X, w ⬝ᵥ a = 0) → w ∈ C.Z) :
    ∃ c : ℂ, C.codeProj * (xOp u * zOp w) * C.codeProj = c • C.codeProj := by
  by_cases hZ : ∀ b ∈ C.Z, u ⬝ᵥ b = 0
  · by_cases hX : ∀ a ∈ C.X, w ⬝ᵥ a = 0
    · refine ⟨1, ?_⟩
      rw [one_smul, mul_assoc, mul_assoc, C.zOp_mul_codeProj (hw hX), ← mul_assoc,
        C.codeProj_mul_xOp (hu hZ), C.codeProj_mul_self]
    · push Not at hX
      obtain ⟨a, ha, hwa⟩ := hX
      have hwa1 : a ⬝ᵥ w = 1 := by
        rw [dotProduct_comm]
        exact (zmod2_cases _).resolve_left hwa
      refine ⟨0, ?_⟩
      rw [zero_smul]
      refine C.codeProj_sandwich_eq_zero (C.codeProj_mul_xOp ha) (C.xOp_mul_codeProj ha) ?_
      rw [← mul_assoc, (commute_xOp a u).eq, mul_assoc (xOp u), mul_assoc (xOp u),
        mul_assoc (xOp a) (zOp w), zOp_mul_xOp, hwa1, mul_smul_comm, ← mul_assoc (xOp a),
        xOp_mul_self, one_mul, mul_smul_comm, val_one_two, pow_one, neg_one_smul]
  · push Not at hZ
    obtain ⟨b, hb, hub⟩ := hZ
    have hub1 : u ⬝ᵥ b = 1 := (zmod2_cases _).resolve_left hub
    refine ⟨0, ?_⟩
    rw [zero_smul]
    refine C.codeProj_sandwich_eq_zero (C.codeProj_mul_zOp hb) (C.zOp_mul_codeProj hb) ?_
    rw [← mul_assoc, zOp_mul_xOp, hub1, smul_mul_assoc, smul_mul_assoc, mul_assoc (xOp u),
      mul_assoc (xOp u), (commute_zOp b w).eq, mul_assoc (zOp w), zOp_mul_self, mul_one,
      val_one_two, pow_one, neg_one_smul]

/-- **Knill–Laflamme for CSS codes.** A set of Pauli errors that satisfies Gottesman's condition
satisfies the Knill–Laflamme condition, for every distance label `d` and every probability
vector `p` on the errors. -/
theorem knillLaflamme_of_correctable (C : CSSCode n)
    {E : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hE : C.Correctable E) (d : ℕ)
    (p : E → ℝ≥0) (hp : ∑ e, p e = 1) :
    ∃ α, KnillLaflamme (C.toQuantumCode d) (pauliErrorSet E p hp) α := by
  have key : ∀ e ∈ E, ∀ e' ∈ E, ∃ c : ℂ,
      C.codeProj * (pauliOp e)ᴴ * pauliOp e' * C.codeProj = c • C.codeProj := by
    intro e he e' he'
    obtain ⟨c, hc⟩ := C.codeProj_sandwich (hE e he e' he').1 (hE e he e' he').2
    refine ⟨(-1 : ℂ) ^ ((e.1 + e'.1) ⬝ᵥ e.2).val * c, ?_⟩
    rw [mul_assoc C.codeProj, pauliOp_conjTranspose_mul, mul_smul_comm, smul_mul_assoc, hc,
      smul_smul]
  choose! c hc using key
  let s : Fin E.card → ℂ := fun i => ((NNReal.sqrt (p (E.equivFin.symm i)) : ℝ) : ℂ)
  have main : ∀ i j, C.codeProj * (s i • pauliOp (E.equivFin.symm i : _))ᴴ
      * (s j • pauliOp (E.equivFin.symm j : _)) * C.codeProj
      = (s i * s j * c (E.equivFin.symm i) (E.equivFin.symm j)) • C.codeProj := by
    intro i j
    have hs : ∀ k, star (s k) = s k := fun k => Complex.conj_ofReal _
    rw [conjTranspose_smul, hs]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [hc _ (E.equivFin.symm i).prop _ (E.equivFin.symm j).prop, smul_smul, smul_smul,
      mul_comm (s j) (s i)]
  exact ⟨_, main⟩

/-- **Recovery for CSS codes.** The Pauli error channel of a correctable set of errors has a
completely positive trace-preserving recovery channel on the code space. -/
theorem isCorrectableBy_of_correctable (C : CSSCode n)
    {E : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))} (hE : C.Correctable E) (d : ℕ)
    (p : E → ℝ≥0) (hp : ∑ e, p e = 1) :
    IsCorrectableBy (C.toQuantumCode d) (pauliErrorSet E p hp) :=
  (knill_laflamme_iff_correctable _ _).mp (C.knillLaflamme_of_correctable hE d p hp)

/-! ## Single-qubit errors, weight and logical operators -/

/-- The Pauli errors of weight at most one: `I` and `X`, `Z`, `Y = XZ` (up to phase) on each
qubit. -/
def singleErrors (n : ℕ) : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
  insert (0, 0) ((Finset.univ.image fun i => (Pi.single i 1, 0)) ∪
    (Finset.univ.image fun i => (0, Pi.single i 1)) ∪
    (Finset.univ.image fun i => (Pi.single i 1, Pi.single i 1)))

/-- The weight of the Pauli operator `X(a) Z(b)`: the number of qubits where it is not the
identity. -/
def weight (a b : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => a i ≠ 0 ∨ b i ≠ 0).card

/-- `X(a) Z(b)` is a logical operator of the code: it commutes with every stabilizer and is not
itself a stabilizer. -/
def IsLogical (C : CSSCode n) (a b : Fin n → ZMod 2) : Prop :=
  (∀ z ∈ C.Z, a ⬝ᵥ z = 0) ∧ (∀ x ∈ C.X, b ⬝ᵥ x = 0) ∧ ¬(a ∈ C.X ∧ b ∈ C.Z)

end CatCrypt.Quantum.CSSCode
