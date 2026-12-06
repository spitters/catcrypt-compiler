/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.GottesmanKnill
public import CatCrypt.Quantum.QuantumErrorCorrection
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness

/-!
# CSS codes

A Calderbank–Shor–Steane code on `n` qubits is a pair of subspaces `X` and `Z` of `(ZMod 2)ⁿ`
that are orthogonal for the dot product: the supports of its `X`-type and of its `Z`-type
stabilizers. The Pauli operators `X(a) = ∏ᵢ Xᵢ^{aᵢ}` and `Z(b) = ∏ᵢ Zᵢ^{bᵢ}` are Hermitian
involutions with `Z(b) X(a) = (-1)^{a·b} X(a) Z(b)`, and `tr (X(a) Z(b))` vanishes unless
`a = b = 0`. The code projector is the product of the averages of `X(a)` over `X` and of `Z(b)`
over `Z`; it is a Hermitian projector of trace `2^{n - dim X - dim Z}`, the dimension of the
code space.

## Main definitions

* `CSSCode n` — a CSS code on `n` qubits.
* `CSSCode.ofSpan` — the CSS code spanned by two orthogonal families of check vectors.
* `CSSCode.xOp`, `CSSCode.zOp` — the Pauli operators of a vector of `(ZMod 2)ⁿ`.
* `CSSCode.projX`, `CSSCode.projZ`, `CSSCode.codeProj` — the stabilizer averages and the code
  projector.
* `CSSCode.toQuantumCode` — the code as a `QuantumCode`.

## Main results

* `CSSCode.zOp_mul_xOp` — `Z(b) X(a) = (-1)^{a·b} X(a) Z(b)`.
* `CSSCode.trace_xOp_mul_zOp` — `tr (X(a) Z(b)) = 2ⁿ` if `a = b = 0`, and `0` otherwise.
* `CSSCode.xOp_mul_codeProj`, `CSSCode.zOp_mul_codeProj` — stabilizers fix the code space.
* `CSSCode.codeProj_mul_self`, `CSSCode.codeProj_conjTranspose` — the code projector is a
  Hermitian projector.
* `CSSCode.finrank_X_add_finrank_Z_le` — `dim X + dim Z ≤ n`.
* `CSSCode.trace_codeProj` — `tr P = 2^{n - dim X - dim Z}`.

## References

* A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*, PRA 54, 1996.
* A. M. Steane, *Error correcting codes in quantum theory*, PRL 77, 1996.
* D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, Caltech, 1997.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix Module Classical
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.GottesmanKnill
open CatCrypt.Quantum.QuantumErrorCorrection (QuantumCode)

noncomputable section

namespace CatCrypt.Quantum

/-- A CSS code on `n` qubits: the supports `X` of its `X`-type stabilizers and `Z` of its
`Z`-type stabilizers, two subspaces of `(ZMod 2)ⁿ` orthogonal for the dot product. -/
structure CSSCode (n : ℕ) where
  /-- The supports of the `X`-type stabilizers. -/
  X : Submodule (ZMod 2) (Fin n → ZMod 2)
  /-- The supports of the `Z`-type stabilizers. -/
  Z : Submodule (ZMod 2) (Fin n → ZMod 2)
  /-- Every `X`-type stabilizer commutes with every `Z`-type stabilizer. -/
  orth : ∀ a ∈ X, ∀ b ∈ Z, a ⬝ᵥ b = 0

namespace CSSCode

variable {n : ℕ}

/-! ## Vectors over `ZMod 2` -/

/-- Every vector of `(ZMod 2)ⁿ` is its own negative. -/
theorem add_self_vec (a : Fin n → ZMod 2) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

/-- Additive induction on `(ZMod 2)ⁿ`: a property of vectors that holds at `0` and at each
unit vector and is closed under addition holds everywhere. -/
theorem vec_induction {P : (Fin n → ZMod 2) → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hs : ∀ i, P (Pi.single i 1))
    (a : Fin n → ZMod 2) : P a := by
  rw [← Finset.univ_sum_single a]
  refine Finset.sum_induction _ P hadd h0 fun i _ => ?_
  rcases zmod2_cases (a i) with h | h <;> rw [h]
  · simpa using h0
  · exact hs i

/-- The CSS code spanned by two families of check vectors, every `X`-check orthogonal to every
`Z`-check. -/
def ofSpan {ι κ : Type*} (hx : ι → Fin n → ZMod 2) (hz : κ → Fin n → ZMod 2)
    (h : ∀ i j, hx i ⬝ᵥ hz j = 0) : CSSCode n where
  X := Submodule.span (ZMod 2) (Set.range hx)
  Z := Submodule.span (ZMod 2) (Set.range hz)
  orth a ha b hb := by
    induction ha using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact h i j
      | zero => exact dotProduct_zero _
      | add y z _ _ hy hz' => rw [dotProduct_add, hy, hz', add_zero]
      | smul c y _ hy => rw [dotProduct_smul, hy, smul_zero]
    | zero => exact zero_dotProduct _
    | add x y _ _ hx' hy => rw [add_dotProduct, hx', hy, add_zero]
    | smul c x _ hx' => rw [smul_dotProduct, hx', smul_zero]

/-! ## Pauli operators of vectors -/

/-- The `X`-type Pauli operator `∏ᵢ Xᵢ^{aᵢ}`. -/
def xOp (a : Fin n → ZMod 2) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := pw Xq a

/-- The `Z`-type Pauli operator `∏ᵢ Zᵢ^{bᵢ}`. -/
def zOp (b : Fin n → ZMod 2) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := pw Zq b

theorem xOp_zero : xOp (0 : Fin n → ZMod 2) = 1 := by simp [xOp, pw]

theorem zOp_zero : zOp (0 : Fin n → ZMod 2) = 1 := by simp [zOp, pw]

theorem xOp_add (a b : Fin n → ZMod 2) : xOp (a + b) = xOp a * xOp b :=
  pw_add commute_Xq Xq_mul_self a b

theorem zOp_add (a b : Fin n → ZMod 2) : zOp (a + b) = zOp a * zOp b :=
  pw_add commute_Zq Zq_mul_self a b

theorem xOp_single (i : Fin n) : xOp (Pi.single i 1) = Xq i := by
  rw [xOp, pw_single]
  exact pow_one _

theorem zOp_single (i : Fin n) : zOp (Pi.single i 1) = Zq i := by
  rw [zOp, pw_single]
  exact pow_one _

theorem xOp_mul_self (a : Fin n → ZMod 2) : xOp a * xOp a = 1 := by
  rw [← xOp_add, add_self_vec, xOp_zero]

theorem zOp_mul_self (b : Fin n → ZMod 2) : zOp b * zOp b = 1 := by
  rw [← zOp_add, add_self_vec, zOp_zero]

theorem commute_xOp (a b : Fin n → ZMod 2) : Commute (xOp a) (xOp b) := by
  rw [Commute, SemiconjBy, ← xOp_add, ← xOp_add, add_comm]

theorem commute_zOp (a b : Fin n → ZMod 2) : Commute (zOp a) (zOp b) := by
  rw [Commute, SemiconjBy, ← zOp_add, ← zOp_add, add_comm]

/-- A product over a commuting family of Hermitian matrices is Hermitian. -/
theorem pw_conjTranspose {E : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hc : ∀ i j, Commute (E i) (E j)) (hh : ∀ i, (E i)ᴴ = E i) (x : Fin n → ZMod 2) :
    (pw E x)ᴴ = pw E x := by
  unfold pw
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih =>
    have hcomm : Commute (l.map fun i => E i ^ (x i).val).prod (E i ^ (x i).val) :=
      Commute.list_prod_left _ _ fun z hz => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
        exact (hc j i).pow_pow _ _
    rw [List.map_cons, List.prod_cons, conjTranspose_mul, ih, conjTranspose_pow, hh]
    exact hcomm.eq

theorem xOp_conjTranspose (a : Fin n → ZMod 2) : (xOp a)ᴴ = xOp a :=
  pw_conjTranspose commute_Xq (fun i => by
    rw [GateUnitarity.embedGate1_conjTranspose, Programs.Qubit.pauliX_hermitian]) a

theorem zOp_conjTranspose (b : Fin n → ZMod 2) : (zOp b)ᴴ = zOp b :=
  pw_conjTranspose commute_Zq (fun i => by
    rw [GateUnitarity.embedGate1_conjTranspose, Programs.Qubit.pauliZ_hermitian]) b

/-! ## Commutation and trace -/

theorem val_one_two : ZMod.val (1 : ZMod 2) = 1 := rfl

/-- The sign `(-1)^u` of a bit. -/
theorem neg_one_pow_val_add (u v : ZMod 2) :
    (-1 : ℂ) ^ (u + v).val = (-1 : ℂ) ^ u.val * (-1 : ℂ) ^ v.val :=
  pow_val_add (by norm_num) u v

/-- `Z(b) Xⱼ = (-1)^{b j} Xⱼ Z(b)`. -/
theorem zOp_mul_Xq (j : Fin n) (b : Fin n → ZMod 2) :
    zOp b * Xq j = (-1 : ℂ) ^ (b j).val • (Xq j * zOp b) := by
  induction b using vec_induction with
  | h0 => simp [zOp_zero]
  | hadd b b' hb hb' =>
    rw [zOp_add, mul_assoc, hb', mul_smul_comm, ← mul_assoc, hb, smul_mul_assoc, smul_smul,
      Pi.add_apply, neg_one_pow_val_add, mul_assoc, mul_comm ((-1 : ℂ) ^ (b' j).val)]
  | hs i =>
    rw [zOp_single]
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same, embedGate1_mul, embedGate1_mul, pauliZ_mul_pauliX, embedGate1_smul,
        val_one_two, pow_one]
    · rw [Pi.single_eq_of_ne hij, ZMod.val_zero, pow_zero, one_smul]
      exact (commute_embedGate1 (Or.inl (Ne.symm hij))).eq

/-- **Commutation of Pauli operators.** `Z(b) X(a) = (-1)^{a·b} X(a) Z(b)`. -/
theorem zOp_mul_xOp (a b : Fin n → ZMod 2) :
    zOp b * xOp a = (-1 : ℂ) ^ (a ⬝ᵥ b).val • (xOp a * zOp b) := by
  induction a using vec_induction with
  | h0 => simp [xOp_zero]
  | hadd a a' ha ha' =>
    rw [xOp_add, ← mul_assoc, ha, smul_mul_assoc, mul_assoc, ha', mul_smul_comm, smul_smul,
      add_dotProduct, neg_one_pow_val_add, mul_assoc]
  | hs j =>
    rw [xOp_single, zOp_mul_Xq, single_dotProduct, one_mul]

/-- `X(a)` and `Z(b)` commute when `a · b = 0`. -/
theorem zOp_mul_xOp_of_dotProduct_eq_zero {a b : Fin n → ZMod 2} (h : a ⬝ᵥ b = 0) :
    zOp b * xOp a = xOp a * zOp b := by
  rw [zOp_mul_xOp, h, ZMod.val_zero, pow_zero, one_smul]

/-- A matrix that an involution conjugates to its negative has trace zero. -/
theorem trace_eq_zero_of_conj_eq_neg {d : ℕ} {M U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U * U = 1) (h : U * M * U = -M) : M.trace = 0 := by
  have h1 : (U * M * U).trace = M.trace := by
    rw [mul_assoc, trace_mul_comm, mul_assoc, hU, mul_one]
  rw [h, trace_neg] at h1
  have h2 : (2 : ℂ) * M.trace = 0 := by linear_combination -h1
  simpa using h2

/-- **Trace of Pauli operators.** `tr (X(a) Z(b)) = 2ⁿ` if `a = b = 0`, and `0` otherwise. -/
theorem trace_xOp_mul_zOp (a b : Fin n → ZMod 2) :
    (xOp a * zOp b).trace = if a = 0 ∧ b = 0 then (2 ^ n : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [xOp_zero, zOp_zero, Matrix.trace_one]
  · rw [not_and_or] at h
    rcases h with ha | hb
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      have hi1 : a i = 1 := (zmod2_cases (a i)).resolve_left hi
      refine trace_eq_zero_of_conj_eq_neg (U := zOp (Pi.single i 1)) (zOp_mul_self _) ?_
      rw [← mul_assoc, zOp_mul_xOp, dotProduct_single, hi1, mul_one, smul_mul_assoc,
        smul_mul_assoc, mul_assoc (xOp a), mul_assoc (xOp a), (commute_zOp _ b).eq, mul_assoc,
        zOp_mul_self, mul_one, val_one_two, pow_one, neg_one_smul]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      have hi1 : b i = 1 := (zmod2_cases (b i)).resolve_left hi
      refine trace_eq_zero_of_conj_eq_neg (U := xOp (Pi.single i 1)) (xOp_mul_self _) ?_
      rw [← mul_assoc, ← (commute_xOp a _).eq, mul_assoc _ (zOp b), zOp_mul_xOp,
        single_dotProduct, hi1, one_mul, mul_smul_comm, mul_assoc (xOp a),
        ← mul_assoc (xOp (Pi.single i 1)), xOp_mul_self, one_mul, val_one_two, pow_one,
        neg_one_smul]

/-! ## The code projector -/

variable (C : CSSCode n)

/-- The average of the `X`-type stabilizers, `|X|⁻¹ ∑_{a ∈ X} X(a)`. -/
def projX : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (Fintype.card C.X : ℂ)⁻¹ • ∑ a : C.X, xOp (a : Fin n → ZMod 2)

/-- The average of the `Z`-type stabilizers, `|Z|⁻¹ ∑_{b ∈ Z} Z(b)`. -/
def projZ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (Fintype.card C.Z : ℂ)⁻¹ • ∑ b : C.Z, zOp (b : Fin n → ZMod 2)

/-- The code projector, the product of the two stabilizer averages. -/
def codeProj : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := C.projX * C.projZ

theorem card_X_ne_zero : (Fintype.card C.X : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem card_Z_ne_zero : (Fintype.card C.Z : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem xOp_mul_sum {a : Fin n → ZMod 2} (ha : a ∈ C.X) :
    xOp a * ∑ a' : C.X, xOp (a' : Fin n → ZMod 2) = ∑ a' : C.X, xOp (a' : Fin n → ZMod 2) := by
  rw [Finset.mul_sum]
  simp_rw [← xOp_add]
  exact Fintype.sum_equiv (Equiv.addLeft ⟨a, ha⟩) _ _ fun _ => rfl

theorem sum_mul_xOp {a : Fin n → ZMod 2} (ha : a ∈ C.X) :
    (∑ a' : C.X, xOp (a' : Fin n → ZMod 2)) * xOp a = ∑ a' : C.X, xOp (a' : Fin n → ZMod 2) := by
  rw [Finset.sum_mul]
  simp_rw [← xOp_add]
  exact Fintype.sum_equiv (Equiv.addRight ⟨a, ha⟩) _ _ fun _ => rfl

theorem zOp_mul_sum {b : Fin n → ZMod 2} (hb : b ∈ C.Z) :
    zOp b * ∑ b' : C.Z, zOp (b' : Fin n → ZMod 2) = ∑ b' : C.Z, zOp (b' : Fin n → ZMod 2) := by
  rw [Finset.mul_sum]
  simp_rw [← zOp_add]
  exact Fintype.sum_equiv (Equiv.addLeft ⟨b, hb⟩) _ _ fun _ => rfl

theorem sum_mul_zOp {b : Fin n → ZMod 2} (hb : b ∈ C.Z) :
    (∑ b' : C.Z, zOp (b' : Fin n → ZMod 2)) * zOp b = ∑ b' : C.Z, zOp (b' : Fin n → ZMod 2) := by
  rw [Finset.sum_mul]
  simp_rw [← zOp_add]
  exact Fintype.sum_equiv (Equiv.addRight ⟨b, hb⟩) _ _ fun _ => rfl

theorem xOp_mul_projX {a : Fin n → ZMod 2} (ha : a ∈ C.X) : xOp a * C.projX = C.projX := by
  rw [projX, mul_smul_comm, C.xOp_mul_sum ha]

theorem projX_mul_xOp {a : Fin n → ZMod 2} (ha : a ∈ C.X) : C.projX * xOp a = C.projX := by
  rw [projX, smul_mul_assoc, C.sum_mul_xOp ha]

theorem zOp_mul_projZ {b : Fin n → ZMod 2} (hb : b ∈ C.Z) : zOp b * C.projZ = C.projZ := by
  rw [projZ, mul_smul_comm, C.zOp_mul_sum hb]

theorem projZ_mul_zOp {b : Fin n → ZMod 2} (hb : b ∈ C.Z) : C.projZ * zOp b = C.projZ := by
  rw [projZ, smul_mul_assoc, C.sum_mul_zOp hb]

theorem projX_mul_self : C.projX * C.projX = C.projX := by
  have hS : (∑ a : C.X, xOp (a : Fin n → ZMod 2)) * ∑ a : C.X, xOp (a : Fin n → ZMod 2)
      = (Fintype.card C.X : ℂ) • ∑ a : C.X, xOp (a : Fin n → ZMod 2) := by
    rw [Finset.sum_mul]
    simp_rw [C.xOp_mul_sum (Subtype.prop _)]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [projX, smul_mul_smul_comm, hS, smul_smul, mul_assoc, inv_mul_cancel₀ C.card_X_ne_zero,
    mul_one]

theorem projZ_mul_self : C.projZ * C.projZ = C.projZ := by
  have hS : (∑ b : C.Z, zOp (b : Fin n → ZMod 2)) * ∑ b : C.Z, zOp (b : Fin n → ZMod 2)
      = (Fintype.card C.Z : ℂ) • ∑ b : C.Z, zOp (b : Fin n → ZMod 2) := by
    rw [Finset.sum_mul]
    simp_rw [C.zOp_mul_sum (Subtype.prop _)]
    rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [projZ, smul_mul_smul_comm, hS, smul_smul, mul_assoc, inv_mul_cancel₀ C.card_Z_ne_zero,
    mul_one]

theorem projX_conjTranspose : C.projXᴴ = C.projX := by
  rw [projX, conjTranspose_smul, conjTranspose_sum]
  simp_rw [xOp_conjTranspose]
  congr 1
  simp

theorem projZ_conjTranspose : C.projZᴴ = C.projZ := by
  rw [projZ, conjTranspose_smul, conjTranspose_sum]
  simp_rw [zOp_conjTranspose]
  congr 1
  simp

/-- `Z(b)` commutes with the `X`-type stabilizers for `b ∈ Z`. -/
theorem zOp_mul_projX {b : Fin n → ZMod 2} (hb : b ∈ C.Z) : zOp b * C.projX = C.projX * zOp b := by
  rw [projX, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  exact zOp_mul_xOp_of_dotProduct_eq_zero (C.orth _ a.prop _ hb)

/-- `X(a)` commutes with the `Z`-type stabilizers for `a ∈ X`. -/
theorem xOp_mul_projZ {a : Fin n → ZMod 2} (ha : a ∈ C.X) : xOp a * C.projZ = C.projZ * xOp a := by
  rw [projZ, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  exact (zOp_mul_xOp_of_dotProduct_eq_zero (C.orth _ ha _ b.prop)).symm

/-- The two stabilizer averages commute. -/
theorem projZ_mul_projX : C.projZ * C.projX = C.projX * C.projZ := by
  rw [projZ, smul_mul_assoc, Finset.sum_mul]
  simp_rw [C.zOp_mul_projX (Subtype.prop _)]
  rw [← Finset.mul_sum, ← mul_smul_comm]

/-- The code projector is idempotent. -/
theorem codeProj_mul_self : C.codeProj * C.codeProj = C.codeProj := by
  rw [codeProj, mul_assoc, ← mul_assoc C.projZ, C.projZ_mul_projX, mul_assoc, C.projZ_mul_self,
    ← mul_assoc, C.projX_mul_self]

/-- The code projector is Hermitian. -/
theorem codeProj_conjTranspose : C.codeProjᴴ = C.codeProj := by
  rw [codeProj, conjTranspose_mul, C.projX_conjTranspose, C.projZ_conjTranspose,
    C.projZ_mul_projX]

/-- The code projector is the product of the averages in either order. -/
theorem codeProj_eq_projZ_mul_projX : C.codeProj = C.projZ * C.projX :=
  C.projZ_mul_projX.symm

/-- **Stabilizers fix the code space.** `X(a) P = P` for `a ∈ X`. -/
theorem xOp_mul_codeProj {a : Fin n → ZMod 2} (ha : a ∈ C.X) : xOp a * C.codeProj = C.codeProj := by
  rw [codeProj, ← mul_assoc, C.xOp_mul_projX ha]

/-- `P X(a) = P` for `a ∈ X`. -/
theorem codeProj_mul_xOp {a : Fin n → ZMod 2} (ha : a ∈ C.X) : C.codeProj * xOp a = C.codeProj := by
  rw [codeProj_eq_projZ_mul_projX, mul_assoc, C.projX_mul_xOp ha]

/-- **Stabilizers fix the code space.** `Z(b) P = P` for `b ∈ Z`. -/
theorem zOp_mul_codeProj {b : Fin n → ZMod 2} (hb : b ∈ C.Z) : zOp b * C.codeProj = C.codeProj := by
  rw [codeProj_eq_projZ_mul_projX, ← mul_assoc, C.zOp_mul_projZ hb]

/-- `P Z(b) = P` for `b ∈ Z`. -/
theorem codeProj_mul_zOp {b : Fin n → ZMod 2} (hb : b ∈ C.Z) : C.codeProj * zOp b = C.codeProj := by
  rw [codeProj, mul_assoc, C.projZ_mul_zOp hb]

/-! ## Dimension of the code space -/

/-- The dot product with a vector, as a linear form. -/
def dotForm (v : Fin n → ZMod 2) : Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun w := v ⬝ᵥ w
  map_add' := dotProduct_add v
  map_smul' c w := dotProduct_smul c v w

/-- The dot product as a linear map into the dual space. -/
def dotMap : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin n → ZMod 2) where
  toFun := dotForm
  map_add' u v := LinearMap.ext fun w => add_dotProduct u v w
  map_smul' c v := LinearMap.ext fun w => smul_dotProduct c v w

theorem dotMap_injective : Function.Injective (dotMap (n := n)) := by
  intro u v h
  funext i
  have h1 : u ⬝ᵥ Pi.single i 1 = v ⬝ᵥ Pi.single i 1 := LinearMap.congr_fun h (Pi.single i 1)
  simpa [dotProduct_single] using h1

/-- **Dimension count.** `dim X + dim Z ≤ n`: the dot product embeds `X` into the annihilator
of `Z`. -/
theorem finrank_X_add_finrank_Z_le :
    finrank (ZMod 2) C.X + finrank (ZMod 2) C.Z ≤ n := by
  have hle : C.X.map dotMap ≤ C.Z.dualAnnihilator := by
    rintro _ ⟨a, ha, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun b hb => C.orth a ha b hb
  have h1 : finrank (ZMod 2) C.X = finrank (ZMod 2) (C.X.map dotMap) :=
    (Submodule.equivMapOfInjective _ dotMap_injective C.X).finrank_eq
  have h2 := Submodule.finrank_mono hle
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq C.Z
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h3
  omega

theorem card_X_eq : (Fintype.card C.X : ℂ) = 2 ^ finrank (ZMod 2) C.X := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  push_cast
  rfl

theorem card_Z_eq : (Fintype.card C.Z : ℂ) = 2 ^ finrank (ZMod 2) C.Z := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  push_cast
  rfl

/-- **Trace of the code projector.** `tr P = 2^{n - dim X - dim Z}`, the dimension of the code
space. -/
theorem trace_codeProj :
    C.codeProj.trace = 2 ^ (n - finrank (ZMod 2) C.X - finrank (ZMod 2) C.Z) := by
  have hsum : (∑ a : C.X, ∑ b : C.Z,
      (xOp (a : Fin n → ZMod 2) * zOp (b : Fin n → ZMod 2)).trace) = 2 ^ n := by
    simp_rw [trace_xOp_mul_zOp, ZeroMemClass.coe_eq_zero, ite_and]
    simp
  have htr : C.codeProj.trace
      = ((Fintype.card C.X : ℂ)⁻¹ * (Fintype.card C.Z : ℂ)⁻¹) * 2 ^ n := by
    rw [codeProj, projX, projZ, smul_mul_smul_comm, trace_smul, Finset.sum_mul_sum, trace_sum,
      smul_eq_mul]
    simp_rw [trace_sum]
    rw [hsum]
  have hle := C.finrank_X_add_finrank_Z_le
  rw [htr, card_X_eq, card_Z_eq]
  have hn : (2 : ℂ) ^ n = 2 ^ (n - finrank (ZMod 2) C.X - finrank (ZMod 2) C.Z)
      * 2 ^ finrank (ZMod 2) C.X * 2 ^ finrank (ZMod 2) C.Z := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  rw [hn]
  field_simp

/-- The CSS code as a `QuantumCode` of distance `d`: the code projector on `n` qubits encoding
`n - dim X - dim Z` logical qubits. -/
def toQuantumCode (d : ℕ) : QuantumCode where
  n := n
  k := n - finrank (ZMod 2) C.X - finrank (ZMod 2) C.Z
  distance := d
  codeProj := C.codeProj
  proj_self_adj := C.codeProj_conjTranspose
  proj_idempotent := C.codeProj_mul_self
  proj_rank := by rw [C.trace_codeProj]; push_cast; rfl

end CSSCode

end CatCrypt.Quantum
