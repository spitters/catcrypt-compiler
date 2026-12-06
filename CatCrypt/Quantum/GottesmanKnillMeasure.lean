/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.GottesmanKnill
public import CatCrypt.Quantum.TwoLevelGates

/-!
# Gottesman–Knill: measurement outcomes of Clifford circuits

For a circuit `C` of `H`, `S` and `CNOT` gates with matrix `U`, the probability of outcome `0`
when qubit `i` of `U |0…0⟩` is measured in the computational basis is
`⟨0…0| U† |0⟩⟨0|_i U |0…0⟩ = (1 + ⟨0…0| U† Z_i U |0…0⟩) / 2`. The operator `U† Z_i U` is the
signed Pauli string `Q` obtained from `Z_i` by the tableau update along the inverse circuit
(`H` and `CNOT` are their own inverses and `S† = S³`), by `GottesmanKnill.gottesman_knill`.
The diagonal entry `⟨0…0| Q |0…0⟩` is `0` when `Q` has an `X` or `Y` factor (a `Z_j`
anticommutes with `Q` and fixes `|0…0⟩`) and its sign `±1` when `Q` is a signed product of
`Z`s. The outcome probability is therefore `1/2` in the first case and `(1 ± 1)/2` in the
second; in every case it is `0`, `1/2` or `1`.

## Main definitions

* `invCircuit C` — the inverse circuit, `S` replaced by `S S S`.
* `zStr i` — the Pauli string `Z_i`.
* `measPauli C i` — the signed Pauli string `U† Z_i U` computed by the tableau update.
* `prob0 C i` — the probability of outcome `0` on qubit `i` of `U |0…0⟩`.

## Main results

* `listMatrix_invCircuit` — the inverse circuit realises `U†`.
* `measPauli_mat` — `(measPauli C i).mat = U† Z_i U`.
* `mat_apply_zero` — `⟨0…0| P |0…0⟩` is `iᵏ` if `P = iᵏ Z(z)` and `0` if `P` has an `X` part.
* `measPauli_sign` — the sign of a measured Pauli string without `X` part is `±1`.
* `prob0_eq` — **the outcome probability**: `1/2` if `measPauli C i` has an `X` part, and
  `(1 + sign)/2` otherwise.
* `prob0_mem` — the outcome probability is `0`, `1/2` or `1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.GottesmanKnill
open CatCrypt.Quantum.TwoLevelGates
open CatCrypt.Quantum.Optimization.DisjointCommute (embedGate1_apply gbit pos Match)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons listMatrix_append)

noncomputable section

namespace CatCrypt.Quantum.GottesmanKnillMeasure

variable {n : ℕ}

/-! ## The inverse circuit -/

/-- The inverse of one gate: `S† = S S S`, the others are their own inverses. -/
def invGate : Gate n → List (Gate n)
  | .S q => [.S q, .S q, .S q]
  | g => [g]

/-- The inverse circuit. -/
def invCircuit : List (Gate n) → List (Gate n)
  | [] => []
  | g :: C => invCircuit C ++ invGate g

theorem phaseS_pow_four : phaseS * (phaseS * (phaseS * phaseS)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseS, Matrix.mul_apply, Fin.sum_univ_two]

theorem listMatrix_invGate {g : Gate n} (hg : IsHSC g) :
    listMatrix (invGate g) = (gateEmbedding g)ᴴ := by
  cases g with
  | H q =>
    simp only [invGate, listMatrix_cons, listMatrix_nil, one_mul]
    exact (conjTranspose_gateEmbedding_eq _ (Hq_mul_self q)).symm
  | S q =>
    simp only [invGate, listMatrix_cons, listMatrix_nil, one_mul]
    refine (conjTranspose_gateEmbedding_eq _ ?_).symm
    change embedGate1 n q phaseS * (embedGate1 n q phaseS * embedGate1 n q phaseS *
      embedGate1 n q phaseS) = 1
    rw [embedGate1_mul, embedGate1_mul, embedGate1_mul, mul_assoc, phaseS_pow_four,
      embedGate1_one]
  | CNOT c t =>
    simp only [invGate, listMatrix_cons, listMatrix_nil, one_mul]
    refine (conjTranspose_gateEmbedding_eq _ ?_).symm
    rw [gateEmbedding_CNOT hg]
    exact cnot_mul_self hg
  | _ => exact hg.elim

theorem isHSC_invGate {g : Gate n} (hg : IsHSC g) : ∀ g' ∈ invGate g, IsHSC g' := by
  cases g <;> simp_all [invGate, IsHSC]

theorem listMatrix_invCircuit :
    ∀ (C : List (Gate n)), (∀ g ∈ C, IsHSC g) → listMatrix (invCircuit C) = (listMatrix C)ᴴ
  | [], _ => by simp [invCircuit, listMatrix_nil]
  | g :: C, h => by
    rw [invCircuit, listMatrix_append, listMatrix_invGate (h g List.mem_cons_self),
      listMatrix_invCircuit C fun g' hg' => h g' (List.mem_cons_of_mem g hg'), listMatrix_cons,
      conjTranspose_mul]

theorem isHSC_invCircuit :
    ∀ (C : List (Gate n)), (∀ g ∈ C, IsHSC g) → ∀ g ∈ invCircuit C, IsHSC g
  | [], _ => by simp [invCircuit]
  | g :: C, h => by
    intro g' hg'
    rw [invCircuit, List.mem_append] at hg'
    rcases hg' with hg' | hg'
    · exact isHSC_invCircuit C (fun g'' hg'' => h g'' (List.mem_cons_of_mem g hg'')) g' hg'
    · exact isHSC_invGate (h g List.mem_cons_self) g' hg'

theorem listMatrix_conjTranspose_mul : ∀ (C : List (Gate n)),
    (listMatrix C)ᴴ * listMatrix C = 1
  | [] => by simp [listMatrix_nil]
  | g :: C => by
    rw [listMatrix_cons, conjTranspose_mul, mul_assoc, ← mul_assoc (listMatrix C)ᴴ,
      listMatrix_conjTranspose_mul C, one_mul, gateEmbedding_conjTranspose_mul]

/-! ## The measured Pauli string -/

/-- The Pauli string `Z_i`. -/
def zStr (i : Fin n) : PauliStr n := ⟨0, 0, Pi.single i 1⟩

theorem zStr_mat (i : Fin n) : (zStr i).mat = Zq i := by
  simp only [zStr, PauliStr.mat, pw_single]
  simp only [pw]
  simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, List.map_const', List.prod_replicate,
    one_pow, one_smul, one_mul]
  exact pow_one _

/-- The signed Pauli string `U† Z_i U`, by the tableau update along the inverse circuit. -/
def measPauli (C : List (Gate n)) (i : Fin n) : PauliStr n :=
  (zStr i).conjCircuit (invCircuit C)

/-- **Heisenberg picture of the measured observable.** -/
theorem measPauli_mat {C : List (Gate n)} (hC : ∀ g ∈ C, IsHSC g) (i : Fin n) :
    (measPauli C i).mat = (listMatrix C)ᴴ * Zq i * listMatrix C := by
  rw [measPauli, ← gottesman_knill (invCircuit C) (zStr i) (isHSC_invCircuit C hC),
    listMatrix_invCircuit C hC, conjTranspose_conjTranspose, zStr_mat]

/-! ## Diagonal entries at `|0…0⟩` -/

/-- The basis index `|0…0⟩`. -/
def z0 (n : ℕ) : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩

theorem Zq_apply (j : Fin n) (r c : Fin (2 ^ n)) :
    Zq j r c = if r = c then (if bitv j r = true then -1 else 1) else 0 := by
  change embedGate1 n j pauliZ r c = _
  rw [embedGate1_apply]
  by_cases h : r = c
  · subst h
    rw [ite_eq_left (show Match n j r.val r.val from fun _ _ => rfl), ite_eq_left rfl]
    rcases Fin.exists_fin_two.mp ⟨gbit n j r.val, rfl⟩ with h0 | h1
    · have hb : bitv j r = false := by
        have := (gbit_eq_one_iff j r).not.mp (by rw [h0]; decide)
        simpa using this
      rw [h0, hb]; simp [pauliZ]
    · have hb : bitv j r = true := (gbit_eq_one_iff j r).mp h1
      rw [h1, hb]; simp [pauliZ]
  · rw [ite_eq_right h]
    split_ifs with hm
    · have hne : gbit n j r.val ≠ gbit n j c.val := fun hg =>
        h (ext_bitv fun d => by
          by_cases hd : d = j
          · subst hd; exact (gbit_eq_iff d r c).mp hg
          · exact (match_iff j r c).mp hm d hd)
      revert hne
      generalize gbit n j r.val = a
      generalize gbit n j c.val = b
      intro hne
      fin_cases a <;> fin_cases b <;> simp_all [pauliZ]
    · rfl

theorem bitv_z0 (j : Fin n) : bitv j (z0 n) = false := by
  simp [bitv, z0]

theorem Zq_mulVec_z0 (j : Fin n) : Zq j *ᵥ Pi.single (z0 n) 1 = Pi.single (z0 n) 1 := by
  ext k
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Zq_apply]
  by_cases hk : k = z0 n
  · subst hk; simp [bitv_z0]
  · simp [hk]

theorem pwZ_mulVec_z0 (z : Fin n → ZMod 2) :
    pw Zq z *ᵥ Pi.single (z0 n) 1 = Pi.single (z0 n) 1 := by
  have hpow : ∀ (j : Fin n) (k : ℕ), (Zq j) ^ k *ᵥ Pi.single (z0 n) 1 = Pi.single (z0 n) 1 := by
    intro j k
    induction k with
    | zero => rw [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, Zq_mulVec_z0, ih]
  unfold pw
  induction (List.finRange n) with
  | nil => rw [List.map_nil, List.prod_nil, one_mulVec]
  | cons j l ih => rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ih, hpow]

theorem apply_z0_eq_mulVec (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k : Fin (2 ^ n)) :
    M k (z0 n) = (M *ᵥ Pi.single (z0 n) 1) k := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-- `Z_j` anticommutes with `X(x)` when `x j = 1`. -/
theorem Zq_mul_pwX {x : Fin n → ZMod 2} {j : Fin n} (hj : x j = 1) :
    Zq j * pw Xq x = -(pw Xq x * Zq j) := by
  rw [pwX_split x j, hj]
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  rw [h1, pow_one]
  have hc : Commute (Zq j) (pw Xq (Function.update x j 0)) :=
    commute_pw _ fun i hi => commute_embedGate1 (Or.inl (Ne.symm (update_zero_ne hi)))
  have hZX : Zq j * Xq j = -(Xq j * Zq j) := by
    have h := Zq_pow_mul_Xq_pow j 1 1
    have h2 : (2 * (((1 * 1 : ℕ)) : ZMod 4)).val = 2 := rfl
    rw [h1, h2, pow_one, pow_one, Complex.I_sq, neg_one_smul] at h
    exact h
  rw [← mul_assoc, hc.eq, mul_assoc, hZX]
  noncomm_ring

theorem Zq_mul_apply_z0 (j : Fin n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (Zq j * M) (z0 n) (z0 n) = M (z0 n) (z0 n) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z0 n) (fun b _ hb => by simp [Zq_apply, Ne.symm hb])
    (by simp)]
  simp [Zq_apply, bitv_z0]

theorem mul_Zq_apply_z0 (j : Fin n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (M * Zq j) (z0 n) (z0 n) = M (z0 n) (z0 n) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (z0 n) (fun b _ hb => by simp [Zq_apply, hb])
    (by simp)]
  simp [Zq_apply, bitv_z0]

/-- **Diagonal entry at `|0…0⟩`.** `⟨0…0| iᵏ X(x) Z(z) |0…0⟩` is `iᵏ` if `x = 0` and `0`
otherwise. -/
theorem mat_apply_zero (P : PauliStr n) :
    P.mat (z0 n) (z0 n) = if P.x = 0 then Complex.I ^ P.ph.val else 0 := by
  simp only [PauliStr.mat, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hx
  · rw [hx]
    have h0 : pw Xq (0 : Fin n → ZMod 2) = 1 := by simp [pw]
    rw [h0, one_mul, apply_z0_eq_mulVec (pw Zq P.z) (z0 n), pwZ_mulVec_z0, Pi.single_eq_same,
      mul_one]
  · obtain ⟨j, hj⟩ : ∃ j, P.x j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext hc)
    have hj1 : P.x j = 1 := (zmod2_cases (P.x j)).resolve_left hj
    set N := pw Xq P.x * pw Zq P.z with hN
    have hcomm : Commute (Zq j) (pw Zq P.z) := commute_pw _ fun i _ => commute_Zq j i
    have hanti : Zq j * N = -(N * Zq j) := by
      rw [hN, ← mul_assoc, Zq_mul_pwX hj1, neg_mul, mul_assoc, hcomm.eq, ← mul_assoc]
    have hl := congrFun (congrFun hanti (z0 n)) (z0 n)
    rw [Zq_mul_apply_z0, Matrix.neg_apply, mul_Zq_apply_z0] at hl
    have : N (z0 n) (z0 n) = 0 := by linear_combination hl / 2
    rw [this, mul_zero]

/-! ## The outcome probability -/

/-- The probability of outcome `0` when qubit `i` of `U_C |0…0⟩` is measured:
`⟨ψ| (|0⟩⟨0|)_i |ψ⟩` with `ψ = U_C |0…0⟩`. -/
def prob0 (C : List (Gate n)) (i : Fin n) : ℝ :=
  (star (listMatrix C *ᵥ Pi.single (z0 n) 1) ⬝ᵥ
    (embedGate1 n i proj0 *ᵥ (listMatrix C *ᵥ Pi.single (z0 n) 1))).re

/-- `2 (|0⟩⟨0|)_i = 1 + Z_i`. -/
theorem two_smul_proj0 (i : Fin n) : (2 : ℂ) • embedGate1 n i proj0 = 1 + Zq i := by
  have hsub : embedGate1 n i (proj0 - proj1) = embedGate1 n i proj0 - embedGate1 n i proj1 := by
    ext r c
    simp only [embedGate1_apply, Matrix.sub_apply]
    split_ifs <;> simp
  rw [← embedGate1_proj0_add_proj1 i, Zq, ← proj0_sub_proj1, hsub, two_smul]
  abel

/-- `prob0 = (1 + Re ⟨0…0| U† Z_i U |0…0⟩) / 2`. -/
theorem prob0_eq_mat {C : List (Gate n)} (hC : ∀ g ∈ C, IsHSC g) (i : Fin n) :
    prob0 C i = (1 + ((measPauli C i).mat (z0 n) (z0 n)).re) / 2 := by
  set U := listMatrix C
  have hM : Uᴴ * embedGate1 n i proj0 * U = (1 / 2 : ℂ) • (1 + (measPauli C i).mat) := by
    rw [measPauli_mat hC]
    have hP : embedGate1 n i proj0 = (1 / 2 : ℂ) • (1 + Zq i) := by
      rw [← two_smul_proj0, smul_smul]; norm_num
    rw [hP, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one,
      listMatrix_conjTranspose_mul]
  have hq : star (U *ᵥ Pi.single (z0 n) 1) ⬝ᵥ (embedGate1 n i proj0 *ᵥ (U *ᵥ Pi.single (z0 n) 1))
      = (Uᴴ * embedGate1 n i proj0 * U) (z0 n) (z0 n) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      apply_z0_eq_mulVec (Uᴴ * embedGate1 n i proj0 * U) (z0 n)]
    simp [dotProduct, Pi.single_apply]
  rw [prob0, hq, hM, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul]
  simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  norm_num
  ring

/-- The sign of a measured Pauli string without `X` part is `±1`. -/
theorem measPauli_sign {C : List (Gate n)} (hC : ∀ g ∈ C, IsHSC g) (i : Fin n)
    (hx : (measPauli C i).x = 0) :
    Complex.I ^ (measPauli C i).ph.val = 1 ∨ Complex.I ^ (measPauli C i).ph.val = -1 := by
  have hZ : (Zq i)ᴴ = Zq i := by
    rw [Zq, embedGate1_conjTranspose]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ]
  have hH : ((measPauli C i).mat)ᴴ = (measPauli C i).mat := by
    rw [measPauli_mat hC, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hZ,
      mul_assoc]
  have h := congrFun (congrFun hH (z0 n)) (z0 n)
  rw [conjTranspose_apply, mat_apply_zero, ite_eq_left hx] at h
  generalize (measPauli C i).ph.val = m at h ⊢
  have hm : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [← Nat.mod_add_div m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one] at h ⊢
  generalize m % 4 = k at h hm ⊢
  interval_cases k <;>
    first
    | (norm_num [Complex.ext_iff, pow_succ]; done)
    | (norm_num [Complex.ext_iff, pow_succ] at h)

/-- **Gottesman–Knill, measurement.** The probability of outcome `0` on qubit `i` of
`U_C |0…0⟩` is `1/2` when the conjugated Pauli `U† Z_i U` has an `X` or `Y` factor, and
`(1 + s)/2` with its sign `s = ±1` when it is a signed product of `Z`s. -/
theorem prob0_eq {C : List (Gate n)} (hC : ∀ g ∈ C, IsHSC g) (i : Fin n) :
    prob0 C i = if (measPauli C i).x = 0 then (1 + (Complex.I ^ (measPauli C i).ph.val).re) / 2
      else 1 / 2 := by
  rw [prob0_eq_mat hC, mat_apply_zero]
  split_ifs <;> simp

/-- The outcome probability of a Clifford circuit is `0`, `1/2` or `1`. -/
theorem prob0_mem {C : List (Gate n)} (hC : ∀ g ∈ C, IsHSC g) (i : Fin n) :
    prob0 C i = 0 ∨ prob0 C i = 1 / 2 ∨ prob0 C i = 1 := by
  rw [prob0_eq hC]
  split_ifs with hx
  · rcases measPauli_sign hC i hx with h | h <;> rw [h] <;> norm_num
  · exact Or.inr (Or.inl rfl)

end CatCrypt.Quantum.GottesmanKnillMeasure
