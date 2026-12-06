/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.PauliPoly
public import CatCrypt.Quantum.GottesmanKnillMeasure
public import CatCrypt.Quantum.Programs.AmplitudeAmplification

/-!
# Stabilizer tableaux: gates

An Aaronson–Gottesman tableau on `n` qubits holds `n` destabilizer and `n` stabilizer Pauli
strings. It denotes the state `∏ᵢ (1 + Sᵢ)/2`, the product of the projectors onto the `+1`
eigenspaces of its stabilizers. A tableau is valid when its stabilizers pairwise commute and
are Hermitian, and destabilizer `i` anticommutes with stabilizer `i` and commutes with the other
stabilizers (symplectic products of the bit vectors). A Clifford gate acts on a tableau by
conjugating every row (`PauliStr.conjCliff`); conjugation by a unitary is a ring homomorphism,
so the state of the updated tableau is the conjugated state, and conjugation preserves the
commutation relations. The state of a valid tableau has trace one: a stabilizer product over a
nonempty set of stabilizers anticommutes with a destabilizer and has trace zero.

The simulator is written once against a monad with a fair coin and a step counter
(`CoinMonad`); a finitely branching instance with rational weights (`WList`) gives the outcome
distribution, and the same instance under a state of counted steps gives the cost of every run.

## Main definitions

* `PauliStr.symp` — the symplectic product of two Pauli strings.
* `Stabilizer.Tableau`, `Tableau.init`, `Tableau.row`, `Tableau.applyGate`, `Tableau.state`,
  `Tableau.Valid`.
* `Stabilizer.CoinMonad`, `Stabilizer.WList`, `Stabilizer.applyGateM`.

## Main results

* `PauliStr.mat_mul_comm` — `P Q = ± Q P` with the sign of the symplectic product.
* `PauliStr.mat_mul_conjTranspose` — Pauli strings are unitary.
* `Tableau.state_init` — the initial tableau denotes `|0…0⟩⟨0…0|`.
* `Tableau.row_applyGate`, `Tableau.state_applyGate`, `Tableau.Valid.applyGate`.
* `Tableau.Valid.trace_state`, `Tableau.Valid.posSemidef_state`.
* `applyGateM_cost_le` — a gate costs at most `36 n` entry updates.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates

noncomputable section

namespace CatCrypt.Quantum.GottesmanKnill

variable {n : ℕ}

/-! ## Commutation and unitarity of Pauli strings -/

/-- The symplectic product of the bit vectors of two Pauli strings. -/
def PauliStr.symp (P Q : PauliStr n) : ZMod 2 := ∑ k, (P.x k * Q.z k + P.z k * Q.x k)

theorem PauliStr.symp_comm (P Q : PauliStr n) : P.symp Q = Q.symp P := by
  unfold PauliStr.symp
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A phase shift of a Pauli string scales its matrix. -/
theorem PauliStr.mat_ph_add (P : PauliStr n) (k : ZMod 4) :
    (⟨P.ph + k, P.x, P.z⟩ : PauliStr n).mat = Complex.I ^ k.val • P.mat := by
  simp only [PauliStr.mat, I_pow_val_add, smul_smul, mul_comm]

theorem I_pow_two_mul (m : ℕ) : Complex.I ^ (2 * (m : ZMod 4)).val = (-1) ^ m := by
  have h4 : ∀ j : ℕ, Complex.I ^ j = Complex.I ^ (j % 4) := fun j => by
    conv_lhs => rw [← Nat.mod_add_div j 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
  rw [show (2 * (m : ZMod 4)) = ((2 * m : ℕ) : ZMod 4) by push_cast; ring, ZMod.val_natCast,
    ← h4, pow_mul, Complex.I_sq]

theorem neg_one_pow_eq_ite (m : ℕ) : ((-1 : ℂ) ^ m) = if (m : ZMod 2) = 0 then 1 else -1 := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, ite_eq_left ((ZMod.natCast_eq_zero_iff_even).mpr h)]
  · rw [h.neg_one_pow, ite_eq_right (by
      rw [ZMod.natCast_eq_zero_iff_even]; exact Nat.not_even_iff_odd.mpr h)]

theorem cast_zxDot_add (P Q : PauliStr n) :
    ((zxDot P.z Q.x (List.finRange n) + zxDot Q.z P.x (List.finRange n) : ℕ) : ZMod 2)
      = P.symp Q := by
  simp only [zxDot, PauliStr.symp, Nat.cast_add, Nat.cast_list_sum, List.map_map,
    Function.comp_def, Nat.cast_mul, ZMod.natCast_val, ZMod.cast_id', id]
  rw [← List.sum_map_add, ← Fin.sum_univ_def]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Commutation of Pauli strings.** `P Q = (-1)^{ω(P, Q)} Q P`. -/
theorem PauliStr.mat_mul_comm (P Q : PauliStr n) :
    P.mat * Q.mat = (if P.symp Q = 0 then 1 else -1 : ℂ) • (Q.mat * P.mat) := by
  rw [← PauliStr.mat_mul, ← PauliStr.mat_mul, ← cast_zxDot_add, ← neg_one_pow_eq_ite,
    ← I_pow_two_mul, ← PauliStr.mat_ph_add]
  refine congrArg PauliStr.mat ?_
  simp only [PauliStr.mul, PauliStr.mk.injEq]
  refine ⟨?_, add_comm _ _, add_comm _ _⟩
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  linear_combination (-(zxDot Q.z P.x (List.finRange n) : ZMod 4)) * h4

theorem pw_conjTranspose {E : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hc : ∀ i j, Commute (E i) (E j)) (hh : ∀ i, (E i)ᴴ = E i) (x : Fin n → ZMod 2) :
    (pw E x)ᴴ = pw E x := by
  unfold pw
  induction (List.finRange n) with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul, ih,
      Matrix.conjTranspose_pow, hh]
    refine (Commute.list_prod_left _ _ fun w hw => ?_).eq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
    exact (hc j i).pow_pow _ _

theorem Xq_conjTranspose (i : Fin n) : (Xq i)ᴴ = Xq i := by
  rw [Xq, embedGate1_conjTranspose, pauliX_hermitian]

theorem Zq_conjTranspose (i : Fin n) : (Zq i)ᴴ = Zq i := by
  rw [Zq, embedGate1_conjTranspose, pauliZ_hermitian]

theorem pw_mul_self {E : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hc : ∀ i j, Commute (E i) (E j)) (hs : ∀ i, E i * E i = 1) (x : Fin n → ZMod 2) :
    pw E x * pw E x = 1 := by
  rw [← pw_add hc hs]
  have h0 : x + x = 0 := by funext k; exact CharTwo.add_self_eq_zero (x k)
  rw [h0]
  simp [pw]

/-- **Pauli strings are unitary.** -/
theorem PauliStr.mat_mul_conjTranspose (P : PauliStr n) : P.mat * P.matᴴ = 1 := by
  have hX := pw_conjTranspose commute_Xq Xq_conjTranspose P.x
  have hZ := pw_conjTranspose commute_Zq Zq_conjTranspose P.z
  have hc : star (Complex.I ^ P.ph.val) * Complex.I ^ P.ph.val = 1 := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      one_pow]
  simp only [PauliStr.mat, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hX, hZ,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hc, one_smul]
  calc pw Xq P.x * pw Zq P.z * (pw Zq P.z * pw Xq P.x)
      = pw Xq P.x * (pw Zq P.z * pw Zq P.z) * pw Xq P.x := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [pw_mul_self commute_Zq Zq_mul_self, Matrix.mul_one,
        pw_mul_self commute_Xq Xq_mul_self]

theorem PauliStr.mat_conjTranspose_mul (P : PauliStr n) : P.matᴴ * P.mat = 1 :=
  mul_eq_one_comm.mp P.mat_mul_conjTranspose

theorem PauliStr.mat_mul_mat_ne_zero (P Q : PauliStr n) : P.mat * Q.mat ≠ 0 := by
  intro h
  have : (P.mat * Q.mat) * (Q.matᴴ * P.matᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.mat, Q.mat_mul_conjTranspose, Matrix.one_mul,
      P.mat_mul_conjTranspose]
  rw [h, Matrix.zero_mul] at this
  exact zero_ne_one this

/-- Pauli strings commute exactly when their symplectic product vanishes. -/
theorem PauliStr.commute_iff_symp (P Q : PauliStr n) :
    Commute P.mat Q.mat ↔ P.symp Q = 0 := by
  constructor
  · intro h
    by_contra hs
    have h1 := P.mat_mul_comm Q
    rw [ite_eq_right hs, ← h.eq, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h1
    exact P.mat_mul_mat_ne_zero Q ((smul_eq_zero.mp h1).resolve_left two_ne_zero)
  · intro h
    have h1 := P.mat_mul_comm Q
    rw [ite_eq_left h, one_smul] at h1
    exact h1

/-- Pauli strings anticommute exactly when their symplectic product is one. -/
theorem PauliStr.anticomm_iff_symp (P Q : PauliStr n) :
    P.mat * Q.mat = -(Q.mat * P.mat) ↔ P.symp Q = 1 := by
  rcases zmod2_cases (P.symp Q) with h | h
  · rw [h]
    have h1 := P.mat_mul_comm Q
    rw [ite_eq_left h, one_smul] at h1
    refine ⟨fun h2 => ?_, fun h2 => absurd h2 (by decide)⟩
    rw [h1, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h2
    exact absurd ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
      (by rw [← h1]; exact P.mat_mul_mat_ne_zero Q)
  · rw [h]
    have h1 := P.mat_mul_comm Q
    rw [ite_eq_right (by rw [h]; decide), neg_one_smul] at h1
    exact ⟨fun _ => rfl, fun _ => h1⟩

/-- Conjugation by a unitary preserves the commutation of two matrices. -/
theorem commute_conj_iff {U A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : Uᴴ * U = 1) :
    Commute (U * A * Uᴴ) (U * B * Uᴴ) ↔ Commute A B := by
  have key : ∀ X Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := fun X Y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
  constructor
  · intro h
    have h1 := h.eq
    rw [key, key] at h1
    have h2 := congrArg (fun M => Uᴴ * M * U) h1
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul] at h2
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one] at h2
    exact h2
  · intro h
    show _ = _
    rw [key, key, h.eq]

/-- **Clifford conjugation preserves symplectic products.** -/
theorem PauliStr.symp_conjCliff {g : Gate n} (hg : IsClifford g) (P Q : PauliStr n) :
    (P.conjCliff g).symp (Q.conjCliff g) = P.symp Q := by
  have h := commute_conj_iff (A := P.mat) (B := Q.mat) (gateEmbedding_conjTranspose_mul g)
  rw [conj_cliff hg, conj_cliff hg, PauliStr.commute_iff_symp, PauliStr.commute_iff_symp] at h
  rcases zmod2_cases (P.symp Q) with h1 | h1 <;>
    rcases zmod2_cases ((P.conjCliff g).symp (Q.conjCliff g)) with h2 | h2
  · rw [h1, h2]
  · exact absurd (h.mpr h1) (by rw [h2]; decide)
  · exact absurd (h.mp h2) (by rw [h1]; decide)
  · rw [h1, h2]

end CatCrypt.Quantum.GottesmanKnill

/-! ## Tableaux -/

namespace CatCrypt.Quantum.Stabilizer

open CatCrypt.Quantum.GottesmanKnill CatCrypt.Quantum.GottesmanKnillMeasure

variable {n : ℕ}

/-- An Aaronson–Gottesman tableau on `n` qubits: `n` destabilizer and `n` stabilizer rows. -/
structure Tableau (n : ℕ) where
  /-- The destabilizer rows. -/
  destab : Fin n → PauliStr n
  /-- The stabilizer rows. -/
  stab : Fin n → PauliStr n

/-- The string `X_i`. -/
def xStr (i : Fin n) : PauliStr n := ⟨0, Pi.single i 1, 0⟩

/-- The tableau of `|0…0⟩`: destabilizers `X_i`, stabilizers `Z_i`. -/
def Tableau.init (n : ℕ) : Tableau n := ⟨xStr, zStr⟩

/-- Row `i` of the tableau: destabilizers `0 … n-1`, stabilizers `n … 2n-1`. -/
def Tableau.row (t : Tableau n) (i : Fin (2 * n)) : PauliStr n :=
  if h : i.val < n then t.destab ⟨i.val, h⟩ else t.stab ⟨i.val - n, by omega⟩

/-- A Clifford gate conjugates every row. -/
def Tableau.applyGate (g : Gate n) (t : Tableau n) : Tableau n :=
  ⟨fun i => (t.destab i).conjCliff g, fun i => (t.stab i).conjCliff g⟩

/-- The projector `(1 + S)/2` of a stabilizer. -/
def projOf (S : PauliStr n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (2 : ℂ)⁻¹ • (1 + S.mat)

/-- The density matrix of a tableau: `∏ᵢ (1 + Sᵢ)/2` over the stabilizer rows. -/
def Tableau.state (t : Tableau n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((List.finRange n).map fun i => projOf (t.stab i)).prod

/-- The symplectic invariant: the stabilizers commute pairwise and are Hermitian, destabilizer
    `i` anticommutes with stabilizer `i` and commutes with the other stabilizers. -/
structure Tableau.Valid (t : Tableau n) : Prop where
  stab_comm : ∀ i j, (t.stab i).symp (t.stab j) = 0
  destab_stab : ∀ i j, (t.destab i).symp (t.stab j) = if i = j then 1 else 0
  stab_herm : ∀ i, (t.stab i).mat.IsHermitian

/-! ### The initial tableau -/

theorem projOf_zStr (i : Fin n) : projOf (zStr i) = embedGate1 n i proj0 := by
  rw [projOf, zStr_mat, ← two_smul_proj0, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem zeroProj_eq_single :
    HQPL.zeroProj n = Matrix.single (z0 n) (z0 n) (1 : ℂ) := by
  ext i j
  have h := congrFun (Programs.AmplitudeAmplification.zeroProj_mulVec (Pi.single j 1)) i
  have hz : Programs.AmplitudeAmplification.z0 n = z0 n := rfl
  rw [Matrix.mulVec_single_one, hz] at h
  rw [show HQPL.zeroProj n i j = (HQPL.zeroProj n).col j i from rfl, h]
  simp only [Pi.smul_apply, Pi.single_apply, Matrix.single_apply, smul_eq_mul]
  clear h hz
  by_cases hi : i = z0 n <;> by_cases hj : z0 n = j <;> simp [hi, hj, eq_comm]

/-- **The initial tableau** denotes `|0…0⟩⟨0…0|`. -/
theorem Tableau.state_init : (Tableau.init n).state = Matrix.single (z0 n) (z0 n) 1 := by
  rw [← zeroProj_eq_single, Tableau.state, HQPL.zeroProj]
  simp only [Tableau.init, projOf_zStr]

theorem Tableau.Valid.init : (Tableau.init n).Valid where
  stab_comm i j := by simp [PauliStr.symp, Tableau.init, zStr]
  destab_stab i j := by
    simp only [PauliStr.symp, Tableau.init, xStr, zStr, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Pi.zero_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Finset.sum_ite_eq', Ne.symm h]
  stab_herm i := by
    simp only [Tableau.init, zStr_mat]
    exact Zq_conjTranspose i

/-! ### Gates -/

/-- **Rows under a gate.** -/
theorem Tableau.row_applyGate (g : Gate n) (t : Tableau n) (i : Fin (2 * n)) :
    (t.applyGate g).row i = (t.row i).conjCliff g := by
  unfold Tableau.row Tableau.applyGate
  split <;> rfl

/-- Conjugation by an embedded gate as a monoid endomorphism. -/
def gateHom (g : Gate n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →* Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  conjHom (gateEmbedding g) (gateEmbedding g)ᴴ (gateEmbedding_conjTranspose_mul g)
    (gateEmbedding_mul_conjTranspose g)

theorem gateHom_projOf {g : Gate n} (hg : IsClifford g) (S : PauliStr n) :
    gateHom g (projOf S) = projOf (S.conjCliff g) := by
  rw [gateHom, conjHom_apply, projOf, projOf, conj_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, gateEmbedding_mul_conjTranspose, conj_cliff hg]

/-- **The state under a gate.** -/
theorem Tableau.state_applyGate {g : Gate n} (hg : IsClifford g) (t : Tableau n) :
    gateEmbedding g * t.state * (gateEmbedding g)ᴴ = (t.applyGate g).state := by
  rw [← conjHom_apply (gateEmbedding_conjTranspose_mul g) (gateEmbedding_mul_conjTranspose g)]
  change gateHom g t.state = _
  rw [Tableau.state, map_list_prod, List.map_map]
  simp only [Function.comp_def, gateHom_projOf hg]
  rfl

/-- **Validity under a gate.** -/
theorem Tableau.Valid.applyGate {g : Gate n} (hg : IsClifford g) {t : Tableau n}
    (ht : t.Valid) : (t.applyGate g).Valid where
  stab_comm i j := by
    simp only [Tableau.applyGate]
    rw [PauliStr.symp_conjCliff hg]
    exact ht.stab_comm i j
  destab_stab i j := by
    simp only [Tableau.applyGate]
    rw [PauliStr.symp_conjCliff hg]
    exact ht.destab_stab i j
  stab_herm i := by
    simp only [Tableau.applyGate]
    rw [← conj_cliff hg]
    show (_ * _ * _)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (ht.stab_herm i).eq, Matrix.mul_assoc]


/-! ### Trace and positivity of the state -/

section Valid

variable {t : Tableau n}

theorem Tableau.Valid.commute_stab (ht : t.Valid) (i j : Fin n) :
    Commute (t.stab i).mat (t.stab j).mat :=
  (PauliStr.commute_iff_symp _ _).mpr (ht.stab_comm i j)

theorem Tableau.Valid.anticomm (ht : t.Valid) (i : Fin n) :
    (t.destab i).mat * (t.stab i).mat = -((t.stab i).mat * (t.destab i).mat) :=
  (PauliStr.anticomm_iff_symp _ _).mpr (by rw [ht.destab_stab, ite_eq_left rfl])

theorem Tableau.Valid.commute_destab_stab (ht : t.Valid) {i j : Fin n} (h : i ≠ j) :
    Commute (t.destab i).mat (t.stab j).mat :=
  (PauliStr.commute_iff_symp _ _).mpr (by rw [ht.destab_stab, ite_eq_right h])

/-- A product of stabilizers over a nonempty list of distinct indices has trace zero: the
    destabilizer of its first index anticommutes with it. -/
theorem Tableau.Valid.trace_prod_stab (ht : t.Valid) :
    ∀ B : List (Fin n), B.Nodup → B ≠ [] → ((B.map fun i => (t.stab i).mat).prod).trace = 0
  | [], _, h => absurd rfl h
  | j :: B, hB, _ => by
    rw [List.nodup_cons] at hB
    set D := (t.destab j).mat
    set T := (B.map fun i => (t.stab i).mat).prod
    have hDT : Commute D T := Commute.list_prod_right _ _ fun w hw => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
      exact ht.commute_destab_stab fun h => hB.1 (h ▸ hk)
    have hconj : D * ((t.stab j).mat * T) * Dᴴ = -((t.stab j).mat * T) := by
      calc D * ((t.stab j).mat * T) * Dᴴ = (D * (t.stab j).mat) * T * Dᴴ := by
            simp only [Matrix.mul_assoc]
        _ = -((t.stab j).mat * (D * T) * Dᴴ) := by
            rw [ht.anticomm]; simp only [Matrix.neg_mul, Matrix.mul_assoc]; rfl
        _ = -((t.stab j).mat * T * (D * Dᴴ)) := by
            rw [hDT.eq]; simp only [Matrix.mul_assoc]
        _ = -((t.stab j).mat * T) := by
            rw [(t.destab j).mat_mul_conjTranspose, Matrix.mul_one]
    have htr := congrArg Matrix.trace hconj
    rw [Matrix.trace_mul_cycle, (t.destab j).mat_conjTranspose_mul, Matrix.one_mul,
      Matrix.trace_neg] at htr
    simp only [List.map_cons, List.prod_cons]
    exact (CharZero.eq_neg_self_iff).mp htr

/-- The product of the factors `1 + Sᵢ` over distinct indices, against a product of the other
    stabilizers: only the empty product of the other stabilizers contributes to the trace. -/
theorem Tableau.Valid.trace_prod_one_add (ht : t.Valid) :
    ∀ l : List (Fin n), l.Nodup → ∀ B : List (Fin n), B.Nodup → (∀ k ∈ B, k ∉ l) →
      (((l.map fun i => 1 + (t.stab i).mat).prod) * (B.map fun i => (t.stab i).mat).prod).trace
        = if B = [] then (2 ^ n : ℂ) else 0
  | [], _, B, hB, _ => by
    rw [List.map_nil, List.prod_nil, Matrix.one_mul]
    by_cases h : B = []
    · subst h
      simp [Matrix.trace_one]
    · rw [ite_eq_right h, ht.trace_prod_stab B hB h]
  | j :: l, hl, B, hB, hdisj => by
    rw [List.nodup_cons] at hl
    have hjB : j ∉ B := fun h => hdisj j h List.mem_cons_self
    have hdisj' : ∀ k ∈ B, k ∉ l := fun k hk h => hdisj k hk (List.mem_cons_of_mem j h)
    have hB' : (B ++ [j]).Nodup := List.nodup_append.mpr
      ⟨hB, List.nodup_singleton j, fun a ha b hb => by
        rw [List.mem_singleton] at hb; subst hb; exact fun h => hjB (h ▸ ha)⟩
    have hdisj'' : ∀ k ∈ B ++ [j], k ∉ l := fun k hk => by
      rcases List.mem_append.mp hk with hk | hk
      · exact hdisj' k hk
      · rw [List.mem_singleton] at hk; subst hk; exact hl.1
    have h2 := ht.trace_prod_one_add l hl.2 (B ++ [j]) hB' hdisj''
    rw [ite_eq_right (by simp)] at h2
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, Matrix.mul_one] at h2
    simp only [List.map_cons, List.prod_cons, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add,
      ht.trace_prod_one_add l hl.2 B hB hdisj']
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, h2, add_zero]

theorem list_prod_map_smul (c : ℂ) (l : List (Fin n))
    (A : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (l.map fun i => c • A i).prod = c ^ l.length • (l.map A).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, List.length_cons, pow_succ, mul_comm]

/-- **The state of a valid tableau has trace one.** -/
theorem Tableau.Valid.trace_state (ht : t.Valid) : t.state.trace = 1 := by
  have h := ht.trace_prod_one_add (List.finRange n) (List.nodup_finRange n) [] List.nodup_nil
    (by simp)
  rw [ite_eq_left rfl, List.map_nil, List.prod_nil, Matrix.mul_one] at h
  rw [Tableau.state]
  simp only [projOf]
  rw [list_prod_map_smul, Matrix.trace_smul, h, List.length_finRange, smul_eq_mul, ← mul_pow,
    inv_mul_cancel₀ two_ne_zero, one_pow]

theorem Tableau.Valid.stab_mul_self (ht : t.Valid) (i : Fin n) :
    (t.stab i).mat * (t.stab i).mat = 1 := by
  have h := (t.stab i).mat_conjTranspose_mul
  rwa [(ht.stab_herm i).eq] at h

theorem projOf_isHermitian {S : PauliStr n} (h : S.mat.IsHermitian) : (projOf S).IsHermitian := by
  unfold projOf
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, h.eq, star_inv₀, star_ofNat]

theorem projOf_mul_self {S : PauliStr n} (h : S.mat * S.mat = 1) :
    projOf S * projOf S = projOf S := by
  unfold projOf
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, h,
    show (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) + S.mat + (S.mat + 1) = (2 : ℂ) • (1 + S.mat) by
      rw [two_smul]; abel, smul_smul]
  norm_num

/-- A product of pairwise commuting Hermitian idempotents is a Hermitian idempotent. -/
theorem list_prod_herm_idem :
    ∀ l : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), (∀ P ∈ l, P.IsHermitian ∧ P * P = P) →
      (∀ P ∈ l, ∀ Q ∈ l, Commute P Q) → l.prod.IsHermitian ∧ l.prod * l.prod = l.prod
  | [], _, _ => by simp [Matrix.IsHermitian]
  | P :: l, h, hc => by
    obtain ⟨ih₁, ih₂⟩ := list_prod_herm_idem l (fun Q hQ => h Q (List.mem_cons_of_mem P hQ))
      fun Q hQ R hR => hc Q (List.mem_cons_of_mem P hQ) R (List.mem_cons_of_mem P hR)
    have hP := h P List.mem_cons_self
    have hPl : Commute P l.prod := Commute.list_prod_right _ _ fun Q hQ =>
      hc P List.mem_cons_self Q (List.mem_cons_of_mem P hQ)
    rw [List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, ih₁.eq, hP.1.eq, hPl.eq]
    · calc P * l.prod * (P * l.prod) = P * P * (l.prod * l.prod) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.prod, ← hPl.eq]; simp only [Matrix.mul_assoc]
        _ = P * l.prod := by rw [hP.2, ih₂]

/-- **The state of a valid tableau is a Hermitian projector.** -/
theorem Tableau.Valid.state_herm_idem (ht : t.Valid) :
    t.state.IsHermitian ∧ t.state * t.state = t.state := by
  refine list_prod_herm_idem _ (fun P hP => ?_) fun P hP Q hQ => ?_
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    exact ⟨projOf_isHermitian (ht.stab_herm i), projOf_mul_self (ht.stab_mul_self i)⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hP
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hQ
    unfold projOf
    exact (((Commute.one_left _).add_left
      ((Commute.one_right _).add_right (ht.commute_stab i j))).smul_left _).smul_right _

/-- **The state of a valid tableau is positive semidefinite.** -/
theorem Tableau.Valid.posSemidef_state (ht : t.Valid) : t.state.PosSemidef := by
  obtain ⟨h₁, h₂⟩ := ht.state_herm_idem
  have : t.state = t.stateᴴ * t.state := by rw [h₁.eq, h₂]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

end Valid

/-! ## Simulators with a coin and a step counter -/

/-- A monad with a fair coin and a step counter. -/
class CoinMonad (M : Type → Type) extends Monad M where
  /-- A fair coin. -/
  coin : M Bool
  /-- Count `k` steps. -/
  tick : ℕ → M Unit

/-- Finitely branching computations with rational weights: the runs of a computation with
    their probabilities. -/
def WList (α : Type) : Type := List (ℚ × α)

/-- The runs of a weighted computation. -/
def WList.runs {α : Type} (m : WList α) : List (ℚ × α) := m

instance : Monad WList where
  pure a := ([(1, a)] : List (ℚ × _))
  bind m f := (m : List (ℚ × _)).flatMap fun p =>
    ((f p.2 : List (ℚ × _)).map fun q => (p.1 * q.1, q.2))

/-- The weighted runs: the coin has two runs of weight `1/2`; steps are not counted. -/
instance : CoinMonad WList where
  toMonad := inferInstance
  coin := ([((1 / 2 : ℚ), false), ((1 / 2 : ℚ), true)] : List (ℚ × Bool))
  tick _ := pure ()

/-- The weighted runs with their counted steps. -/
instance : CoinMonad (StateT ℕ WList) where
  toMonad := inferInstance
  coin := StateT.lift (CoinMonad.coin : WList Bool)
  tick k := modify (· + k)

/-- The entries a gate writes per row: three per update of `H`, `S` or `CNOT`, and the updates of
    the decompositions of `X`, `Y`, `Z` and `CZ`. -/
def cliffCost : Gate n → ℕ
  | .H _ | .S _ | .CNOT _ _ => 3
  | .Z _ => 6
  | .X _ => 12
  | .Y _ => 18
  | .CZ _ _ => 9
  | _ => 0

theorem cliffCost_le (g : Gate n) : cliffCost g ≤ 18 := by
  cases g <;> simp [cliffCost]

/-- A gate as a step of the simulator: it updates the `2 n` rows. -/
def applyGateM {M : Type → Type} [CoinMonad M] (g : Gate n) (t : Tableau n) : M (Tableau n) := do
  CoinMonad.tick (2 * n * cliffCost g)
  pure (t.applyGate g)

/-- **Cost of a gate.** Every run of a gate writes at most `36 n` entries. -/
theorem applyGateM_cost_le (g : Gate n) (t : Tableau n) :
    ∀ r ∈ ((applyGateM (M := StateT ℕ WList) g t).run 0).runs, r.2.2 ≤ 36 * n := by
  intro r hr
  simp only [WList.runs, applyGateM, StateT.run, bind, StateT.bind, pure, StateT.pure,
    CoinMonad.tick, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil, List.mem_singleton] at hr
  subst hr
  have := cliffCost_le g
  simp only [zero_add]
  nlinarith

end CatCrypt.Quantum.Stabilizer
