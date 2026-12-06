/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.StabilizerTableau
public meta import CatCrypt.Quantum.StabilizerTableau
public import CatCryptCore.Tactics.KatGuard
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Stabilizer tableaux: measurement

The measurement of qubit `a` in the computational basis on a tableau. When some stabilizer
`S_p` has an `X` or `Y` on qubit `a`, it anticommutes with `Z_a` and the outcome is a fair coin
`b`: the other rows with an `X` or `Y` on `a` are multiplied by `S_p`, the destabilizer `p`
becomes `S_p`, and the stabilizer `p` becomes `(-1)^b Z_a`. The projector `P_b` of the outcome
then satisfies `P_b ρ P_b = ½ ρ'` for the states `ρ`, `ρ'` of the tableau before and after: `S_p`
anticommutes with `Z_a`, so `P_b (1 + S_p) P_b = P_b`, and a row multiplied by `S_p` leaves
`(1 + Sᵢ)(1 + S_p)` unchanged. Otherwise `Z_a` commutes with every stabilizer, and
`Z_a = ± ∏ S_j` over the indices `j` whose destabilizer has an `X` or `Y` on `a`: the bits of
`Z_a ∏ S_j` have zero symplectic product with every row, and the rows of a valid tableau span
the bit vectors. The sign is the outcome, with certainty.

## Main definitions

* `Tableau.pivot`, `Tableau.collapse`, `Tableau.detProduct`, `Tableau.detOutcome`.
* `Tableau.measureZ` — the measurement as a computation with a coin.
* `WList.mix` — the weighted sum of a function over the runs.

## Main results

* `Tableau.measQubitPM_branch_state` — the branch of the projective measurement at outcome `b`
  on the state of a valid tableau is the weighted sum of the states of the runs with
  outcome `b`.
* `Tableau.Valid.measureZ` — every run of a measurement yields a valid tableau.
* `measureZM_cost_le` — a measurement writes at most `2 n (n + 1)` entries.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates

noncomputable section

namespace CatCrypt.Quantum.Stabilizer

open CatCrypt.Quantum.GottesmanKnill CatCrypt.Quantum.GottesmanKnillMeasure

variable {n : ℕ}

/-! ## The measurement -/

/-- The first stabilizer with an `X` or `Y` on qubit `a`. -/
def Tableau.pivot (a : Fin n) (t : Tableau n) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide ((t.stab i).x a = 1)

/-- A row with an `X` or `Y` on qubit `a` is multiplied by `S`. -/
def fixRow (a : Fin n) (S R : PauliStr n) : PauliStr n := if R.x a = 1 then R.mul S else R

/-- The string `(-1)^b Z_a`. -/
def zSigned (a : Fin n) (b : Bool) : PauliStr n := ⟨if b then 2 else 0, 0, Pi.single a 1⟩

/-- The tableau after outcome `b` at the pivot `p`. -/
def Tableau.collapse (a p : Fin n) (b : Bool) (t : Tableau n) : Tableau n :=
  ⟨fun j => if j = p then t.stab p else fixRow a (t.stab p) (t.destab j),
    fun i => if i = p then zSigned a b else fixRow a (t.stab p) (t.stab i)⟩

/-- The product of the stabilizers whose destabilizer has an `X` or `Y` on qubit `a`. -/
def Tableau.detProduct (a : Fin n) (t : Tableau n) : PauliStr n :=
  ((List.finRange n).filter fun j => decide ((t.destab j).x a = 1)).foldl
    (fun P j => P.mul (t.stab j)) PauliPoly.idStr

/-- The certain outcome when no stabilizer has an `X` or `Y` on qubit `a`: `Z_a` is the
    product `detProduct` with the sign `(-1)^b`. -/
def Tableau.detOutcome (a : Fin n) (t : Tableau n) : Bool :=
  decide (((zStr a).mul (t.detProduct a)).ph = 2)

/-- **Measurement of qubit `a`** in the computational basis. -/
def Tableau.measureZ {M : Type → Type} [CoinMonad M] (a : Fin n) (t : Tableau n) :
    M (Bool × Tableau n) := do
  CoinMonad.tick (2 * n * (n + 1))
  match t.pivot a with
  | some p => do
    let b ← CoinMonad.coin
    pure (b, t.collapse a p b)
  | none => pure (t.detOutcome a, t)

/-! ## Known-answer pins -/

/-- The runs of `H₀; CNOT₀₁` followed by the measurement of both qubits of `|00⟩`. -/
def bellRuns : List (ℚ × (Bool × Bool)) :=
  WList.runs (do
    let t₁ ← applyGateM (.H 0) (Tableau.init 2)
    let t₂ ← applyGateM (.CNOT 0 1) t₁
    let (b₀, t₃) ← t₂.measureZ 0
    let (b₁, _) ← t₃.measureZ 1
    pure (b₀, b₁) : WList (Bool × Bool))

/-- The runs of the GHZ preparation on three qubits followed by the measurement of each qubit. -/
def ghzRuns : List (ℚ × (Bool × Bool × Bool)) :=
  WList.runs (do
    let t₁ ← applyGateM (.H 0) (Tableau.init 3)
    let t₂ ← applyGateM (.CNOT 0 1) t₁
    let t₃ ← applyGateM (.CNOT 1 2) t₂
    let (b₀, t₄) ← t₃.measureZ 0
    let (b₁, t₅) ← t₄.measureZ 1
    let (b₂, _) ← t₅.measureZ 2
    pure (b₀, b₁, b₂) : WList (Bool × Bool × Bool))

/-- The runs of `H H` followed by the measurement of the qubit of `|0⟩`. -/
def hhRuns : List (ℚ × Bool) :=
  WList.runs (do
    let t₁ ← applyGateM (.H 0) (Tableau.init 1)
    let t₂ ← applyGateM (.H 0) t₁
    let (b, _) ← t₂.measureZ 0
    pure b : WList Bool)

-- Static pin of the random branch: the two qubits of a Bell pair give two runs of weight
-- `1/2`, with equal outcomes.
#kat bellRuns == [((1 / 2 : ℚ), (false, false)), ((1 / 2 : ℚ), (true, true))]

-- Static pin of the update of the measured tableau: the GHZ state gives two runs of weight
-- `1/2`, with three equal outcomes.
#kat ghzRuns == [((1 / 2 : ℚ), (false, false, false)), ((1 / 2 : ℚ), (true, true, true))]

-- Static pin of the deterministic branch: after `H H` the outcome is `0` with certainty.
#kat hhRuns == [((1 : ℚ), false)]

/-! ## Symplectic bookkeeping -/

theorem symp_mul_left (P Q R : PauliStr n) : (P.mul Q).symp R = P.symp R + Q.symp R := by
  simp only [PauliStr.symp, PauliStr.mul, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem symp_mul_right (P Q R : PauliStr n) : R.symp (P.mul Q) = R.symp P + R.symp Q := by
  rw [PauliStr.symp_comm, symp_mul_left, PauliStr.symp_comm P, PauliStr.symp_comm Q]

theorem symp_self (P : PauliStr n) : P.symp P = 0 := by
  simp only [PauliStr.symp]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mul_comm (P.z k), ← two_mul]
  exact mul_eq_zero_of_left rfl _

theorem symp_zSigned (a : Fin n) (b : Bool) (R : PauliStr n) : (zSigned a b).symp R = R.x a := by
  simp [PauliStr.symp, zSigned, Pi.single_apply]

theorem symp_zStr (a : Fin n) (R : PauliStr n) : (zStr a).symp R = R.x a := by
  simp [PauliStr.symp, zStr, Pi.single_apply]

theorem fixRow_x (a : Fin n) (S R : PauliStr n) :
    (fixRow a S R).x a = if R.x a = 1 then R.x a + S.x a else R.x a := by
  unfold fixRow
  split <;> simp [PauliStr.mul]

theorem symp_fixRow_left (a : Fin n) (S R T : PauliStr n) :
    (fixRow a S R).symp T = R.symp T + (if R.x a = 1 then S.symp T else 0) := by
  unfold fixRow
  split <;> simp [symp_mul_left]

/-! ## The outcome projectors -/

theorem pw_zero {E : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} : pw E 0 = 1 := by
  simp [pw]

theorem zSigned_mat (a : Fin n) (b : Bool) :
    (zSigned a b).mat = (if b then -1 else 1 : ℂ) • Zq a := by
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  cases b
  · simp [zSigned, PauliStr.mat, pw_zero, pw_single, h1]
  · simp only [zSigned, PauliStr.mat, ite_true, pw_zero, pw_single, Matrix.one_mul, h1, pow_one]
    rw [show ((2 : ZMod 4)).val = 2 from rfl, Complex.I_sq]

theorem zStr_mul_zStr (a : Fin n) : (zStr a).mat * (zStr a).mat = 1 := by
  rw [zStr_mat, Zq_mul_self]

theorem embedGate1_proj1_eq (a : Fin n) : (2 : ℂ) • embedGate1 n a proj1 = 1 - Zq a := by
  have h0 := two_smul_proj0 (n := n) a
  have h1 := embedGate1_proj0_add_proj1 (n := n) a
  rw [show embedGate1 n a proj1 = 1 - embedGate1 n a proj0 by rw [← h1]; abel, smul_sub, h0,
    two_smul]
  abel

/-- The projector of outcome `b` is `(1 + (-1)^b Z_a)/2`. -/
theorem measQubitPM_op_eq_projOf (a : Fin n) (b : Bool) :
    (QPL.QPL.measQubitPM a).op b = projOf (zSigned a b) := by
  show embedGate1 n a (QPL.QPL.qubitProj b) = _
  rw [projOf, zSigned_mat]
  cases b
  · show embedGate1 n a proj0 = _
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul]
    rw [← two_smul_proj0, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · show embedGate1 n a proj1 = _
    simp only [↓reduceIte, neg_one_smul]
    rw [← sub_eq_add_neg, ← embedGate1_proj1_eq, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ## Products of commuting projectors -/

theorem commute_projOf {P Q : PauliStr n} (h : Commute P.mat Q.mat) :
    Commute (projOf P) (projOf Q) := by
  unfold projOf
  exact (((Commute.one_left _).add_left ((Commute.one_right _).add_right h)).smul_left _).smul_right
    _

/-- A product over all indices with one index moved to the front. -/
theorem prod_finRange_eq_mul_erase (F : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hF : ∀ i j, Commute (F i) (F j)) (p : Fin n) :
    ((List.finRange n).map F).prod = F p * (((List.finRange n).erase p).map F).prod := by
  have hperm := ((List.perm_cons_erase (List.mem_finRange p)).map F)
  rw [hperm.prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall fun i j => hF i j)),
    List.map_cons, List.prod_cons]

/-- Factors that agree in the presence of a commuting factor `Π` can be exchanged. -/
theorem mul_prod_congr (Q₀ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (F G : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hF : ∀ i, Commute Q₀ (F i))
    (hG : ∀ i, Commute Q₀ (G i)) (h : ∀ i, F i * Q₀ = G i * Q₀) :
    ∀ l : List (Fin n), Q₀ * (l.map F).prod = Q₀ * (l.map G).prod
  | [] => rfl
  | j :: l => by
    simp only [List.map_cons, List.prod_cons]
    calc Q₀ * (F j * (l.map F).prod) = F j * Q₀ * (l.map F).prod := by
          rw [← Matrix.mul_assoc, (hF j).eq]
      _ = G j * (Q₀ * (l.map G).prod) := by
          rw [h j, Matrix.mul_assoc, mul_prod_congr Q₀ F G hF hG h l]
      _ = Q₀ * (G j * (l.map G).prod) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hG j).eq]

/-! ## The random outcome -/

section Random

variable {t : Tableau n} {a p : Fin n}

theorem Tableau.Valid.stab_x_eq_zero_of_ne_one {x : ZMod 2} (h : ¬x = 1) : x = 0 :=
  (zmod2_cases x).resolve_right h

theorem Tableau.Valid.commute_fixRow (ht : t.Valid) (i j : Fin n) :
    Commute (fixRow a (t.stab p) (t.stab i)).mat (t.stab j).mat := by
  rw [PauliStr.commute_iff_symp, symp_fixRow_left, ht.stab_comm, ht.stab_comm]
  simp

theorem Tableau.Valid.fixRow_mul_proj (ht : t.Valid) (i : Fin n) :
    projOf (fixRow a (t.stab p) (t.stab i)) * projOf (t.stab p)
      = projOf (t.stab i) * projOf (t.stab p) := by
  unfold fixRow
  split
  · unfold projOf
    rw [PauliStr.mat_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul]
    congr 2
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
      ht.stab_mul_self, ]
    abel
  · rfl

theorem zSigned_mul_self (a : Fin n) (b : Bool) : (zSigned a b).mat * (zSigned a b).mat = 1 := by
  rw [zSigned_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Zq_mul_self]
  cases b <;> simp

/-- `P_b (1 + S)/2 P_b = P_b / 2` for a stabilizer `S` anticommuting with `Z_a`. -/
theorem projOf_zSigned_conj (a : Fin n) (b : Bool) {S : PauliStr n}
    (hS : (zSigned a b).mat * S.mat = -(S.mat * (zSigned a b).mat)) :
    projOf (zSigned a b) * projOf S * projOf (zSigned a b) = (2 : ℂ)⁻¹ • projOf (zSigned a b) := by
  have hZ : (zSigned a b).mat * (zSigned a b).mat = 1 := zSigned_mul_self a b
  have hZS : (zSigned a b).mat * S.mat * (zSigned a b).mat = -S.mat := by
    rw [hS, Matrix.neg_mul, Matrix.mul_assoc, hZ, Matrix.mul_one]
  have h0 : (1 + (zSigned a b).mat) * S.mat * (1 + (zSigned a b).mat) = 0 := by
    calc (1 + (zSigned a b).mat) * S.mat * (1 + (zSigned a b).mat)
        = S.mat + S.mat * (zSigned a b).mat
          + ((zSigned a b).mat * S.mat + (zSigned a b).mat * S.mat * (zSigned a b).mat) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = 0 := by rw [hZS, hS]; abel
  have hexp : (1 + (zSigned a b).mat) * (1 + S.mat) * (1 + (zSigned a b).mat)
      = (2 : ℂ) • (1 + (zSigned a b).mat) := by
    rw [Matrix.mul_add (1 + (zSigned a b).mat) 1 S.mat, Matrix.mul_one, Matrix.add_mul, h0,
      add_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hZ]
    rw [two_smul]
    abel
  unfold projOf
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hexp, smul_smul]
  congr 1
  ring

theorem Tableau.collapse_stab_ne {b : Bool} {i : Fin n} (h : i ≠ p) :
    (t.collapse a p b).stab i = fixRow a (t.stab p) (t.stab i) := by
  simp [Tableau.collapse, h]

theorem Tableau.collapse_stab_self {b : Bool} : (t.collapse a p b).stab p = zSigned a b := by
  simp [Tableau.collapse]

theorem Tableau.Valid.commute_collapse (ht : t.Valid) (hp : (t.stab p).x a = 1) (b : Bool)
    (i j : Fin n) :
    Commute ((t.collapse a p b).stab i).mat ((t.collapse a p b).stab j).mat := by
  rw [PauliStr.commute_iff_symp]
  by_cases hi : i = p <;> by_cases hj : j = p
  · subst hi; subst hj; exact symp_self _
  · subst hi
    rw [Tableau.collapse_stab_self, Tableau.collapse_stab_ne hj, symp_zSigned, fixRow_x]
    split
    · rw [hp]; next h => rw [h]; rfl
    · next h => exact Tableau.Valid.stab_x_eq_zero_of_ne_one h
  · subst hj
    rw [Tableau.collapse_stab_self, Tableau.collapse_stab_ne hi, PauliStr.symp_comm, symp_zSigned,
      fixRow_x]
    split
    · rw [hp]; next h => rw [h]; rfl
    · next h => exact Tableau.Valid.stab_x_eq_zero_of_ne_one h
  · have hfix : ∀ k l, (fixRow a (t.stab p) (t.stab k)).symp (t.stab l) = 0 := fun k l => by
      rw [symp_fixRow_left, ht.stab_comm, ht.stab_comm]; simp
    rw [Tableau.collapse_stab_ne hi, Tableau.collapse_stab_ne hj, PauliStr.symp_comm,
      symp_fixRow_left, PauliStr.symp_comm (t.stab j), PauliStr.symp_comm (t.stab p), hfix, hfix]
    simp

/-- **The random outcome.** `P_b ρ P_b = ½ ρ'` for the states `ρ` and `ρ'` of the tableau before
    and after outcome `b` at the pivot `p`. -/
theorem Tableau.Valid.proj_state_proj_collapse (ht : t.Valid) (hp : (t.stab p).x a = 1)
    (b : Bool) :
    projOf (zSigned a b) * t.state * projOf (zSigned a b)
      = (2 : ℂ)⁻¹ • (t.collapse a p b).state := by
  set Qp := projOf (t.stab p)
  set Pb := projOf (zSigned a b)
  set L := (List.finRange n).erase p
  set F' : Fin n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    fun i => projOf (fixRow a (t.stab p) (t.stab i))
  have hcomm : ∀ i j, Commute (projOf (t.stab i)) (projOf (t.stab j)) := fun i j =>
    commute_projOf (ht.commute_stab i j)
  have hcomm' : ∀ i j, Commute (projOf ((t.collapse a p b).stab i))
      (projOf ((t.collapse a p b).stab j)) := fun i j =>
    commute_projOf (ht.commute_collapse hp b i j)
  have hstate : t.state = Qp * (L.map F').prod := by
    rw [Tableau.state, prod_finRange_eq_mul_erase _ hcomm p]
    exact mul_prod_congr Qp _ F' (fun i => hcomm p i)
      (fun i => (commute_projOf (ht.commute_fixRow i p)).symm)
      (fun i => (ht.fixRow_mul_proj i).symm) L
  have hstate' : (t.collapse a p b).state = Pb * (L.map F').prod := by
    rw [Tableau.state, prod_finRange_eq_mul_erase _ hcomm' p, Tableau.collapse_stab_self]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    rw [Tableau.collapse_stab_ne ((List.nodup_finRange n).mem_erase_iff.mp hi).1]
  have hPF : Commute Pb (L.map F').prod := Commute.list_prod_right _ _ fun M hM => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
    have := ht.commute_collapse hp b p i
    rw [Tableau.collapse_stab_self,
      Tableau.collapse_stab_ne ((List.nodup_finRange n).mem_erase_iff.mp hi).1] at this
    exact commute_projOf this
  have hanti : (zSigned a b).mat * (t.stab p).mat = -((t.stab p).mat * (zSigned a b).mat) :=
    (PauliStr.anticomm_iff_symp _ _).mpr (by rw [symp_zSigned, hp])
  rw [hstate, hstate', ← Matrix.mul_assoc, Matrix.mul_assoc _ _ Pb, hPF.symm.eq,
    ← Matrix.mul_assoc, projOf_zSigned_conj a b hanti, Matrix.smul_mul]

end Random

/-! ## The deterministic outcome -/

section Deterministic

variable {t : Tableau n} {a : Fin n}

/-- The symplectic form against the bits `w`, as a linear functional on bit vectors. -/
def sympL (w : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    ((Fin n → ZMod 2) × (Fin n → ZMod 2)) →ₗ[ZMod 2] ZMod 2 where
  toFun v := w.1 ⬝ᵥ v.2 + w.2 ⬝ᵥ v.1
  map_add' u v := by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
  map_smul' c v := by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul,
    RingHom.id_apply]; ring

theorem sympL_bits (P Q : PauliStr n) : sympL (P.x, P.z) (Q.x, Q.z) = P.symp Q := by
  simp only [sympL, LinearMap.coe_mk, AddHom.coe_mk, PauliStr.symp, dotProduct,
    ← Finset.sum_add_distrib]

/-- **The rows of a valid tableau span the bit vectors.** A Pauli string whose symplectic product
    with every row vanishes has no `X` and no `Z` part. -/
theorem Tableau.Valid.bits_eq_zero (ht : t.Valid) {X : PauliStr n}
    (hS : ∀ j, X.symp (t.stab j) = 0) (hD : ∀ j, X.symp (t.destab j) = 0) : X.x = 0 ∧ X.z = 0 := by
  let f : Fin n ⊕ Fin n → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    Sum.elim (fun i => ((t.destab i).x, (t.destab i).z)) (fun i => ((t.stab i).x, (t.stab i).z))
  have hli : LinearIndependent (ZMod 2) f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ j, g (Sum.inl j) = 0 := by
      intro j
      have h := congrArg (sympL ((t.stab j).x, (t.stab j).z)) hg
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h
      simp only [f, map_smul, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, sympL_bits,
        PauliStr.symp_comm (t.stab j), ht.destab_stab, ht.stab_comm, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true] at h
      exact h
    intro i
    cases i with
    | inl j => exact h1 j
    | inr j =>
      have h := congrArg (sympL ((t.destab j).x, (t.destab j).z)) hg
      rw [map_sum, map_zero, Fintype.sum_sum_type] at h
      simp only [f, map_smul, Sum.elim_inl, Sum.elim_inr, smul_eq_mul, sympL_bits, h1,
        zero_mul, Finset.sum_const_zero, zero_add, ht.destab_stab, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
      exact h
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by
    simp only [Fintype.card_sum, Fintype.card_fin, Module.finrank_prod, Module.finrank_fin_fun])
  have hzero : sympL (X.x, X.z) = 0 := LinearMap.ext_on_range hspan fun i => by
    cases i with
    | inl j => simp only [f, Sum.elim_inl, sympL_bits, hD, LinearMap.zero_apply]
    | inr j => simp only [f, Sum.elim_inr, sympL_bits, hS, LinearMap.zero_apply]
  constructor
  · funext k
    have h := LinearMap.congr_fun hzero (0, Pi.single k 1)
    simpa [sympL] using h
  · funext k
    have h := LinearMap.congr_fun hzero (Pi.single k 1, 0)
    simpa [sympL] using h

theorem symp_foldl_mul (S : Fin n → PauliStr n) (R : PauliStr n) :
    ∀ (l : List (Fin n)) (P₀ : PauliStr n),
      (l.foldl (fun P j => P.mul (S j)) P₀).symp R = P₀.symp R + (l.map fun j => (S j).symp R).sum
  | [], P₀ => by simp
  | j :: l, P₀ => by
    rw [List.foldl_cons, symp_foldl_mul S R l, symp_mul_left, List.map_cons, List.sum_cons,
      add_assoc]

theorem sum_map_ite_eq_of_nodup (i : Fin n) :
    ∀ l : List (Fin n), l.Nodup →
      (l.map fun j => if i = j then (1 : ZMod 2) else 0).sum = if i ∈ l then 1 else 0
  | [], _ => by simp
  | j :: l, hl => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, sum_map_ite_eq_of_nodup i l hl.2]
    by_cases h : i = j
    · subst h; simp [hl.1]
    · simp [h]

theorem idStr_mat : (PauliPoly.idStr : PauliStr n).mat = 1 := by
  simp [PauliPoly.idStr, PauliStr.mat, pw_zero]

theorem Tableau.Valid.stab_mul_state (ht : t.Valid) (j : Fin n) :
    (t.stab j).mat * t.state = t.state := by
  rw [Tableau.state,
    prod_finRange_eq_mul_erase _ (fun i k => commute_projOf (ht.commute_stab i k)) j,
    ← Matrix.mul_assoc]
  congr 1
  unfold projOf
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, ht.stab_mul_self, add_comm]

theorem Tableau.Valid.foldl_mul_state (ht : t.Valid) :
    ∀ (l : List (Fin n)) (P₀ : PauliStr n),
      (l.foldl (fun P j => P.mul (t.stab j)) P₀).mat * t.state = P₀.mat * t.state
  | [], _ => rfl
  | j :: l, P₀ => by
    rw [List.foldl_cons, ht.foldl_mul_state l, PauliStr.mat_mul, Matrix.mul_assoc,
      ht.stab_mul_state]

/-- **The deterministic outcome.** When no stabilizer has an `X` or `Y` on qubit `a`, the
    projector of the outcome `b` keeps the state if `b` is the certain outcome and annihilates
    it otherwise. -/
theorem Tableau.Valid.proj_state_proj_det (ht : t.Valid) (hpiv : ∀ i, ¬(t.stab i).x a = 1)
    (b : Bool) :
    projOf (zSigned a b) * t.state * projOf (zSigned a b)
      = if t.detOutcome a = b then t.state else 0 := by
  set T := t.detProduct a
  set X := (zStr a).mul T
  set A := (List.finRange n).filter fun j => decide ((t.destab j).x a = 1)
  have hid : ∀ R : PauliStr n, (PauliPoly.idStr : PauliStr n).symp R = 0 := fun R => by
    simp [PauliPoly.idStr, PauliStr.symp]
  have hTS : ∀ i, T.symp (t.stab i) = 0 := fun i => by
    rw [show T = A.foldl (fun P j => P.mul (t.stab j)) PauliPoly.idStr from rfl, symp_foldl_mul,
      hid]
    simp only [ht.stab_comm, zero_add]
    simp
  have hTD : ∀ i, T.symp (t.destab i) = if (t.destab i).x a = 1 then 1 else 0 := fun i => by
    rw [show T = A.foldl (fun P j => P.mul (t.stab j)) PauliPoly.idStr from rfl, symp_foldl_mul]
    have hsw : ∀ j, (t.stab j).symp (t.destab i) = if i = j then 1 else 0 := fun j => by
      rw [PauliStr.symp_comm, ht.destab_stab]
    simp only [hsw]
    rw [sum_map_ite_eq_of_nodup i A ((List.nodup_finRange n).filter _), hid, zero_add]
    simp [A]
  have hbits := ht.bits_eq_zero (X := X)
    (fun j => by
      rw [symp_mul_left, symp_zStr, hTS, add_zero]
      exact Tableau.Valid.stab_x_eq_zero_of_ne_one (hpiv j))
    (fun j => by
      rw [symp_mul_left, symp_zStr, hTD]
      by_cases h : (t.destab j).x a = 1
      · rw [ite_eq_left h, h]; rfl
      · rw [ite_eq_right h, Tableau.Valid.stab_x_eq_zero_of_ne_one h, add_zero])
  have hXmat : X.mat = Complex.I ^ X.ph.val • 1 := by
    rw [PauliStr.mat, hbits.1, hbits.2, pw_zero, pw_zero, Matrix.one_mul]
  have hTstate : T.mat * t.state = t.state := by
    rw [show T = A.foldl (fun P j => P.mul (t.stab j)) PauliPoly.idStr from rfl,
      ht.foldl_mul_state, idStr_mat, Matrix.one_mul]
  have hZstate : Zq a * t.state = Complex.I ^ X.ph.val • t.state := by
    rw [← hTstate, ← Matrix.mul_assoc, ← zStr_mat, ← PauliStr.mat_mul, hXmat, Matrix.smul_mul,
      Matrix.one_mul, hTstate]
  have hherm := ht.state_herm_idem.1
  have htr := ht.trace_state
  have hne : t.state ≠ 0 := fun h => by rw [h, Matrix.trace_zero] at htr; exact zero_ne_one htr
  have hsq : (Complex.I ^ X.ph.val) ^ 2 = 1 := by
    have h1 : Zq a * (Zq a * t.state) = t.state := by
      rw [← Matrix.mul_assoc, Zq_mul_self, Matrix.one_mul]
    have h2 : Zq a * (Zq a * t.state) = ((Complex.I ^ X.ph.val) ^ 2) • t.state := by
      rw [hZstate, Matrix.mul_smul, hZstate, smul_smul, pow_two]
    by_contra hc
    have h' : ((Complex.I ^ X.ph.val) ^ 2 - 1) • t.state = 0 := by
      rw [sub_smul, one_smul, ← h2, h1, sub_self]
    exact hne ((smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hc))
  have hdet : t.detOutcome a = decide (X.ph = 2) := rfl
  have hPb : projOf (zSigned a b) = (2 : ℂ)⁻¹ • (1 + (if b then -1 else 1 : ℂ) • Zq a) := by
    rw [projOf, zSigned_mat]
  -- the outcome phase is `0` or `2`
  have hcases : (X.ph = 0 ∧ Zq a * t.state = t.state) ∨ (X.ph = 2 ∧ Zq a * t.state = -t.state) := by
    have h4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 X.ph with hk | hk | hk | hk <;> rw [hk] at hZstate hsq
    · left; exact ⟨hk, by simpa using hZstate⟩
    · exfalso
      rw [show ((1 : ZMod 4)).val = 1 from rfl, pow_one, Complex.I_sq] at hsq
      norm_num at hsq
    · right; refine ⟨hk, ?_⟩
      rw [hZstate, show ((2 : ZMod 4)).val = 2 from rfl, Complex.I_sq, neg_one_smul]
    · exfalso
      rw [show ((3 : ZMod 4)).val = 3 from rfl, ← pow_mul,
        show (3 * 2 : ℕ) = 4 + 2 from rfl, pow_add, Complex.I_pow_four, one_mul,
        Complex.I_sq] at hsq
      norm_num at hsq
  have hcomm : ∀ c : ℂ, Zq a * t.state = c • t.state → star c = c →
      t.state * Zq a = c • t.state := fun c h hc => by
    have h' := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, hherm.eq, Zq_conjTranspose, Matrix.conjTranspose_smul,
      hherm.eq, hc] at h'
  have key : ∀ c : ℂ, Zq a * t.state = c • t.state → star c = c →
      projOf (zSigned a b) * t.state * projOf (zSigned a b)
        = ((2 : ℂ)⁻¹ * (1 + (if b then -1 else 1) * c)) ^ 2 • t.state := fun c h hc => by
    have h' := hcomm c h hc
    rw [hPb]
    set ε : ℂ := if b then -1 else 1
    have hl : ((2 : ℂ)⁻¹ • (1 + ε • Zq a)) * t.state = ((2 : ℂ)⁻¹ * (1 + ε * c)) • t.state := by
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h, smul_smul]
      module
    have hr : t.state * ((2 : ℂ)⁻¹ • (1 + ε • Zq a)) = ((2 : ℂ)⁻¹ * (1 + ε * c)) • t.state := by
      rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h', smul_smul]
      module
    rw [hl, Matrix.smul_mul, hr, smul_smul, pow_two]
  have h02 : decide ((0 : ZMod 4) = 2) = false := by decide
  have h22 : decide ((2 : ZMod 4) = 2) = true := by decide
  rcases hcases with ⟨hk, hZ⟩ | ⟨hk, hZ⟩
  · rw [key 1 (by simpa using hZ) (by simp), hdet, hk, h02]
    cases b <;> norm_num
  · rw [key (-1) (by rw [neg_one_smul]; exact hZ) (by simp), hdet, hk, h22]
    cases b <;> norm_num

end Deterministic

/-! ## The measurement on the state of a valid tableau -/

/-- The weighted sum of a matrix-valued function over the runs of a computation. -/
def WList.mix {α : Type} (m : WList α) (f : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (m.runs.map fun r => ((r.1 : ℚ) : ℂ) • f r.2).sum

theorem Tableau.pivot_some {t : Tableau n} {a p : Fin n} (h : t.pivot a = some p) :
    (t.stab p).x a = 1 := by
  have := List.find?_some h
  simpa using this

theorem Tableau.pivot_none {t : Tableau n} {a : Fin n} (h : t.pivot a = none) :
    ∀ i, ¬(t.stab i).x a = 1 := fun i hi => by
  have := List.find?_eq_none.mp h i (List.mem_finRange i)
  simp [hi] at this

theorem Tableau.measureZ_runs_some {t : Tableau n} {a p : Fin n} (h : t.pivot a = some p) :
    (t.measureZ (M := WList) a).runs
      = [((1 / 2 : ℚ), (false, t.collapse a p false)),
          ((1 / 2 : ℚ), (true, t.collapse a p true))] := by
  simp only [Tableau.measureZ, h, WList.runs, bind, pure, CoinMonad.tick, CoinMonad.coin,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append]
  norm_num

theorem Tableau.measureZ_runs_none {t : Tableau n} {a : Fin n} (h : t.pivot a = none) :
    (t.measureZ (M := WList) a).runs = [((1 : ℚ), (t.detOutcome a, t))] := by
  simp only [Tableau.measureZ, h, WList.runs, bind, pure, CoinMonad.tick, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil]
  norm_num

/-- **Measurement on a tableau state.** The branch of the projective measurement of qubit `a` at
    outcome `b` on the state of a valid tableau is the weighted sum, over the runs of the
    simulator, of the states of the runs with outcome `b`. -/
theorem Tableau.measQubitPM_branch_state {t : Tableau n} (ht : t.Valid) (a : Fin n) (b : Bool) :
    (QPL.QPL.measQubitPM a).op b * t.state * (QPL.QPL.measQubitPM a).op b
      = WList.mix (t.measureZ a) fun r => if r.1 = b then r.2.state else 0 := by
  rw [measQubitPM_op_eq_projOf]
  cases hp : t.pivot a with
  | some p =>
    rw [ht.proj_state_proj_collapse (Tableau.pivot_some hp), WList.mix,
      Tableau.measureZ_runs_some hp]
    cases b <;> simp
  | none =>
    rw [ht.proj_state_proj_det (Tableau.pivot_none hp), WList.mix, Tableau.measureZ_runs_none hp]
    simp

/-! ## Validity of the measured tableau -/

theorem Tableau.Valid.collapse {t : Tableau n} {a p : Fin n} (ht : t.Valid)
    (hp : (t.stab p).x a = 1) (b : Bool) : (t.collapse a p b).Valid where
  stab_comm i j := (PauliStr.commute_iff_symp _ _).mp (ht.commute_collapse hp b i j)
  destab_stab i j := by
    have hfx : ∀ k, (fixRow a (t.stab p) (t.destab k)).x a = 0 := fun k => by
      rw [fixRow_x]
      split
      · next h => rw [h, hp]; rfl
      · next h => exact Tableau.Valid.stab_x_eq_zero_of_ne_one h
    by_cases hi : i = p <;> by_cases hj : j = p
    · subst hi; subst hj
      simp only [Tableau.collapse, ite_true]
      rw [PauliStr.symp_comm, symp_zSigned, hp]
    · subst hi
      simp only [Tableau.collapse, ite_true, hj, ite_false, Ne.symm hj]
      rw [PauliStr.symp_comm, symp_fixRow_left, ht.stab_comm, ht.stab_comm]
      simp
    · subst hj
      simp only [Tableau.collapse, hi, ite_false, ite_true]
      rw [PauliStr.symp_comm, symp_zSigned, hfx]
    · simp only [Tableau.collapse, hi, hj, ite_false]
      have h1 : (t.stab p).symp (fixRow a (t.stab p) (t.stab j)) = 0 := by
        rw [PauliStr.symp_comm, symp_fixRow_left, ht.stab_comm, ht.stab_comm]; simp
      have h2 : (t.stab p).symp (t.destab i) = 0 := by
        rw [PauliStr.symp_comm, ht.destab_stab, ite_eq_right hi]
      rw [symp_fixRow_left, PauliStr.symp_comm, symp_fixRow_left, PauliStr.symp_comm (t.stab j),
        ht.destab_stab, h2, h1]
      simp
  stab_herm i := by
    by_cases hi : i = p
    · subst hi
      simp only [Tableau.collapse, ite_true]
      rw [zSigned_mat]
      show (_ • _)ᴴ = _
      rw [Matrix.conjTranspose_smul, Zq_conjTranspose]
      cases b <;> simp
    · simp only [Tableau.collapse, hi, ite_false]
      unfold fixRow
      split
      · rw [PauliStr.mat_mul]
        show (_ * _)ᴴ = _
        rw [Matrix.conjTranspose_mul, (ht.stab_herm p).eq, (ht.stab_herm i).eq,
          (ht.commute_stab p i).eq]
      · exact ht.stab_herm i

/-- **Validity after a measurement.** Every run of a measurement yields a valid tableau. -/
theorem Tableau.Valid.measureZ {t : Tableau n} (ht : t.Valid) (a : Fin n) :
    ∀ r ∈ (t.measureZ (M := WList) a).runs, r.2.2.Valid := by
  intro r hr
  cases hp : t.pivot a with
  | some p =>
    rw [Tableau.measureZ_runs_some hp] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ht.collapse (Tableau.pivot_some hp) false
    · exact ht.collapse (Tableau.pivot_some hp) true
  | none =>
    rw [Tableau.measureZ_runs_none hp, List.mem_singleton] at hr
    subst hr
    exact ht

/-! ## Cost of a measurement -/

/-- **Cost of a measurement.** Every run of a measurement writes at most `2 n (n + 1)` entries. -/
theorem measureZM_cost_le (a : Fin n) (t : Tableau n) :
    ∀ r ∈ ((t.measureZ (M := StateT ℕ WList) a).run 0).runs, r.2.2 ≤ 2 * n * (n + 1) := by
  intro r hr
  cases hp : t.pivot a <;>
  simp only [Tableau.measureZ, hp, WList.runs, StateT.run, bind, StateT.bind, pure, StateT.pure,
    CoinMonad.tick, CoinMonad.coin, StateT.lift, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, zero_add] at hr <;>
  rcases hr with rfl | rfl <;> rfl

end CatCrypt.Quantum.Stabilizer
