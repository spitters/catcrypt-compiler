/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLWPRules
public import CatCrypt.Quantum.TwoLevelGates

/-!
# The reset rule of QPL weakest preconditions

The reset of a qubit (measure it and flip it on outcome `|1⟩`) has, as weakest precondition of a
continuation with weakest precondition `W`, the matrix whose entry at `(x, y)` is
`W (clr x) (clr y)` where `x` and `y` agree on the qubit and `0` where they differ; `clr`
clears the bit of the qubit. Resetting every qubit before a program `k` therefore gives the
scalar effect `W(0…0, 0…0) · 1`: the program is run from `|0…0⟩` whatever the input, and its
acceptance probability is the entry of `W` at the all-zero state.

## Main definitions

* `clearBit q x` — the basis index `x` with the bit of qubit `q` cleared.
* `resetAll n k` — reset every qubit, then run `k`.

## Main results

* `wpQPL_reset_apply` — the entries of the weakest precondition of a reset.
* `wpQPL_resetList_apply` — the same for resets of a list of qubits.
* `wpQPL_resetAll_val` — `wp(resetAll; k, Q) = W(0…0, 0…0) · 1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.QPLWP CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.TwoLevelGates (bitv flip bitv_flip ext_bitv flipPerm flipPerm_apply pmat
  pmat_mul_apply mul_pmat_apply embedGate1_pauliX_eq_pmat gbit_eq_one_iff)
open CatCrypt.Quantum.Optimization.DisjointCommute (gbit)
open CatCrypt.Quantum.QHL (Effect)

noncomputable section

namespace CatCrypt.Quantum.QPLWPReset

variable {n : ℕ} {α : Type}

/-- The basis index `x` with the bit of qubit `q` cleared. -/
def clearBit (q : Fin n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if bitv q x then flip q x else x

theorem bitv_clearBit (q d : Fin n) (x : Fin (2 ^ n)) :
    bitv d (clearBit q x) = if d = q then false else bitv d x := by
  unfold clearBit
  by_cases hb : bitv q x = true
  · simp only [hb, ite_true]
    rw [bitv_flip]
    by_cases hd : d = q
    · subst hd; simp [hb]
    · simp [hd]
  · have hb' : bitv q x = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ite_false]
    by_cases hd : d = q
    · subst hd; simp [hb']
    · simp [hd]

/-- Reset the qubits of the list `L` in order, then run `k`. -/
def resetList (L : List (Fin n)) (k : QPL n α) : QPL n α :=
  L.foldr (fun i acc => QPL.reset i acc) k

/-- **Reset every qubit**, then run `k`. -/
def resetAll (n : ℕ) (k : QPL n α) : QPL n α := resetList (List.finRange n) k

/-- Clear the bits of the qubits of `L`, the head first. -/
def clearList (L : List (Fin n)) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  L.foldl (fun y q => clearBit q y) x

theorem bitv_clearList (d : Fin n) :
    ∀ (L : List (Fin n)) (x : Fin (2 ^ n)),
      bitv d (clearList L x) = if d ∈ L then false else bitv d x
  | [], x => by simp [clearList]
  | q :: L, x => by
    show bitv d (clearList L (clearBit q x)) = _
    rw [bitv_clearList d L, bitv_clearBit]
    by_cases hdq : d = q
    · subst hdq; simp
    · by_cases hdL : d ∈ L <;> simp [hdq, hdL]

/-- **The reset rule**, entrywise. -/
theorem wpQPL_reset_apply (q : Fin n) (k : QPL n α) (Q : α → Effect (2 ^ n))
    (x y : Fin (2 ^ n)) :
    (wpQPL (QPL.reset q k) Q).val x y
      = if bitv q x = bitv q y then (wpQPL k Q).val (clearBit q x) (clearBit q y) else 0 := by
  have hX : gateEmbedding (Gate.X q) = pmat (flipPerm q) := embedGate1_pauliX_eq_pmat q
  have hXh : (gateEmbedding (Gate.X q))ᴴ = pmat (flipPerm q) := by
    rw [show gateEmbedding (Gate.X q) = embedGate1 n q Programs.Qubit.pauliX from rfl,
      GateUnitarity.embedGate1_conjTranspose, Programs.Qubit.pauliX_hermitian,
      embedGate1_pauliX_eq_pmat]
  have hs : ∀ z, (flipPerm q).symm z = flip q z := fun z => by
    rw [Equiv.symm_apply_eq, flipPerm_apply, TwoLevelGates.flip_flip]
  have hd : ∀ (b : Bool) (z : Fin (2 ^ n)),
      QPL.qubitProj b (gbit n q z.val) (gbit n q z.val) = if bitv q z = b then 1 else 0 := by
    intro b z
    by_cases hz : bitv q z = true
    · have h1 := (gbit_eq_one_iff q z).mpr hz
      cases b <;> simp [h1, hz, QPL.qubitProj]
    · have h0 : gbit n q z.val = 0 := by
        rcases Fin.exists_fin_two.mp ⟨gbit n q z.val, rfl⟩ with h | h
        · exact h
        · exact absurd ((gbit_eq_one_iff q z).mp h) hz
      have hz' : bitv q z = false := by simpa using hz
      cases b <;> simp [h0, hz', QPL.qubitProj]
  rw [QPL.reset, wpQPL_meas_val, wpQPL_gate_val, hXh, hX,
    ControlledGates.embedGate1_eq_diagonal _ (QRegister.isDiagonal_qubitProj false),
    ControlledGates.embedGate1_eq_diagonal _ (QRegister.isDiagonal_qubitProj true)]
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, hd, mul_pmat_apply,
    pmat_mul_apply, hs, flipPerm_apply]
  cases hx : bitv q x <;> cases hy : bitv q y <;> simp [clearBit, hx, hy]

/-- The reset rule for a list of qubits. -/
theorem wpQPL_resetList_apply (Q : α → Effect (2 ^ n)) (k : QPL n α) :
    ∀ (L : List (Fin n)) (x y : Fin (2 ^ n)),
      (wpQPL (resetList L k) Q).val x y
        = if ∀ q ∈ L, bitv q x = bitv q y
          then (wpQPL k Q).val (clearList L x) (clearList L y) else 0 := by
  intro L
  induction L with
  | nil => intro x y; simp [resetList, clearList]
  | cons q L ih =>
    intro x y
    show (wpQPL (QPL.reset q (resetList L k)) Q).val x y = _
    rw [wpQPL_reset_apply, ih]
    show _ = if ∀ j ∈ q :: L, bitv j x = bitv j y
      then (wpQPL k Q).val (clearList L (clearBit q x)) (clearList L (clearBit q y)) else 0
    by_cases h1 : bitv q x = bitv q y
    · have hc : (∀ j ∈ L, bitv j (clearBit q x) = bitv j (clearBit q y))
          ↔ (∀ j ∈ q :: L, bitv j x = bitv j y) := by
        constructor
        · intro h j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact h1
          · by_cases hjq : j = q
            · subst hjq; exact h1
            · have := h j hj
              rwa [bitv_clearBit, bitv_clearBit, ite_eq_right hjq, ite_eq_right hjq] at this
        · intro h j hj
          rw [bitv_clearBit, bitv_clearBit]
          split_ifs
          · rfl
          · exact h j (List.mem_cons_of_mem q hj)
      rw [ite_eq_left h1]
      exact if_congr hc rfl rfl
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (h q List.mem_cons_self))]

/-- **Reset every qubit.** The weakest precondition is the scalar effect of the entry of the
    weakest precondition of `k` at the all-zero state. -/
theorem wpQPL_resetAll_val (k : QPL n α) (Q : α → Effect (2 ^ n)) :
    (wpQPL (resetAll n k) Q).val
      = (wpQPL k Q).val ⟨0, Nat.two_pow_pos n⟩ ⟨0, Nat.two_pow_pos n⟩ • 1 := by
  have hz : ∀ (x : Fin (2 ^ n)), clearList (List.finRange n) x = ⟨0, Nat.two_pow_pos n⟩ := by
    intro x
    refine ext_bitv fun d => ?_
    rw [bitv_clearList, ite_eq_left (List.mem_finRange d)]
    simp [bitv]
  ext x y
  rw [resetAll, wpQPL_resetList_apply, hz, hz]
  have hc : (∀ q ∈ List.finRange n, bitv q x = bitv q y) ↔ x = y :=
    ⟨fun h => ext_bitv fun q => h q (List.mem_finRange q), fun h q _ => h ▸ rfl⟩
  rw [if_congr hc rfl rfl]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

end CatCrypt.Quantum.QPLWPReset
