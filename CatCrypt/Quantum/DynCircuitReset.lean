/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.StabilizerDynCircuit

/-!
# Resetting the qubits of a dynamic circuit

The reset of qubit `i` is the channel `ρ ↦ X P₁ ρ P₁ X† + P₀ ρ P₀`. Its output is annihilated by
the projector `P₁` of qubit `i`, it preserves the trace, and it commutes with the projector `P₁` of
every other qubit. A Hermitian matrix annihilated by `P₁` of every qubit is a multiple of
`|0…0⟩⟨0…0|`, so resetting every qubit before a circuit `k` runs `k` from `|0…0⟩` with the weight
of the trace of the input: the branches of `resets; k` on `ρ` are `tr ρ` times the branches of `k`
on the state of the initial tableau.

## Main definitions

* `DCircuit.resetChan i` — the reset channel of qubit `i`.
* `DCircuit.resetSeq L k` — reset the qubits of `L`, then run `k`.

## Main results

* `DCircuit.reset_branch` — the branches of a reset.
* `DCircuit.proj_one_mul_resetChan` — the output of a reset has qubit `i` in `|0⟩`.
* `DCircuit.eq_trace_smul_single_of_proj_one` — a Hermitian matrix with every qubit in `|0⟩`.
* `DCircuit.resetChanList_finRange` — resetting every qubit maps `ρ` to `tr ρ · |0…0⟩⟨0…0|`.
* `DCircuit.branch_resetSeq_finRange` — resetting every qubit before `k`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity

noncomputable section

namespace CatCrypt.Quantum.DCircuit

open CatCrypt.Quantum.Stabilizer CatCrypt.Quantum.GottesmanKnillMeasure

variable {n m : ℕ}

/-- The projector of qubit `i` onto `|b⟩`. -/
abbrev qproj (i : Fin n) (b : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  embedGate1 n i (QPL.QPL.qubitProj b)

/-- The reset channel of qubit `i`: `ρ ↦ X P₁ ρ P₁ X† + P₀ ρ P₀`. -/
def resetChan (i : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  gateEmbedding (.X i) * (qproj i true * ρ * qproj i true) * (gateEmbedding (.X i))ᴴ
    + qproj i false * ρ * qproj i false

/-- The branches of a reset. -/
theorem reset_branch (i : Fin n) (s s' : CReg m) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (((DCircuit.reset i : DCircuit n m).denoteCP s).toQComp.branch s') ρ
      = if s' = s then resetChan i ρ else 0 := by
  simp only [denoteCP, cpReset, CPComp.toQComp_qbind, cpMeasQubit_toQComp,
    RelationalWP.qbind_branch_eq_sum, Fintype.sum_unique, CPComp.toQComp_qpure, qpure_branch,
    Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, cpGate_toQComp, denoteGateU_branch,
    qpure_unit_branch, measQubit_branch, resetChan]
  rfl

theorem qubitProj_true_mul_pauliX_mul_qubitProj_true :
    QPL.QPL.qubitProj true * Programs.Qubit.pauliX * QPL.QPL.qubitProj true = 0 :=
  QPL.QPL.qubitProj_true_mul_pauliX_mul.1

/-- **The output of a reset has qubit `i` in `|0⟩`.** -/
theorem proj_one_mul_resetChan (i : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    qproj i true * resetChan i ρ = 0 := by
  unfold resetChan
  simp only [gateEmbedding, Matrix.mul_add, ← Matrix.mul_assoc, embedGate1_mul,
    QPL.QPL.qubitProj_true_mul_pauliX_mul.1, QPL.QPL.qubitProj_true_mul_pauliX_mul.2,
    embedGate1_map_zero, Matrix.zero_mul, add_zero]

/-- A reset of qubit `j` commutes with the projector of another qubit on the left. -/
theorem proj_mul_resetChan_of_ne {i j : Fin n} (h : i ≠ j) (b : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    qproj i b * resetChan j ρ = resetChan j (qproj i b * ρ) := by
  have hc : ∀ (G : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      qproj i b * (embedGate1 n j G * R) = embedGate1 n j G * (qproj i b * R) := fun G R => by
    rw [← Matrix.mul_assoc, Optimization.DisjointCommute.embedGate1_disjoint_comm h _ G,
      Matrix.mul_assoc]
  unfold resetChan
  simp only [gateEmbedding, Matrix.mul_add, Matrix.mul_assoc, hc]

theorem trace_resetChan (i : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (resetChan i ρ).trace = ρ.trace := by
  unfold resetChan
  rw [Matrix.trace_add, Matrix.trace_mul_cycle, gateEmbedding_conjTranspose_mul, Matrix.one_mul,
    Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (qproj i false), ← Matrix.trace_add]
  have hsum : qproj i true * qproj i true + qproj i false * qproj i false = 1 := by
    simp only [qproj, embedGate1_mul, QPL.QPL.qubitProj_mul_self, ← embedGate1_map_add,
      add_comm (QPL.QPL.qubitProj true), QPL.QPL.qubitProj_false_add_true, embedGate1_one]
  rw [← Matrix.add_mul, hsum, Matrix.one_mul]

theorem resetChan_isHermitian (i : Fin n) {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hρ : ρ.IsHermitian) : (resetChan i ρ).IsHermitian := by
  have hP : ∀ b, (qproj i b)ᴴ = qproj i b := (QPL.QPL.measQubitPM i).self_adjoint
  unfold resetChan
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP, hρ.eq,
    Matrix.mul_assoc]

/-- **A Hermitian matrix with every qubit in `|0⟩` is a multiple of `|0…0⟩⟨0…0|`.** -/
theorem eq_trace_smul_single_of_proj_one {σ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hσ : σ.IsHermitian) (h : ∀ i, qproj i true * σ = 0) :
    σ = σ.trace • Matrix.single (z0 n) (z0 n) 1 := by
  have h0 : ∀ i, embedGate1 n i ControlledGates.proj0 * σ = σ := fun i => by
    have h1 := h i
    have hs := ControlledGates.embedGate1_proj0_add_proj1 (n := n) i
    calc embedGate1 n i ControlledGates.proj0 * σ
        = (embedGate1 n i ControlledGates.proj0 + embedGate1 n i ControlledGates.proj1) * σ := by
          rw [Matrix.add_mul, show embedGate1 n i ControlledGates.proj1 = qproj i true from rfl,
            h1, add_zero]
      _ = σ := by rw [hs, Matrix.one_mul]
  have hZ : HQPL.zeroProj n * σ = σ := by
    unfold HQPL.zeroProj
    induction (List.finRange n) with
    | nil => simp
    | cons i l ih => rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, h0]
  rw [zeroProj_eq_single] at hZ
  have hZ' : σ * Matrix.single (z0 n) (z0 n) 1 = σ := by
    have := congrArg Matrix.conjTranspose hZ
    rwa [Matrix.conjTranspose_mul, hσ.eq, Matrix.conjTranspose_single, star_one] at this
  have htr : σ.trace = σ (z0 n) (z0 n) := by
    conv_lhs => rw [← hZ]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
  rw [htr]
  ext x y
  conv_lhs => rw [← hZ, ← hZ']
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x = z0 n <;> by_cases hy : y = z0 n <;>
    simp [hx, hy, Finset.sum_ite_eq', eq_comm]

/-! ## Sequences of resets -/

/-- Reset the qubits of `L` in order, then run `k`. -/
def resetSeq (L : List (Fin n)) (k : DCircuit n m) : DCircuit n m :=
  L.foldr (fun i c => .seq (.reset i) c) k

/-- The composite reset channel of the qubits of `L`, the head first. -/
def resetChanList (L : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  L.foldl (fun ρ i => resetChan i ρ) ρ

/-- The branches of a sequence of resets followed by `k`. -/
theorem branch_resetSeq (k : DCircuit n m) (s s' : CReg m) :
    ∀ (L : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      ((resetSeq L k).denoteCP s).toQComp.branch s' ρ
        = (k.denoteCP s).toQComp.branch s' (resetChanList L ρ)
  | [], ρ => rfl
  | i :: L, ρ => by
    show (((DCircuit.seq (.reset i) (resetSeq L k)).denoteCP s).toQComp.branch s') ρ = _
    rw [show (DCircuit.seq (.reset i) (resetSeq L k)).denoteCP s
        = ((DCircuit.reset i : DCircuit n m).denoteCP s).qbind (resetSeq L k).denoteCP from rfl,
      CPComp.toQComp_qbind, RelationalWP.qbind_branch_eq_sum,
      Finset.sum_eq_single s (fun u _ hu => by rw [reset_branch, ite_eq_right hu, map_zero])
        (fun h => absurd (Finset.mem_univ s) h),
      reset_branch, ite_eq_left rfl, branch_resetSeq k s s' L]
    rfl

theorem resetChanList_zero : ∀ L : List (Fin n), resetChanList L 0 = 0
  | [] => rfl
  | i :: L => by
    show resetChanList L (resetChan i 0) = 0
    rw [show resetChan i (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = 0 by simp [resetChan],
      resetChanList_zero L]

theorem proj_mul_resetChanList_of_not_mem {q : Fin n} (b : Bool) :
    ∀ (L : List (Fin n)), q ∉ L → ∀ ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      qproj q b * resetChanList L ρ = resetChanList L (qproj q b * ρ)
  | [], _, _ => rfl
  | i :: L, h, ρ => by
    show qproj q b * resetChanList L (resetChan i ρ) = resetChanList L (resetChan i (qproj q b * ρ))
    rw [proj_mul_resetChanList_of_not_mem b L (fun hq => h (List.mem_cons_of_mem i hq)),
      proj_mul_resetChan_of_ne (fun hq => h (by rw [hq]; exact List.mem_cons_self))]

theorem proj_one_mul_resetChanList :
    ∀ (L : List (Fin n)), L.Nodup → ∀ q ∈ L, ∀ ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      qproj q true * resetChanList L ρ = 0
  | [], _, q, hq, _ => absurd hq List.not_mem_nil
  | i :: L, hL, q, hq, ρ => by
    rw [List.nodup_cons] at hL
    show qproj q true * resetChanList L (resetChan i ρ) = 0
    by_cases hqL : q ∈ L
    · exact proj_one_mul_resetChanList L hL.2 q hqL _
    · have hqi : q = i := by
        rcases List.mem_cons.mp hq with h | h
        · exact h
        · exact absurd h hqL
      subst hqi
      rw [proj_mul_resetChanList_of_not_mem true L hqL, proj_one_mul_resetChan, resetChanList_zero]

theorem trace_resetChanList : ∀ (L : List (Fin n)) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    (resetChanList L ρ).trace = ρ.trace
  | [], _ => rfl
  | i :: L, ρ => by
    show (resetChanList L (resetChan i ρ)).trace = _
    rw [trace_resetChanList L, trace_resetChan]

theorem resetChanList_isHermitian : ∀ (L : List (Fin n)) {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ},
    ρ.IsHermitian → (resetChanList L ρ).IsHermitian
  | [], _, h => h
  | i :: L, _, h => resetChanList_isHermitian L (resetChan_isHermitian i h)

/-- **Resetting every qubit** maps a Hermitian `ρ` to `tr ρ · |0…0⟩⟨0…0|`. -/
theorem resetChanList_finRange {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ : ρ.IsHermitian) :
    resetChanList (List.finRange n) ρ = ρ.trace • (Tableau.init n).state := by
  rw [Tableau.state_init, ← trace_resetChanList (List.finRange n) ρ]
  exact eq_trace_smul_single_of_proj_one (resetChanList_isHermitian _ hρ) fun i =>
    proj_one_mul_resetChanList _ (List.nodup_finRange n) i (List.mem_finRange i) ρ

/-- **Resetting every qubit before `k`** runs `k` from `|0…0⟩`, weighted by the trace of the
    input. -/
theorem branch_resetSeq_finRange (k : DCircuit n m) (s s' : CReg m)
    {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hρ : ρ.IsHermitian) :
    ((resetSeq (List.finRange n) k).denoteCP s).toQComp.branch s' ρ
      = ρ.trace • (k.denoteCP s).toQComp.branch s' (Tableau.init n).state := by
  rw [branch_resetSeq, resetChanList_finRange hρ, map_smul]

end CatCrypt.Quantum.DCircuit
