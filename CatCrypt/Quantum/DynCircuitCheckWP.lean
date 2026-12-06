/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitCheck
public import CatCrypt.Quantum.CSSCode
public import CatCrypt.Quantum.CircuitPar

/-!
# Weakest preconditions of the check gadgets

The `Z`-check gadget `DCircuit.zCheck` of data qubits `qs` with one ancilla, placed on the data
qubits `0, …, n - 1` and the ancilla `n` of `n + 1` qubits, measures the parity `Z(v)` of the
data, `v` the indicator vector of `qs`, and writes the outcome into its classical bit: on a
postcondition `Q ⊗ 1` that ignores the ancilla its weakest precondition is
`(∑ᵣ Πᵣ Q[b ↦ r] Πᵣ) ⊗ 1` with `Πᵣ = (1 ± Z(v)) / 2`, the weakest precondition of the projective
measurement of `Z(v)`. The `X`-check gadget measures `X(v)` the same way. The proof propagates
the operators backward through the gadget: the reset and measurement of the ancilla act on the
ancilla factor, the `CNOT` fan-in is `Π₀ ⊗ 1 + Π₁ ⊗ X` (each `CNOT` conjugates the `Z`-parity
of the data into the ancilla), and the first reset keeps only the `|0⟩⟨0|` block of the
ancilla, whose coefficient selects the outcome on both sides of `Q`.

## Main definitions

* `DCircuit.zPar v r`, `DCircuit.zParPM v` — the projectors `(1 ± Z(v)) / 2` and the projective
  measurement of `Z(v)`.
* `DCircuit.xPar v r`, `DCircuit.xParPM v` — the same for `X(v)`.
* `DCircuit.vecOf qs` — the indicator vector (mod 2) of a list of qubits.

## Main results

* `DCircuit.listMatrix_cnotFan` — the `CNOT` fan-in from the data into the ancilla is
  `Π₀ ⊗ 1 + Π₁ ⊗ X`.
* `DCircuit.wp_measZCheck` — the `Z`-check gadget measures `Z(v)` into its bit.
* `DCircuit.wp_measXCheck` — the `X`-check gadget measures `X(v)` into its bit.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.ControlledGates CatCrypt.Quantum.GottesmanKnill
open CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons shiftReg padMatrix
  embedGate1_shiftReg)
open CatCrypt.Quantum.QPL.QPL (qubitProj qubitProj_conjTranspose qubitProj_mul_self
  qubitProj_false_add_true)
open CatCrypt.Quantum.Programs.Qubit (pauliX pauliZ hadamard)
open CatCrypt.Quantum.QHL (Effect)
open CatCrypt.Quantum.CSSCode
open CatCrypt.Quantum.Measurement (ProjectiveMeasurement projectiveMeasure measureOps)

noncomputable section

namespace CatCrypt.Quantum.DCircuit

variable {n m : ℕ}

/-! ## Operators on data and ancilla -/

/-- `A ⊗ (B + C) = A ⊗ B + A ⊗ C`. -/
theorem tensorMatrix_add_right {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B C : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ) :
    tensorMatrix A (B + C) = tensorMatrix A B + tensorMatrix A C := by
  ext i j
  simp [tensorMatrix_apply, Matrix.add_apply, mul_add]

/-- A one-qubit operator on data qubit `i` of `n + 1` qubits acts on the data factor. -/
theorem embedGate1_castSucc (i : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 (n + 1) (Fin.castSucc i) G = tensorMatrix (embedGate1 n i G) 1 := by
  have h : Fin.castSucc i = shiftReg (show 0 + n ≤ n + 1 by omega) i :=
    Fin.ext (by simp [shiftReg])
  rw [h, embedGate1_shiftReg, CatCrypt.Quantum.QCircuit.padMatrix_low]

/-- A one-qubit operator on the ancilla `n` of `n + 1` qubits acts on the ancilla factor. -/
theorem embedGate1_last (G : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 (n + 1) (Fin.last n) G = tensorMatrix 1 (embedGate1 1 0 G) := by
  have h : Fin.last n = shiftReg (show n + 1 ≤ n + 1 from le_rfl) (0 : Fin 1) :=
    Fin.ext (by simp [shiftReg])
  rw [h, embedGate1_shiftReg, CatCrypt.Quantum.QCircuit.padMatrix_high]

theorem proj0_eq_qubitProj : proj0 = qubitProj false := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem proj1_eq_qubitProj : proj1 = qubitProj true := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ## Parity projectors -/

/-- The sign `+1` for `false` and `-1` for `true`. -/
def sgn (r : Bool) : ℂ := if r then -1 else 1

/-- The projector `(1 ± Z(v)) / 2` onto the data states of `Z`-parity `r`. -/
def zPar (v : Fin n → ZMod 2) (r : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (2 : ℂ)⁻¹ • (1 + sgn r • zOp v)

/-- A one-qubit computational-basis projector is the parity projector of its qubit. -/
theorem embedGate1_qubitProj (q : Fin n) (r : Bool) :
    embedGate1 n q (qubitProj r) = zPar (Pi.single q 1) r := by
  have h2 : qubitProj r = (2 : ℂ)⁻¹ • (1 + sgn r • pauliZ) := by
    cases r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [qubitProj, sgn, pauliZ]
  rw [h2, embedGate1_smul, embedGate1_map_add, embedGate1_one, embedGate1_smul, zPar, zOp_single]

theorem zPar_conjTranspose (v : Fin n → ZMod 2) (r : Bool) : (zPar v r)ᴴ = zPar v r := by
  rw [zPar, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    zOp_conjTranspose]
  cases r <;> simp [sgn]

/-- The product of two parity projectors. -/
theorem zPar_mul_zPar (v w : Fin n → ZMod 2) (r r' : Bool) :
    zPar v r * zPar w r' = (4 : ℂ)⁻¹ • (1 + sgn r • zOp v + sgn r' • zOp w
      + (sgn r * sgn r') • zOp (v + w)) := by
  rw [zPar, zPar, smul_mul_smul_comm, zOp_add]
  congr 1
  · norm_num
  · simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm]
    abel

/-- **Parity of a sum.** `Π₀(v) Π₀(w) + Π₁(v) Π₁(w) = Π₀(v + w)`. -/
theorem zPar_add_false (v w : Fin n → ZMod 2) :
    zPar v false * zPar w false + zPar v true * zPar w true = zPar (v + w) false := by
  rw [zPar_mul_zPar, zPar_mul_zPar, zPar]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  module

/-- **Parity of a sum.** `Π₀(v) Π₁(w) + Π₁(v) Π₀(w) = Π₁(v + w)`. -/
theorem zPar_add_true (v w : Fin n → ZMod 2) :
    zPar v false * zPar w true + zPar v true * zPar w false = zPar (v + w) true := by
  rw [zPar_mul_zPar, zPar_mul_zPar, zPar]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  module

theorem zPar_zero_false : zPar (0 : Fin n → ZMod 2) false = 1 := by
  rw [zPar, zOp_zero]
  simp only [sgn, Bool.false_eq_true, ite_false, one_smul]
  rw [← two_smul ℂ (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), smul_smul]
  norm_num

theorem zPar_zero_true : zPar (0 : Fin n → ZMod 2) true = 0 := by
  rw [zPar, zOp_zero]
  simp [sgn]

theorem zPar_mul_self (v : Fin n → ZMod 2) (r : Bool) : zPar v r * zPar v r = zPar v r := by
  rw [zPar_mul_zPar, add_self_vec, zOp_zero, zPar]
  cases r <;> simp only [sgn, Bool.false_eq_true, ite_false, ite_true] <;> module

theorem zPar_mul_zPar_not (v : Fin n → ZMod 2) (r : Bool) : zPar v r * zPar v (!r) = 0 := by
  rw [zPar_mul_zPar, add_self_vec, zOp_zero]
  cases r <;> simp only [sgn, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false,
    ite_true] <;> module

theorem zPar_false_add_true (v : Fin n → ZMod 2) : zPar v false + zPar v true = 1 := by
  rw [zPar, zPar]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  module

/-- The projective measurement of the parity `Z(v)`. -/
def zParPM (v : Fin n → ZMod 2) : ProjectiveMeasurement (2 ^ n) Bool where
  op := zPar v
  completeness := by
    rw [Fintype.sum_bool]
    simp only [zPar_conjTranspose, zPar_mul_self]
    rw [add_comm, zPar_false_add_true]
  self_adjoint := zPar_conjTranspose v
  idempotent := zPar_mul_self v

/-! ## The `CNOT` fan-in -/

/-- The indicator vector (mod 2) of a list of qubits. -/
def vecOf (qs : List (Fin n)) : Fin n → ZMod 2 := (qs.map fun q => Pi.single q 1).sum

theorem vecOf_cons (q : Fin n) (qs : List (Fin n)) :
    vecOf (q :: qs) = Pi.single q 1 + vecOf qs := by
  simp [vecOf]

/-- The ancilla operator of a one-qubit matrix. -/
abbrev anc (G : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ :=
  embedGate1 1 0 G

/-- A `CNOT` from data qubit `q` into the ancilla. -/
theorem gateEmbedding_cnot_last (q : Fin n) :
    gateEmbedding (Gate.CNOT (Fin.castSucc q) (Fin.last n))
      = tensorMatrix (zPar (Pi.single q 1) false) 1
        + tensorMatrix (zPar (Pi.single q 1) true) (anc pauliX) := by
  have hne : Fin.castSucc q ≠ Fin.last n := Fin.castSucc_ne_last q
  simp only [gateEmbedding, dite_eq_right hne]
  rw [embedGate2_cnot, ctrlMatrix, proj0_eq_qubitProj, proj1_eq_qubitProj, embedGate1_castSucc,
    embedGate1_castSucc, embedGate1_last, embedGate1_qubitProj, embedGate1_qubitProj,
    tensorMatrix_mul, mul_one, one_mul]

/-- **The `CNOT` fan-in.** The `CNOT`s from the data qubits `qs` into the ancilla act as
`Π₀(v) ⊗ 1 + Π₁(v) ⊗ X`, `v` the indicator vector of `qs`. -/
theorem listMatrix_cnotFan (qs : List (Fin n)) :
    listMatrix (qs.map fun q => Gate.CNOT (Fin.castSucc q) (Fin.last n))
      = tensorMatrix (zPar (vecOf qs) false) 1
        + tensorMatrix (zPar (vecOf qs) true) (anc pauliX) := by
  induction qs with
  | nil =>
    rw [List.map_nil, listMatrix_nil, vecOf, List.map_nil, List.sum_nil, zPar_zero_false,
      zPar_zero_true, tensorMatrix_zero_left, add_zero, tensorMatrix_one_one]
  | cons q qs ih =>
    rw [List.map_cons, listMatrix_cons, ih, gateEmbedding_cnot_last, vecOf_cons]
    simp only [add_mul, mul_add, tensorMatrix_mul, embedGate1_mul, mul_one, one_mul,
      CatCrypt.Quantum.GottesmanKnill.pauliX_mul_self, embedGate1_one]
    rw [show ∀ a b c d : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ,
        a + b + (c + d) = (a + d) + (b + c) from fun a b c d => by abel,
      ← tensorMatrix_add_left, ← tensorMatrix_add_left, add_comm (Pi.single q 1),
      zPar_add_false, add_comm (zPar (vecOf qs) true * _), zPar_add_true]

/-- The ancilla factor `Xⁱ` of the fan-in: `1` for `false` and `X` for `true`. -/
def xb (i : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if i then pauliX else 1

/-- The fan-in as a sum over the parity, `∑ᵢ Πᵢ(v) ⊗ Xⁱ`. -/
theorem listMatrix_cnotFan_sum (qs : List (Fin n)) :
    listMatrix (qs.map fun q => Gate.CNOT (Fin.castSucc q) (Fin.last n))
      = ∑ i : Bool, tensorMatrix (zPar (vecOf qs) i) (anc (xb i)) := by
  rw [listMatrix_cnotFan, Fintype.sum_bool]
  simp only [xb, ite_true, Bool.false_eq_true, ite_false, embedGate1_one]
  abel

/-! ## Weakest preconditions of the instruments on the ancilla -/

theorem wpQComp_denoteGateU_val {N : ℕ} (g : Gate N) (Y : Effect (2 ^ N)) :
    (wpQComp (denoteGateU g) fun _ => Y).val = (gateEmbedding g)ᴴ * Y.val * gateEmbedding g :=
  wpQComp_unitaryChannel (gateEmbedding_unitaryGroup g) _

theorem wpQComp_measQubit_val {N : ℕ} (i : Fin N) (Y : Bool → Effect (2 ^ N)) :
    (wpQComp (QPL.QPL.measQubit i) Y).val
      = ∑ r, embedGate1 N i (qubitProj r) * (Y r).val * embedGate1 N i (qubitProj r) := by
  rw [QPL.QPL.measQubit, projectiveMeasure, wpQComp_measureOps]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (embedGate1 N i (qubitProj r))ᴴ * _ * embedGate1 N i (qubitProj r) = _
  rw [embedGate1_conjTranspose, qubitProj_conjTranspose]

theorem wpQComp_cpReset_val {N : ℕ} (i : Fin N) (Y : Effect (2 ^ N)) :
    (wpQComp (cpReset i).toQComp fun _ => Y).val
      = embedGate1 N i (qubitProj false) * Y.val * embedGate1 N i (qubitProj false)
        + embedGate1 N i (qubitProj true) * (embedGate1 N i pauliX * Y.val * embedGate1 N i pauliX)
          * embedGate1 N i (qubitProj true) := by
  rw [cpReset, CPComp.toQComp_qbind, wpQComp_qbind, cpMeasQubit_toQComp, wpQComp_measQubit_val,
    Fintype.sum_bool, add_comm]
  simp only [ite_true, Bool.false_eq_true, ite_false, cpGate_toQComp, CPComp.toQComp_qpure,
    wpQComp_qpure, wpQComp_denoteGateU_val]
  congr 3
  simp only [gateEmbedding, embedGate1_conjTranspose, Programs.Qubit.pauliX_hermitian]

/-- The reset of the ancilla fixes an effect `A ⊗ 1` that ignores it. -/
theorem wpQComp_cpReset_last_val (Y : Effect (2 ^ (n + 1))) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hY : Y.val = tensorMatrix A 1) :
    (wpQComp (cpReset (Fin.last n)).toQComp fun _ => Y).val = tensorMatrix A 1 := by
  rw [wpQComp_cpReset_val, hY]
  simp only [embedGate1_last, tensorMatrix_mul, one_mul, mul_one, embedGate1_mul,
    CatCrypt.Quantum.GottesmanKnill.pauliX_mul_self, qubitProj_mul_self, embedGate1_one]
  rw [← tensorMatrix_add_right, ← embedGate1_map_add, qubitProj_false_add_true, embedGate1_one]

/-- The ancilla coefficient: the `|0⟩⟨0|` entry of `Xⁱ |r⟩⟨r| Xʲ` selects `i = j = r`. -/
theorem xb_qubitProj_xb_apply (i r j : Bool) :
    (xb i * qubitProj r * xb j) 0 0 = if i = r ∧ j = r then 1 else 0 := by
  cases i <;> cases r <;> cases j <;>
    simp [xb, qubitProj, pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first reset keeps the `|0⟩⟨0|` coefficient of the ancilla factor. -/
theorem reset_anc (B : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitProj false * B * qubitProj false + qubitProj true * (pauliX * B * pauliX) * qubitProj true
      = B 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.one_apply] <;>
    simp [qubitProj, pauliX]

theorem xb_conjTranspose (i : Bool) : (xb i)ᴴ = xb i := by
  cases i
  · simp [xb]
  · simp [xb, Programs.Qubit.pauliX_hermitian]

/-- The dual of the reset of the ancilla, as a map on matrices of `n + 1` qubits. -/
def resetDual (Y : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) :
    Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  tensorMatrix 1 (anc (qubitProj false)) * Y * tensorMatrix 1 (anc (qubitProj false))
    + tensorMatrix 1 (anc (qubitProj true))
      * (tensorMatrix 1 (anc pauliX) * Y * tensorMatrix 1 (anc pauliX))
      * tensorMatrix 1 (anc (qubitProj true))

theorem wpQComp_cpReset_last_eq (Y : Effect (2 ^ (n + 1))) :
    (wpQComp (cpReset (Fin.last n)).toQComp fun _ => Y).val = resetDual Y.val := by
  rw [wpQComp_cpReset_val, resetDual]
  simp only [embedGate1_last]

theorem resetDual_sum {ι : Type} (S : Finset ι)
    (f : ι → Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ) :
    resetDual (∑ i ∈ S, f i) = ∑ i ∈ S, resetDual (f i) := by
  simp only [resetDual, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]

/-- The reset of the ancilla on `A ⊗ B` keeps the `|0⟩⟨0|` coefficient of `B`. -/
theorem resetDual_tensor (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    resetDual (tensorMatrix A (anc B)) = tensorMatrix A (anc (B 0 0 • 1)) := by
  rw [resetDual]
  simp only [tensorMatrix_mul, one_mul, mul_one, embedGate1_mul]
  rw [← tensorMatrix_add_right, ← embedGate1_map_add, reset_anc]

/-- An ancilla coefficient `0` or `1`. -/
theorem tensorMatrix_anc_ite (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (p : Prop) [Decidable p] :
    tensorMatrix A (anc ((if p then (1 : ℂ) else 0) • 1))
      = if p then tensorMatrix A 1 else 0 := by
  have h0 : embedGate1 1 0 (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    rw [← zero_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), embedGate1_smul, zero_smul, zero_smul]
  split_ifs
  · simp only [one_smul, anc, embedGate1_one]
  · simp only [zero_smul, anc, h0, tensorMatrix_zero_right]

/-- The fan-in sandwiches a sum of tensors parity by parity. -/
theorem fan_sandwich (v : Fin n → ZMod 2) (A : Bool → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (∑ i : Bool, tensorMatrix (zPar v i) (anc (xb i)))
        * (∑ r : Bool, tensorMatrix (A r) (anc (qubitProj r)))
        * (∑ j : Bool, tensorMatrix (zPar v j) (anc (xb j)))
      = ∑ i : Bool, ∑ r : Bool, ∑ j : Bool,
          tensorMatrix (zPar v i * A r * zPar v j) (anc (xb i * qubitProj r * xb j)) := by
  simp only [Fintype.sum_bool, add_mul, mul_add, tensorMatrix_mul, embedGate1_mul]
  abel

/-- **The `Z`-check gadget.** On `n + 1` qubits with the data on `0, …, n - 1` and the ancilla
`n`, the `Z`-check of the data qubits `qs` with outcome bit `b` maps a postcondition `Q ⊗ 1` to
`(∑ᵣ Πᵣ Q[b ↦ r] Πᵣ) ⊗ 1`: the weakest precondition of the projective measurement of the
parity `Z(v)`, `v` the indicator vector of `qs`, with the outcome written into bit `b`. -/
theorem wp_measZCheck (qs : List (Fin n)) (b : Fin m) (Q : CReg m → Effect (2 ^ n))
    (s : CReg m) :
    wp (zCheck (qs.map Fin.castSucc) (Fin.last n) b) (fun t => liftEffect 1 (Q t) ⊤) s
      = liftEffect 1 (wpQComp (projectiveMeasure (zParPM (vecOf qs)))
          fun r => Q (Function.update s b r)) ⊤ := by
  apply Effect.ext'
  have hM : ∀ t, (wpQComp (QPL.QPL.measQubit (Fin.last n)) fun r =>
      wpQComp (cpReset (Fin.last n)).toQComp fun _ =>
        liftEffect 1 (Q (Function.update t b r)) ⊤).val
      = ∑ r, tensorMatrix (Q (Function.update t b r)).val (anc (qubitProj r)) := by
    intro t
    rw [wpQComp_measQubit_val]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [wpQComp_cpReset_last_val _ (Q (Function.update t b r)).val rfl, embedGate1_last,
      tensorMatrix_mul, tensorMatrix_mul, one_mul, mul_one, mul_one, embedGate1_mul,
      qubitProj_mul_self]
  have hL : (listMatrix ((qs.map Fin.castSucc).map fun q => Gate.CNOT q (Fin.last n)))
      = ∑ i : Bool, tensorMatrix (zPar (vecOf qs) i) (anc (xb i)) := by
    rw [List.map_map]
    exact listMatrix_cnotFan_sum qs
  have hLh : (listMatrix ((qs.map Fin.castSucc).map fun q => Gate.CNOT q (Fin.last n)))ᴴ
      = ∑ i : Bool, tensorMatrix (zPar (vecOf qs) i) (anc (xb i)) := by
    rw [hL, conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CatCrypt.Quantum.QCircuit.tensorMatrix_conjTranspose, zPar_conjTranspose,
      embedGate1_conjTranspose, xb_conjTranspose]
  rw [wp_zCheck, wpQComp_cpReset_last_eq, wp_gates_val, hM s, hLh, hL, fan_sandwich]
  simp only [resetDual_sum, resetDual_tensor, xb_qubitProj_xb_apply, tensorMatrix_anc_ite]
  simp only [liftEffect, EffectAlgebra.top_val, projectiveMeasure, wpQComp_measureOps,
    Fintype.sum_bool]
  simp [zParPM, zPar_conjTranspose, tensorMatrix_add_left, add_comm]

/-! ## The `X`-check gadget -/

/-- The projector `(1 ± X(v)) / 2` onto the data states of `X`-parity `r`. -/
def xPar (v : Fin n → ZMod 2) (r : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (2 : ℂ)⁻¹ • (1 + sgn r • xOp v)

theorem xPar_conjTranspose (v : Fin n → ZMod 2) (r : Bool) : (xPar v r)ᴴ = xPar v r := by
  rw [xPar, conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    xOp_conjTranspose]
  cases r <;> simp [sgn]

theorem xPar_mul_self (v : Fin n → ZMod 2) (r : Bool) : xPar v r * xPar v r = xPar v r := by
  have h : xOp v * xOp v = 1 := xOp_mul_self v
  rw [xPar, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul,
    smul_mul_smul_comm, h]
  cases r <;> simp only [sgn, Bool.false_eq_true, ite_false, ite_true] <;> module

theorem xPar_false_add_true (v : Fin n → ZMod 2) : xPar v false + xPar v true = 1 := by
  rw [xPar, xPar]
  simp only [sgn, Bool.false_eq_true, ite_false, ite_true]
  module

/-- The projective measurement of the parity `X(v)`. -/
def xParPM (v : Fin n → ZMod 2) : ProjectiveMeasurement (2 ^ n) Bool where
  op := xPar v
  completeness := by
    rw [Fintype.sum_bool]
    simp only [xPar_conjTranspose, xPar_mul_self]
    rw [add_comm, xPar_false_add_true]
  self_adjoint := xPar_conjTranspose v
  idempotent := xPar_mul_self v

/-- The Hadamard layer on the qubits `qs`. -/
def hLayer (qs : List (Fin n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  listMatrix (qs.map Gate.H)

theorem hLayer_cons (q : Fin n) (qs : List (Fin n)) :
    hLayer (q :: qs) = hLayer qs * embedGate1 n q hadamard := by
  rw [hLayer, List.map_cons, listMatrix_cons]
  rfl

/-- The Hadamard layer on `qs` commutes with every operator on a qubit outside `qs`. -/
theorem commute_hLayer {q : Fin n} {qs : List (Fin n)} (hq : q ∉ qs)
    (G : Matrix (Fin 2) (Fin 2) ℂ) : Commute (hLayer qs) (embedGate1 n q G) := by
  induction qs with
  | nil => exact Commute.one_left _
  | cons p ps ih =>
    rw [List.mem_cons, not_or] at hq
    rw [hLayer_cons]
    exact (ih hq.2).mul_left (commute_embedGate1 (Or.inl (Ne.symm hq.1)))

theorem vecOf_apply_of_not_mem {q : Fin n} {qs : List (Fin n)} (hq : q ∉ qs) :
    vecOf qs q = 0 := by
  induction qs with
  | nil => simp [vecOf]
  | cons p ps ih =>
    rw [List.mem_cons, not_or] at hq
    rw [vecOf_cons, Pi.add_apply, ih hq.2, Pi.single_eq_of_ne hq.1, add_zero]

/-- **The Hadamard layer.** On distinct qubits `qs` it is a Hermitian involution that conjugates
`Z(v)` to `X(v)`, `v` the indicator vector of `qs`. -/
theorem hLayer_props {qs : List (Fin n)} (hqs : qs.Nodup) :
    (hLayer qs)ᴴ = hLayer qs ∧ hLayer qs * hLayer qs = 1 ∧
      hLayer qs * zOp (vecOf qs) * hLayer qs = xOp (vecOf qs) := by
  induction qs with
  | nil =>
    simp [hLayer, listMatrix_nil, vecOf, xOp_zero, zOp_zero]
  | cons q qs ih =>
    rw [List.nodup_cons] at hqs
    obtain ⟨h1, h2, h3⟩ := ih hqs.2
    have hc := commute_hLayer hqs.1 hadamard
    have hcX : Commute (hLayer qs) (Xq q) := commute_hLayer hqs.1 pauliX
    have hHH : embedGate1 n q hadamard * embedGate1 n q hadamard = 1 := Hq_mul_self q
    have hHv : Commute (embedGate1 n q hadamard) (zOp (vecOf qs)) :=
      commute_pw _ fun i hi => commute_embedGate1 (Or.inl (by
        rintro rfl
        exact hi (vecOf_apply_of_not_mem hqs.1)))
    have hHZH : embedGate1 n q hadamard * Zq q * embedGate1 n q hadamard = Xq q := by
      rw [embedGate1_mul, embedGate1_mul, hadamard_pauliZ_hadamard]
    refine ⟨?_, ?_, ?_⟩
    · rw [hLayer_cons, conjTranspose_mul, h1, embedGate1_conjTranspose,
        CatCrypt.Quantum.QFT.hadamard_conjTranspose, hc.eq]
    · rw [hLayer_cons, mul_assoc, ← mul_assoc (embedGate1 n q hadamard), ← hc.eq, mul_assoc,
        hHH, mul_one, h2]
    · rw [hLayer_cons, vecOf_cons, zOp_add, zOp_single, xOp_add, xOp_single]
      calc hLayer qs * embedGate1 n q hadamard * (Zq q * zOp (vecOf qs))
            * (hLayer qs * embedGate1 n q hadamard)
          = hLayer qs * (embedGate1 n q hadamard * Zq q * embedGate1 n q hadamard)
            * zOp (vecOf qs) * hLayer qs := by
            simp only [mul_assoc]
            rw [hc.eq, ← mul_assoc (zOp (vecOf qs)) (embedGate1 n q hadamard), ← hHv.eq]
            simp only [mul_assoc]
        _ = Xq q * (hLayer qs * zOp (vecOf qs) * hLayer qs) := by
            rw [hHZH, hcX.eq]
            simp only [mul_assoc]
        _ = Xq q * xOp (vecOf qs) := by rw [h3]

/-- The Hadamard layer conjugates the `Z`-parity projectors to the `X`-parity projectors. -/
theorem hLayer_zPar {qs : List (Fin n)} (hqs : qs.Nodup) (r : Bool) :
    hLayer qs * zPar (vecOf qs) r * hLayer qs = xPar (vecOf qs) r := by
  obtain ⟨_, h2, h3⟩ := hLayer_props hqs
  rw [zPar, xPar, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, h2, mul_smul_comm,
    smul_mul_assoc, h3]

/-- Lifting a gate list onto the first `n` of `n + 1` qubits. -/
theorem lift_gates (l : List (Gate n)) :
    ((gates l : DCircuit n m).lift 1) = gates (l.map (QPL.liftGate 1)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    simp only [gates, lift, ih, List.map_cons]

theorem map_liftGate_H (qs : List (Fin n)) :
    (qs.map Gate.H).map (QPL.liftGate 1) = (qs.map Fin.castSucc).map Gate.H := by
  simp only [List.map_map]
  rfl

/-- **The `X`-check gadget.** On `n + 1` qubits with the data on `0, …, n - 1` and the ancilla
`n`, the `X`-check of distinct data qubits `qs` with outcome bit `b` maps a postcondition
`Q ⊗ 1` to `(∑ᵣ Πᵣ Q[b ↦ r] Πᵣ) ⊗ 1` with `Πᵣ = (1 ± X(v)) / 2`: the weakest precondition of the
projective measurement of the parity `X(v)`, with the outcome written into bit `b`. -/
theorem wp_measXCheck {qs : List (Fin n)} (hqs : qs.Nodup) (b : Fin m)
    (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp (xCheck (qs.map Fin.castSucc) (Fin.last n) b) (fun t => liftEffect 1 (Q t) ⊤) s
      = liftEffect 1 (wpQComp (projectiveMeasure (xParPM (vecOf qs)))
          fun r => Q (Function.update s b r)) ⊤ := by
  have hl : ∀ (R : CReg m → Effect (2 ^ n)),
      wp (gates ((qs.map Fin.castSucc).map Gate.H)) (fun t => liftEffect 1 (R t) ⊤)
        = fun t => liftEffect 1 (wp (gates (qs.map Gate.H)) R t) ⊤ := by
    intro R
    funext t
    rw [← map_liftGate_H, ← lift_gates, wp_lift]
  have hz : ∀ (R : CReg m → Effect (2 ^ n)),
      wp (zCheck (qs.map Fin.castSucc) (Fin.last n) b) (fun t => liftEffect 1 (R t) ⊤)
        = fun t => liftEffect 1 (wpQComp (projectiveMeasure (zParPM (vecOf qs)))
            fun r => R (Function.update t b r)) ⊤ := by
    intro R
    funext t
    exact wp_measZCheck qs b R t
  change wp (gates _) (wp (zCheck _ _ _) (wp (gates _) _)) s = _
  rw [hl Q, hz, hl]
  change liftEffect 1 _ ⊤ = liftEffect 1 _ ⊤
  congr 1
  apply Effect.ext'
  obtain ⟨h1, _, _⟩ := hLayer_props hqs
  rw [wp_gates_val]
  simp only [projectiveMeasure, wpQComp_measureOps, wp_gates_val, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (hLayer qs)ᴴ * ((zPar (vecOf qs) r)ᴴ * ((hLayer qs)ᴴ * (Q (Function.update s b r)).val
      * hLayer qs) * zPar (vecOf qs) r) * hLayer qs
    = (xPar (vecOf qs) r)ᴴ * (Q (Function.update s b r)).val * xPar (vecOf qs) r
  rw [h1, zPar_conjTranspose, xPar_conjTranspose, ← hLayer_zPar hqs]
  simp only [mul_assoc]

end CatCrypt.Quantum.DCircuit
