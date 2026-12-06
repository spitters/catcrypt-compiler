/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QFT.Offset
public import CatCrypt.Quantum.DeferredMeasurement
public import CatCrypt.Quantum.Optimization.RoutingPerm
public import CatCrypt.Quantum.ZXHeavy
public import CatCryptCore.Quantum.QRealizesMem

/-!
# Parallel composition of circuits

The parallel composition `Circuit.par c₁ c₂` of a circuit on `m` qubits and a circuit
on `k` qubits is the circuit on `m + k` qubits that runs `c₁` on the qubits `[0, m)` and
`c₂` on the qubits `[m, m + k)`. Qubit `0` is the most significant bit of the basis
index (`embedGate1`), so the first factor of the tensor is the register of `c₁`, and
the tensor is the Kronecker product `tensorMatrix` of the ZX calculus, which reads the
basis index of `m + k` qubits as the pair of quotient and remainder by `2 ^ k`.

## Main definitions

* `Circuit.mapGates f c` — the circuit `c` with every gate relabelled along `f`.
* `Circuit.par c₁ c₂` — the parallel composition.
* `tensorUnitary U₁ U₂` — `tensorMatrix U₁ U₂` as an element of the unitary group.

## Main results

* `circuitUnitary_par` — the unitary of `par c₁ c₂` is the tensor of the unitaries.
* `unitaryDenote_par` — `par c₁ c₂` denotes the unitary channel of that tensor.
* `unitaryDenote_par_branch` — on a product state, the denotation of `par c₁ c₂` is
  the tensor of the two denotations.
* `denote_liftQPL` — on a product state, the denotation of `liftQPL k p` is the
  denotation of `p` tensored with the identity on the `k` added qubits.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.UnitaryChannel CatCrypt.Quantum.QFT
open CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.Optimization.RoutingPerm

noncomputable section

namespace CatCrypt.Quantum.QCircuit

variable {m k : ℕ}

/-! ## The tensor of matrices on qubit registers -/

/-- The conjugate transpose of a tensor is the tensor of the conjugate transposes. -/
theorem tensorMatrix_conjTranspose (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (tensorMatrix A B)ᴴ = tensorMatrix Aᴴ Bᴴ := by
  simp only [tensorMatrix_eq_kronecker_submatrix, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker]

/-- The tensor of two unitaries as an element of the unitary group. -/
def tensorUnitary (U₁ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) : Matrix.unitaryGroup (Fin (2 ^ (m + k))) ℂ :=
  ⟨tensorMatrix U₁.val U₂.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorMatrix_conjTranspose,
      tensorMatrix_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp U₁.2, Matrix.mem_unitaryGroup_iff.mp U₂.2,
      tensorMatrix_one_one]⟩

@[simp]
theorem tensorUnitary_val (U₁ : Matrix.unitaryGroup (Fin (2 ^ m)) ℂ)
    (U₂ : Matrix.unitaryGroup (Fin (2 ^ k)) ℂ) :
    (tensorUnitary U₁ U₂).val = tensorMatrix U₁.val U₂.val := rfl

/-- Conjugating a product state by `U ⊗ 1` conjugates the first factor by `U`. -/
theorem tensorMatrix_conj_left (U ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (σ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    tensorMatrix U 1 * tensorMatrix ρ σ * (tensorMatrix U 1)ᴴ = tensorMatrix (U * ρ * Uᴴ) σ := by
  rw [tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_mul, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

/-! ## Padding on the low and the high qubits -/

/-- Padding into the qubits `[0, m)` of `m + k` is the tensor with the identity on the
    right. -/
theorem padMatrix_low (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    padMatrix (show 0 + m ≤ m + k by omega) M = tensorMatrix M (1 : Matrix (Fin (2 ^ k)) _ ℂ) := by
  have hk : m + k - 0 - m = k := by omega
  have hz : ∀ a : Fin (2 ^ 0), a.val = 0 := fun a => by have := a.isLt; simp at this; omega
  have hl : ∀ l : Fin (2 ^ (m + k - 0 - m)), l.val < 2 ^ k := fun l =>
    lt_of_lt_of_eq l.isLt (by rw [hk])
  have hv : ∀ (a : Fin (2 ^ 0)) (x : Fin (2 ^ m)) (l : Fin (2 ^ (m + k - 0 - m))),
      (splitReg (show 0 + m ≤ m + k by omega) ((a, x), l)).val = 2 ^ k * x.val + l.val := by
    intro a x l
    grind [splitReg_val]
  apply ext_splitReg (show 0 + m ≤ m + k by omega)
  intro a x l a' x' l'
  rw [padMatrix_apply, tensorMatrix_apply]
  have haa : a = a' := Fin.ext (by rw [hz a, hz a'])
  simp only [hv, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt (hl _), Nat.mul_add_mod,
    Nat.mod_eq_of_lt (hl _), add_zero, Fin.eta, haa, Matrix.one_apply, Fin.ext_iff,
    ↓reduceIte, one_mul]

/-- Padding into the qubits `[m, m + k)` of `m + k` is the tensor with the identity on
    the left. -/
theorem padMatrix_high (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    padMatrix (show m + k ≤ m + k from le_rfl) M =
      tensorMatrix (1 : Matrix (Fin (2 ^ m)) _ ℂ) M := by
  have hz : ∀ l : Fin (2 ^ (m + k - m - k)), l.val = 0 := fun l => by
    have := lt_of_lt_of_eq l.isLt (by rw [show m + k - m - k = 0 by omega])
    simp at this
    grind
  have hv : ∀ (a : Fin (2 ^ m)) (x : Fin (2 ^ k)) (l : Fin (2 ^ (m + k - m - k))),
      (splitReg (show m + k ≤ m + k from le_rfl) ((a, x), l)).val = 2 ^ k * a.val + x.val := by
    intro a x l
    grind [splitReg_val]
  apply ext_splitReg (show m + k ≤ m + k from le_rfl)
  intro a x l a' x' l'
  rw [padMatrix_apply, tensorMatrix_apply]
  have hll : l = l' := Fin.ext (by rw [hz l, hz l'])
  subst hll
  simp only [Matrix.one_apply, hv, Nat.mul_add_div (Nat.two_pow_pos k),
    Nat.div_eq_of_lt x.isLt, Nat.div_eq_of_lt x'.isLt, add_zero, Fin.ext_iff, ↓reduceIte,
    mul_one, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt x'.isLt, Fin.eta]

/-! ## Relabelled circuits and parallel composition -/

/-- The circuit `c` with every gate relabelled along the qubit map `f`. -/
def Circuit.mapGates {n n' : ℕ} (f : Fin n → Fin n') : Circuit n → Circuit n'
  | .empty => .empty
  | .gate g c => .gate (mapGate f g) (Circuit.mapGates f c)
  | .seq c₁ c₂ => .seq (Circuit.mapGates f c₁) (Circuit.mapGates f c₂)

/-- Parallel composition: `c₁` on the qubits `[0, m)` and `c₂` on the qubits
    `[m, m + k)` of `m + k` qubits. -/
def Circuit.par (c₁ : Circuit m) (c₂ : Circuit k) : Circuit (m + k) :=
  .seq (c₁.mapGates (shiftReg (show 0 + m ≤ m + k by omega)))
    (c₂.mapGates (shiftReg (show m + k ≤ m + k from le_rfl)))

/-- A circuit relabelled into a sub-register realises the padded unitary. -/
theorem circuitUnitary_mapGates_shiftReg {n start len : ℕ} (h : start + len ≤ n)
    (c : Circuit len) :
    circuitUnitary (c.mapGates (shiftReg h)) = padUnitary h (circuitUnitary c) := by
  induction c with
  | empty => exact Subtype.ext (padMatrix_one h).symm
  | gate g c ih =>
    apply Subtype.ext
    simp only [Circuit.mapGates, circuitUnitary, Matrix.UnitaryGroup.mul_val, ih,
      padUnitary_val, gateEmbedding_unitaryGroup, gateEmbedding_mapGate_shiftReg, padMatrix_mul]
  | seq c₁ c₂ ih₁ ih₂ =>
    apply Subtype.ext
    simp only [Circuit.mapGates, circuitUnitary, Matrix.UnitaryGroup.mul_val, ih₁, ih₂,
      padUnitary_val, padMatrix_mul]

/-- The unitary of `par c₁ c₂` is the tensor of the unitaries of `c₁` and `c₂`. -/
theorem circuitUnitary_par (c₁ : Circuit m) (c₂ : Circuit k) :
    circuitUnitary (c₁.par c₂) = tensorUnitary (circuitUnitary c₁) (circuitUnitary c₂) := by
  apply Subtype.ext
  simp only [Circuit.par, circuitUnitary, Matrix.UnitaryGroup.mul_val,
    circuitUnitary_mapGates_shiftReg, padUnitary_val, padMatrix_low, padMatrix_high,
    tensorMatrix_mul, Matrix.one_mul, Matrix.mul_one, tensorUnitary_val]

/-- `par c₁ c₂` denotes the unitary channel of the tensor of the unitaries of `c₁`
    and `c₂`. -/
theorem unitaryDenote_par (c₁ : Circuit m) (c₂ : Circuit k) :
    unitaryDenote (c₁.par c₂) =
      unitaryChannel (tensorUnitary (circuitUnitary c₁) (circuitUnitary c₂)) := by
  rw [unitaryDenote_eq_channel, circuitUnitary_par]

/-- On a product state, the denotation of `par c₁ c₂` is the tensor of the
    denotations of `c₁` and `c₂`. -/
theorem unitaryDenote_par_branch (c₁ : Circuit m) (c₂ : Circuit k)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (σ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (unitaryDenote (c₁.par c₂)).branch () (tensorMatrix ρ σ) =
      tensorMatrix ((unitaryDenote c₁).branch () ρ) ((unitaryDenote c₂).branch () σ) := by
  rw [unitaryDenote_par, unitaryDenote_eq_channel c₁, unitaryDenote_eq_channel c₂]
  change conjugate _ (tensorMatrix ρ σ) = tensorMatrix (conjugate _ ρ) (conjugate _ σ)
  rw [conjugate_apply, conjugate_apply, conjugate_apply, tensorUnitary_val,
    tensorMatrix_conjTranspose, tensorMatrix_mul, tensorMatrix_mul]

end CatCrypt.Quantum.QCircuit

namespace CatCrypt.Quantum.QPL

open CatCrypt.Quantum.QPL.QPL

variable {n k : ℕ} {α : Type}

/-- `liftFin k` is the relabelling into the qubits `[0, n)` of `n + k`. -/
theorem liftFin_eq_shiftReg (i : Fin n) :
    liftFin k i = shiftReg (show 0 + n ≤ n + k by omega) i := by
  grind [liftFin, shiftReg]

/-- `liftGate k` is the relabelling into the qubits `[0, n)` of `n + k`. -/
theorem liftGate_eq_mapGate (g : Gate n) :
    liftGate k g = mapGate (shiftReg (show 0 + n ≤ n + k by omega)) g := by
  cases g <;> simp only [liftGate, mapGate, liftFin_eq_shiftReg]

/-- The embedding of a lifted gate is the embedding of the gate tensored with the
    identity on the added qubits. -/
theorem gateEmbedding_liftGate (g : Gate n) :
    gateEmbedding (liftGate k g) = tensorMatrix (gateEmbedding g) 1 := by
  rw [liftGate_eq_mapGate, gateEmbedding_mapGate_shiftReg, padMatrix_low]

/-- On a product state, the denotation of `liftQPL k p` is the denotation of `p`
    tensored with the identity on the `k` added qubits. -/
theorem denote_liftQPL (p : QPL n α) (a : α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (σ : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    (liftQPL k p).denote.branch a (tensorMatrix ρ σ) = tensorMatrix (p.denote.branch a ρ) σ := by
  induction p generalizing ρ with
  | custom e => exact e.elim
  | ret b =>
    simp only [liftQPL, XQPL.denote, QComp.qpure]
    split_ifs <;> simp [tensorMatrix_zero_left]
  | gate g body ih =>
    simp only [liftQPL, XQPL.denote, QComp.qbind, LinearMap.coe_mk, AddHom.coe_mk, tsum_fintype,
      Fintype.univ_unit, Finset.sum_singleton, denoteGateU, unitaryChannel, conjugate_apply,
      gateEmbedding_unitaryGroup, gateEmbedding_liftGate, tensorMatrix_conj_left, ih]
  | meas i t f iht ihf =>
    simp only [liftQPL, XQPL.denote, QComp.qbind, LinearMap.coe_mk, AddHom.coe_mk, tsum_fintype,
      Fintype.sum_bool, measQubit, Measurement.projectiveMeasure, Measurement.measureOps,
      measQubitPM, liftFin_eq_shiftReg, embedGate1_shiftReg, padMatrix_low,
      tensorMatrix_conj_left, Bool.false_eq_true, ite_true, ite_false, iht, ihf,
      tensorMatrix_add_left]
  | fail => simp [liftQPL, XQPL.denote, QComp.qfail, tensorMatrix_zero_left]

end CatCrypt.Quantum.QPL

namespace CatCrypt.Quantum.ReactiveUC

/-- Relabelling a Kraus map along `e` relabels its Kraus operator. -/
theorem reindexMap_conj {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (K : Matrix A A ℂ) :
    reindexMap e (_root_.Quantum.MatrixMap.conj K) =
      _root_.Quantum.MatrixMap.conj (K.submatrix e.symm e.symm) := by
  refine LinearMap.ext fun ρ => ?_
  simp only [reindexMap_apply, _root_.Quantum.MatrixMap.conj_apply]
  rw [← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm]
  simp

end CatCrypt.Quantum.ReactiveUC
