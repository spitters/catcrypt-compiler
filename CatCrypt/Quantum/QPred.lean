/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPL
public import CatCrypt.Quantum.GateUnitarity
public import CatCrypt.Quantum.QCircuit
public import CatCrypt.Quantum.ActsOn
public import CatCrypt.Quantum.ControlledProjections
public import CatCrypt.Quantum.ControlledGates
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# Quantum predicate formulas

The syntax of quantum predicate formulas (QPFs) of Ying, "Quantum Program Verification Needs a
New SAT/SMT Solver" (arXiv 2612.00595), Definition 3.1, over the full register of `n` qubits.

A formula denotes a matrix on `Fin (2 ^ n)`: the atoms `0_q` and `1_q` are the projectors
`|0⟩⟨0|` and `|1⟩⟨1|` on qubit `q` tensored with the identity elsewhere, scalar
multiplication and addition are those of matrices, `A ⊗ B` is the matrix product (defined for
formulas on disjoint qubits, which commute), `[i ▷ j]_q A = (|i⟩⟨j|_q ⊗ I) A (|j⟩⟨i|_q ⊗ I)`,
`U[q̄] A = U† A U` and `M_m[q] A = M_m† A M_m`. The support `qv A` is a set of qubits, and
`WF A` records the side conditions of Definition 3.1.

## Main definitions

* `QPred n`, `qv`, `WF`, `denote` — syntax, support, well-formedness, semantics.
* `Entails`, `Equiv` — the Löwner order on denotations (Definition 4.1).
* `Nomial`, `normalize` — nomials and the additive normal form (Definition 4.2).

## Main results

* `denote_posSemidef_nomial` — a well-formed nomial is positive.
* `denote_normalize` — normalisation preserves the denotation (Theorem 4.1).
* `example41_sum`, `example41_entails` — Example 4.1.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix MatrixOrder ComplexOrder
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.QubitSupport CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.DisjointCommute

noncomputable section

namespace CatCrypt.Quantum

variable {n : ℕ}

/-! ## Syntax -/

/-- Quantum predicate formulas over `n` qubits (Definition 3.1). `shift i j q A` is
    `[i ▷ j]_q A`, `gate g A` is `U[q̄] A` and `meas m q A` is `M_m[q] A` for the
    computational-basis measurement of qubit `q`. -/
inductive QPred (n : ℕ) : Type where
  | zero : Fin n → QPred n
  | one : Fin n → QPred n
  | smul : ℝ → QPred n → QPred n
  | add : QPred n → QPred n → QPred n
  | tensor : QPred n → QPred n → QPred n
  | shift : Bool → Bool → Fin n → QPred n → QPred n
  | gate : Gate n → QPred n → QPred n
  | meas : Bool → Fin n → QPred n → QPred n

namespace QPred

/-- Matrices on the full register of `n` qubits. -/
abbrev Mat (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-! ## Gates, projectors and matrix units -/

/-- The qubits a gate acts on. -/
def wires : Gate n → List (Fin n)
  | .H i => [i]
  | .X i => [i]
  | .Y i => [i]
  | .Z i => [i]
  | .T i => [i]
  | .Tdg i => [i]
  | .S i => [i]
  | .CNOT i j => [i, j]
  | .CZ i j => [i, j]
  | .Rz i _ => [i]
  | .RzQ i _ => [i]

/-- A gate avoids every qubit outside its wires. -/
theorem avoids_of_not_mem {q : Fin n} {g : Gate n} (h : q ∉ wires g) : Avoids q g := by
  cases g <;> simp_all [wires, Avoids, eq_comm]

/-- The one-qubit projector of outcome `m`: `|1⟩⟨1|` for `true`, `|0⟩⟨0|` for `false`. -/
def projB (m : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if m then proj1 else proj0

/-- The matrix unit `|i⟩⟨j|` on one qubit. -/
def ket (i j : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single (if i then 1 else 0) (if j then 1 else 0) 1

/-- The projector `|0⟩⟨0|` is Hermitian. -/
theorem proj0_conjTranspose : proj0ᴴ = proj0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]

/-- The projector `|1⟩⟨1|` is Hermitian. -/
theorem proj1_conjTranspose : proj1ᴴ = proj1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]

/-- The outcome projectors are Hermitian. -/
theorem projB_conjTranspose (m : Bool) : (projB m)ᴴ = projB m := by
  cases m <;> simp [projB, proj0_conjTranspose, proj1_conjTranspose]

/-- The outcome projectors are idempotent. -/
theorem projB_mul_self (m : Bool) : projB m * projB m = projB m := by
  cases m <;> simp [projB, proj0_mul_proj0, proj1_mul_proj1]

/-- The adjoint of `|i⟩⟨j|` is `|j⟩⟨i|`. -/
theorem ket_conjTranspose (i j : Bool) : (ket i j)ᴴ = ket j i := by
  simp [ket, Matrix.conjTranspose_single]

/-- `ket i i` is the projector `projB i`. -/
theorem ket_self (i : Bool) : ket i i = projB i := by
  cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ket, projB, proj0, proj1]

/-- Composition of matrix units: `|i⟩⟨j| |j⟩⟨k| = |i⟩⟨k|`. -/
theorem ket_mul_ket (i j k : Bool) : ket i j * ket j k = ket i k := by
  simp [ket, Matrix.single_mul_single_same]


/-- The qubit variables of a formula. -/
def qv : QPred n → Finset (Fin n)
  | zero q => {q}
  | one q => {q}
  | smul _ A => qv A
  | add A B => qv A ∪ qv B
  | tensor A B => qv A ∪ qv B
  | shift _ _ _ A => qv A
  | gate _ A => qv A
  | meas _ _ A => qv A

/-- The side conditions of Definition 3.1: disjoint supports for `⊗`, and the qubits of a
    shift, gate or measurement lie in the support of the operand. -/
def WF : QPred n → Prop
  | zero _ => True
  | one _ => True
  | smul _ A => WF A
  | add A B => WF A ∧ WF B
  | tensor A B => WF A ∧ WF B ∧ Disjoint (qv A) (qv B)
  | shift _ _ q A => WF A ∧ q ∈ qv A
  | gate g A => WF A ∧ ∀ q ∈ wires g, q ∈ qv A
  | meas _ q A => WF A ∧ q ∈ qv A

/-- The denotation of a formula, a matrix on the full register. -/
def denote : QPred n → Mat n
  | zero q => embedGate1 n q proj0
  | one q => embedGate1 n q proj1
  | smul c A => (c : ℂ) • denote A
  | add A B => denote A + denote B
  | tensor A B => denote A * denote B
  | shift i j q A => embedGate1 n q (ket i j) * denote A * embedGate1 n q (ket j i)
  | gate g A => (gateEmbedding g)ᴴ * denote A * gateEmbedding g
  | meas m q A => embedGate1 n q (projB m) * denote A * embedGate1 n q (projB m)

/-- The matrix acts only on the qubits of a finite set. -/
abbrev Acts (S : Finset (Fin n)) (M : Mat n) : Prop := ActsOn S.toList M

/-- Acting on `S` implies acting on every superset. -/
theorem Acts.mono {S T : Finset (Fin n)} {M : Mat n} (h : Acts S M) (hST : S ⊆ T) :
    Acts T M :=
  ActsOn.mono h fun x hx => by simpa using hST (by simpa using hx)

/-- A one-qubit operator on a qubit of `S` acts only on `S`. -/
theorem acts_embedGate1 {S : Finset (Fin n)} {q : Fin n} (hq : q ∈ S)
    (G : Matrix (Fin 2) (Fin 2) ℂ) : Acts S (embedGate1 n q G) :=
  actsOn_embedGate1 (by simpa using hq) G

/-- A well-formed formula denotes a matrix acting only on its support. -/
theorem acts_denote : ∀ {A : QPred n}, WF A → Acts (qv A) (denote A)
  | zero q, _ => acts_embedGate1 (by simp [qv]) _
  | one q, _ => acts_embedGate1 (by simp [qv]) _
  | smul c A, h => (acts_denote (A := A) h).smul _
  | add A B, h =>
    ((acts_denote h.1).mono Finset.subset_union_left).add
      ((acts_denote h.2).mono Finset.subset_union_right)
  | tensor A B, h =>
    ((acts_denote h.1).mono Finset.subset_union_left).mul
      ((acts_denote h.2.1).mono Finset.subset_union_right)
  | shift i j q A, h =>
    ((acts_embedGate1 h.2 _).mul (acts_denote h.1)).mul (acts_embedGate1 h.2 _)
  | gate g A, h => by
    have hU : Acts (qv A) (gateEmbedding g) :=
      actsOn_gateEmbedding fun q hq => avoids_of_not_mem fun hw => hq (by simpa using h.2 q hw)
    exact (hU.conjTranspose.mul (acts_denote h.1)).mul hU
  | meas m q A, h =>
    ((acts_embedGate1 h.2 _).mul (acts_denote h.1)).mul (acts_embedGate1 h.2 _)

/-- Well-formed formulas with disjoint supports have commuting denotations. -/
theorem commute_denote {A B : QPred n} (hA : WF A) (hB : WF B) (hd : Disjoint (qv A) (qv B)) :
    Commute (denote A) (denote B) :=
  (acts_denote hA).commute (acts_denote hB) fun q hq hq' =>
    Finset.disjoint_left.mp hd (by simpa using hq) (by simpa using hq')

/-- The denotation of a well-formed formula is Hermitian. -/
theorem denote_conjTranspose : ∀ {A : QPred n}, WF A → (denote A)ᴴ = denote A
  | zero q, _ => by simp [denote, embedGate1_conjTranspose, proj0_conjTranspose]
  | one q, _ => by simp [denote, embedGate1_conjTranspose, proj1_conjTranspose]
  | smul c A, h => by
    simp [denote, Matrix.conjTranspose_smul, denote_conjTranspose (A := A) h]
  | add A B, h => by
    simp [denote, Matrix.conjTranspose_add, denote_conjTranspose h.1, denote_conjTranspose h.2]
  | tensor A B, h => by
    simp only [denote, Matrix.conjTranspose_mul, denote_conjTranspose h.1,
      denote_conjTranspose h.2.1]
    exact (commute_denote h.1 h.2.1 h.2.2).eq.symm
  | shift i j q A, h => by
    simp [denote, Matrix.conjTranspose_mul, embedGate1_conjTranspose, ket_conjTranspose,
      denote_conjTranspose h.1, mul_assoc]
  | gate g A, h => by
    simp [denote, Matrix.conjTranspose_mul, denote_conjTranspose h.1, mul_assoc]
  | meas m q A, h => by
    simp [denote, Matrix.conjTranspose_mul, embedGate1_conjTranspose, projB_conjTranspose,
      denote_conjTranspose h.1, mul_assoc]

/-! ## Positivity, entailment and equivalence (Definition 4.1) -/

/-- `|= A`: the denotation of `A` is a positive operator. -/
def Positive (A : QPred n) : Prop := (denote A).PosSemidef

/-- The difference `A - B := A + (-1) B`. -/
def sub (A B : QPred n) : QPred n := add A (smul (-1) B)

/-- `A ⇒ B` iff `|= B - A`. -/
def Entails (A B : QPred n) : Prop := Positive (sub B A)

/-- `A ≡ B` iff `A ⇒ B` and `B ⇒ A`. -/
def Equiv (A B : QPred n) : Prop := Entails A B ∧ Entails B A

/-- The denotation of `A - B` is the difference of the denotations. -/
@[simp] theorem denote_sub (A B : QPred n) : denote (sub A B) = denote A - denote B := by
  simp [sub, denote, sub_eq_add_neg]

/-- Entailment is the Löwner order on denotations. -/
theorem entails_iff_le {A B : QPred n} : Entails A B ↔ denote A ≤ denote B := by
  rw [Matrix.le_iff]; simp [Entails, Positive]

/-- Equivalence is equality of denotations. -/
theorem equiv_iff {A B : QPred n} : Equiv A B ↔ denote A = denote B := by
  simp only [Equiv, entails_iff_le]; exact le_antisymm_iff.symm

/-- Reflexivity of entailment. -/
theorem entails_refl (A : QPred n) : Entails A A := entails_iff_le.2 le_rfl

/-- Transitivity of entailment. -/
theorem entails_trans {A B C : QPred n} (h₁ : Entails A B) (h₂ : Entails B C) : Entails A C :=
  entails_iff_le.2 ((entails_iff_le.1 h₁).trans (entails_iff_le.1 h₂))

/-- Antisymmetry of entailment: mutual entailment is equality of denotations. -/
theorem entails_antisymm {A B : QPred n} (h₁ : Entails A B) (h₂ : Entails B A) :
    denote A = denote B :=
  equiv_iff.1 ⟨h₁, h₂⟩

/-- Modus ponens. -/
theorem positive_of_entails {A B : QPred n} (hA : Positive A) (h : Entails A B) : Positive B := by
  have := hA.add h
  simpa [Positive, Entails] using this

/-- Positivity is entailment from `0`, with `0` realised as `A - A`. -/
theorem positive_iff_entails {A : QPred n} :
    Positive A ↔ Entails (sub A A) A := by
  simp [Entails, Positive]

/-- `|= A - A`. -/
theorem positive_sub_self (A : QPred n) : Positive (sub A A) := by
  simp only [Positive, denote_sub, sub_self]; exact Matrix.PosSemidef.zero

/-- The outcome-`false` projector is `|0⟩⟨0|`. -/
theorem projB_false : projB false = proj0 := by simp [projB]

/-- The outcome-`true` projector is `|1⟩⟨1|`. -/
theorem projB_true : projB true = proj1 := by simp [projB]

/-- A Hermitian idempotent matrix is positive semidefinite. -/
theorem posSemidef_of_idem {P : Mat n} (h₁ : Pᴴ = P) (h₂ : P * P = P) : P.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self P
  rwa [h₁, h₂] at this

/-- The embedded outcome projectors are Hermitian. -/
theorem embed_projB_conjTranspose (q : Fin n) (m : Bool) :
    (embedGate1 n q (projB m))ᴴ = embedGate1 n q (projB m) := by
  rw [embedGate1_conjTranspose, projB_conjTranspose]

/-- The embedded outcome projectors are idempotent. -/
theorem embed_projB_mul_self (q : Fin n) (m : Bool) :
    embedGate1 n q (projB m) * embedGate1 n q (projB m) = embedGate1 n q (projB m) := by
  rw [embedGate1_mul, projB_mul_self]

/-- The embedded outcome projectors are positive semidefinite. -/
theorem posSemidef_embed_projB (q : Fin n) (m : Bool) : (embedGate1 n q (projB m)).PosSemidef :=
  posSemidef_of_idem (embed_projB_conjTranspose q m) (embed_projB_mul_self q m)

/-- `|= 0_q`. -/
theorem positive_zero_atom (q : Fin n) : Positive (zero q) := by
  simpa [Positive, denote, projB_false] using posSemidef_embed_projB q false

/-- `|= 1_q`. -/
theorem positive_one_atom (q : Fin n) : Positive (one q) := by
  simpa [Positive, denote, projB_true] using posSemidef_embed_projB q true

/-! ## Laws for positivity (Proposition 4.1) -/

theorem positive_smul {c : ℝ} (hc : 0 ≤ c) {A : QPred n} (h : Positive A) :
    Positive (smul c A) :=
  Matrix.PosSemidef.smul h (by exact_mod_cast hc)

/-- (+-Intro) -/
theorem positive_add {A B : QPred n} (hA : Positive A) (hB : Positive B) : Positive (add A B) :=
  Matrix.PosSemidef.add hA hB

/-- (⊗-Intro) for well-formed formulas on disjoint qubits. -/
theorem positive_tensor {A B : QPred n} (hA : Positive A) (hB : Positive B) (wA : WF A)
    (wB : WF B) (hd : Disjoint (qv A) (qv B)) : Positive (tensor A B) := by
  have hc := commute_denote wA wB hd
  exact Matrix.nonneg_iff_posSemidef.1
    (hc.mul_nonneg (Matrix.nonneg_iff_posSemidef.2 hA) (Matrix.nonneg_iff_posSemidef.2 hB))

/-- (▷-Intro) -/
theorem positive_shift {A : QPred n} (i j : Bool) (q : Fin n) (h : Positive A) :
    Positive (shift i j q A) := by
  have hX : embedGate1 n q (ket j i) = (embedGate1 n q (ket i j))ᴴ := by
    rw [embedGate1_conjTranspose, ket_conjTranspose]
  change (embedGate1 n q (ket i j) * denote A * embedGate1 n q (ket j i)).PosSemidef
  rw [hX]; exact Matrix.PosSemidef.mul_mul_conjTranspose_same h _

/-- (U-Intro) -/
theorem positive_gate {A : QPred n} (g : Gate n) (h : Positive A) : Positive (gate g A) :=
  Matrix.PosSemidef.conjTranspose_mul_mul_same h _

/-- (M-Intro) -/
theorem positive_meas {A : QPred n} (m : Bool) (q : Fin n) (h : Positive A) :
    Positive (meas m q A) := by
  have := Matrix.PosSemidef.conjTranspose_mul_mul_same h (embedGate1 n q (projB m))
  rwa [embed_projB_conjTranspose] at this

/-- (U-Elim) -/
theorem positive_of_gate {A : QPred n} (g : Gate n) (h : Positive (gate g A)) : Positive A := by
  have h' : (gateEmbedding g * ((gateEmbedding g)ᴴ * denote A * gateEmbedding g) *
      (gateEmbedding g)ᴴ).PosSemidef := Matrix.PosSemidef.mul_mul_conjTranspose_same h _
  have e : gateEmbedding g * ((gateEmbedding g)ᴴ * denote A * gateEmbedding g) *
      (gateEmbedding g)ᴴ = denote A := by
    calc _ = (gateEmbedding g * (gateEmbedding g)ᴴ) * denote A *
          (gateEmbedding g * (gateEmbedding g)ᴴ) := by simp only [mul_assoc]
      _ = _ := by rw [gateEmbedding_mul_conjTranspose, one_mul, mul_one]
  rwa [e] at h'

/-! ## Nomials (Definition 4.2) -/

/-- Nomials: formulas built from the atoms by shift, tensor, gate and measurement. -/
inductive Nomial (n : ℕ) : Type where
  | zero : Fin n → Nomial n
  | one : Fin n → Nomial n
  | shift : Bool → Bool → Fin n → Nomial n → Nomial n
  | tensor : Nomial n → Nomial n → Nomial n
  | gate : Gate n → Nomial n → Nomial n
  | meas : Bool → Fin n → Nomial n → Nomial n

/-- A nomial as a formula. -/
def Nomial.toQPred : Nomial n → QPred n
  | .zero q => QPred.zero q
  | .one q => QPred.one q
  | .shift i j q N => QPred.shift i j q N.toQPred
  | .tensor N M => QPred.tensor N.toQPred M.toQPred
  | .gate g N => QPred.gate g N.toQPred
  | .meas m q N => QPred.meas m q N.toQPred

/-- **Positivity of nomials** (Proposition 4.1, basic certificates and the introduction
    rules): a well-formed nomial is a positive operator. -/
theorem positive_nomial : ∀ (N : Nomial n), WF N.toQPred → Positive N.toQPred
  | .zero q, _ => positive_zero_atom q
  | .one q, _ => positive_one_atom q
  | .shift i j q N, h => positive_shift i j q (positive_nomial N h.1)
  | .tensor N M, h =>
    positive_tensor (positive_nomial N h.1) (positive_nomial M h.2.1) h.1 h.2.1 h.2.2
  | .gate g N, h => positive_gate g (positive_nomial N h.1)
  | .meas m q N, h => positive_meas m q (positive_nomial N h.1)

/-! ## Laws for entailment (Proposition 4.2) -/

theorem entails_add_left {A B : QPred n} (hB : Positive B) : Entails A (add A B) := by
  simpa [Entails, Positive, denote] using hB

/-- (R-Inc) -/
theorem entails_add_right {A B : QPred n} (hA : Positive A) : Entails B (add A B) := by
  simpa [Entails, Positive, denote] using hA

/-- (·-Pre) for a nonnegative coefficient. -/
theorem entails_smul {c : ℝ} (hc : 0 ≤ c) {A B : QPred n} (h : Entails A B) :
    Entails (smul c A) (smul c B) := by
  have := Matrix.PosSemidef.smul (show (denote B - denote A).PosSemidef by
    simpa [Entails, Positive] using h) (show (0 : ℂ) ≤ c by exact_mod_cast hc)
  simpa [Entails, Positive, denote, smul_sub] using this

/-- (+-Pre) -/
theorem entails_add {A B : QPred n} (C : QPred n) (h : Entails A B) :
    Entails (add A C) (add B C) := by
  simpa [Entails, Positive, denote] using h

/-- (U-Pre) -/
theorem entails_gate {A B : QPred n} (g : Gate n) (h : Entails A B) :
    Entails (gate g A) (gate g B) := by
  have := Matrix.PosSemidef.conjTranspose_mul_mul_same (show (denote B - denote A).PosSemidef by
    simpa [Entails, Positive] using h) (gateEmbedding g)
  simpa [Entails, Positive, denote, mul_sub, sub_mul] using this

/-- (▷-Pre) -/
theorem entails_shift {A B : QPred n} (i j : Bool) (q : Fin n) (h : Entails A B) :
    Entails (shift i j q A) (shift i j q B) := by
  have hX : embedGate1 n q (ket j i) = (embedGate1 n q (ket i j))ᴴ := by
    rw [embedGate1_conjTranspose, ket_conjTranspose]
  have := Matrix.PosSemidef.mul_mul_conjTranspose_same (show (denote B - denote A).PosSemidef by
    simpa [Entails, Positive] using h) (embedGate1 n q (ket i j))
  rw [← hX] at this
  simpa [Entails, Positive, denote, mul_sub, sub_mul] using this

/-- (M-Pre) -/
theorem entails_meas {A B : QPred n} (m : Bool) (q : Fin n) (h : Entails A B) :
    Entails (meas m q A) (meas m q B) := by
  have := Matrix.PosSemidef.conjTranspose_mul_mul_same (show (denote B - denote A).PosSemidef by
    simpa [Entails, Positive] using h) (embedGate1 n q (projB m))
  rw [embed_projB_conjTranspose] at this
  simpa [Entails, Positive, denote, mul_sub, sub_mul] using this

/-- (⊗-Pre) for a positive well-formed factor on disjoint qubits. -/
theorem entails_tensor {A B C : QPred n} (h : Entails A B) (hC : Positive C) (wA : WF A)
    (wB : WF B) (wC : WF C) (dA : Disjoint (qv A) (qv C)) (dB : Disjoint (qv B) (qv C)) :
    Entails (tensor A C) (tensor B C) := by
  have hp : Positive (tensor (sub B A) C) :=
    positive_tensor h hC (show WF (sub B A) from ⟨wB, wA⟩) wC
      (show Disjoint (qv B ∪ qv A) (qv C) from Finset.disjoint_union_left.2 ⟨dB, dA⟩)
  simpa [Entails, Positive, denote, sub_mul] using hp

/-! ## Laws for equivalence (Proposition 4.3) -/

theorem equiv_add_comm (A B : QPred n) : Equiv (add A B) (add B A) :=
  equiv_iff.2 (add_comm _ _)

/-- Associativity of `+`. -/
theorem equiv_add_assoc (A B C : QPred n) : Equiv (add (add A B) C) (add A (add B C)) :=
  equiv_iff.2 (add_assoc _ _ _)

/-- `1 A ≡ A`. -/
theorem equiv_smul_one (A : QPred n) : Equiv (smul 1 A) A := equiv_iff.2 (by simp [denote])

/-- `λ (μ A) ≡ (λ μ) A`. -/
theorem equiv_smul_smul (c d : ℝ) (A : QPred n) : Equiv (smul c (smul d A)) (smul (c * d) A) :=
  equiv_iff.2 (by simp only [denote, smul_smul, Complex.ofReal_mul])

/-- `(λ + μ) A ≡ λ A + μ A`. -/
theorem equiv_add_smul (c d : ℝ) (A : QPred n) :
    Equiv (smul (c + d) A) (add (smul c A) (smul d A)) :=
  equiv_iff.2 (by simp [denote, add_smul])

/-- `λ (A + B) ≡ λ A + λ B`. -/
theorem equiv_smul_add (c : ℝ) (A B : QPred n) :
    Equiv (smul c (add A B)) (add (smul c A) (smul c B)) :=
  equiv_iff.2 (by simp [denote, smul_add])

/-- `A - A ≡ 0A`, the zero formula. -/
theorem equiv_sub_self (A : QPred n) : Equiv (sub A A) (smul 0 A) :=
  equiv_iff.2 (by simp [denote])

/-- Commutativity of `⊗` on well-formed formulas with disjoint supports. -/
theorem equiv_tensor_comm {A B : QPred n} (wA : WF A) (wB : WF B) (hd : Disjoint (qv A) (qv B)) :
    Equiv (tensor A B) (tensor B A) :=
  equiv_iff.2 (commute_denote wA wB hd).eq

/-- Associativity of `⊗`. -/
theorem equiv_tensor_assoc (A B C : QPred n) :
    Equiv (tensor (tensor A B) C) (tensor A (tensor B C)) :=
  equiv_iff.2 (mul_assoc _ _ _)

/-- `λ (A ⊗ B) ≡ (λ A) ⊗ B`. -/
theorem equiv_smul_tensor (c : ℝ) (A B : QPred n) :
    Equiv (smul c (tensor A B)) (tensor (smul c A) B) :=
  equiv_iff.2 (by simp [denote])

/-- `λ (A ⊗ B) ≡ A ⊗ (λ B)`. -/
theorem equiv_tensor_smul (c : ℝ) (A B : QPred n) :
    Equiv (smul c (tensor A B)) (tensor A (smul c B)) :=
  equiv_iff.2 (by simp [denote])

/-- `(A + B) ⊗ C ≡ A ⊗ C + B ⊗ C`. -/
theorem equiv_add_tensor (A B C : QPred n) :
    Equiv (tensor (add A B) C) (add (tensor A C) (tensor B C)) :=
  equiv_iff.2 (by simp [denote, add_mul])

/-- `C ⊗ (A + B) ≡ C ⊗ A + C ⊗ B`. -/
theorem equiv_tensor_add (A B C : QPred n) :
    Equiv (tensor C (add A B)) (add (tensor C A) (tensor C B)) :=
  equiv_iff.2 (by simp [denote, mul_add])

/-- `(λ A + μ B) ⊗ C ≡ λ (A ⊗ C) + μ (B ⊗ C)`. -/
theorem equiv_add_smul_tensor (c d : ℝ) (A B C : QPred n) :
    Equiv (tensor (add (smul c A) (smul d B)) C)
      (add (smul c (tensor A C)) (smul d (tensor B C))) :=
  equiv_iff.2 (by simp [denote, add_mul])

/-- (▷-Transitivity) -/
theorem equiv_shift_trans (i j k : Bool) (q : Fin n) (A : QPred n) :
    Equiv (shift i j q (shift j k q A)) (shift i k q A) := by
  refine equiv_iff.2 ?_
  calc denote (shift i j q (shift j k q A))
      = (embedGate1 n q (ket i j) * embedGate1 n q (ket j k)) * denote A *
        (embedGate1 n q (ket k j) * embedGate1 n q (ket j i)) := by
        simp only [denote, mul_assoc]
    _ = denote (shift i k q A) := by
        rw [embedGate1_mul, embedGate1_mul, ket_mul_ket, ket_mul_ket]; rfl

/-! ## Identity laws and the action on atoms -/

/-- `I_q := 0_q + 1_q`. -/
def Iq (q : Fin n) : QPred n := add (zero q) (one q)

/-- Unitality: `I_q` denotes the identity. -/
theorem denote_Iq (q : Fin n) : denote (Iq q) = 1 := by
  simp [Iq, denote, embedGate1_proj0_add_proj1]

/-- (U-Id) -/
theorem denote_gate_Iq (g : Gate n) (q : Fin n) : denote (gate g (Iq q)) = 1 := by
  simp [denote, denote_Iq, gateEmbedding_conjTranspose_mul]

/-- (M-Id) -/
theorem equiv_meas_Iq (q : Fin n) :
    Equiv (add (meas false q (Iq q)) (meas true q (Iq q))) (Iq q) := by
  refine equiv_iff.2 ?_
  simp only [denote, denote_Iq, mul_one, embed_projB_mul_self]
  rw [projB_false, projB_true]
  exact embedGate1_proj0_add_proj1 q

/-- The Pauli `X` matrix is Hermitian. -/
theorem pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]

/-- Pauli `X` exchanges the atoms. -/
theorem denote_gate_X_zero (q : Fin n) : denote (gate (.X q) (zero q)) = denote (one q) := by
  simp only [denote, gateEmbedding, embedGate1_conjTranspose, embedGate1_mul,
    pauliX_conjTranspose, pauliX_proj0_pauliX]

/-- Pauli `X` exchanges the atoms. -/
theorem denote_gate_X_one (q : Fin n) : denote (gate (.X q) (one q)) = denote (zero q) := by
  simp only [denote, gateEmbedding, embedGate1_conjTranspose, embedGate1_mul,
    pauliX_conjTranspose, pauliX_proj1_pauliX]

/-- Measuring outcome `0` leaves `0_q`. -/
theorem denote_meas_zero_zero (q : Fin n) : denote (meas false q (zero q)) = denote (zero q) := by
  simp [denote, projB_false, embedGate1_mul, proj0_mul_proj0]

/-- Measuring outcome `1` annihilates `0_q`. -/
theorem denote_meas_true_zero (q : Fin n) : denote (meas true q (zero q)) = 0 := by
  simp [denote, projB_true, embedGate1_mul, proj1_mul_proj0, embedGate1_map_zero]

/-- Measuring outcome `1` leaves `1_q`. -/
theorem denote_meas_one_one (q : Fin n) : denote (meas true q (one q)) = denote (one q) := by
  simp [denote, projB_true, embedGate1_mul, proj1_mul_proj1]

/-- Measuring outcome `0` annihilates `1_q`. -/
theorem denote_meas_false_one (q : Fin n) : denote (meas false q (one q)) = 0 := by
  simp [denote, projB_false, embedGate1_mul, proj0_mul_proj1, embedGate1_map_zero]

/-! ## Additive normal forms (Definition 4.2, Theorem 4.1) -/

/-- The denotation of an additive normal form `∑ λᵢ Nᵢ`. -/
def sumDenote (l : List (ℝ × Nomial n)) : Mat n :=
  (l.map fun p => (p.1 : ℂ) • denote p.2.toQPred).sum

/-- Unfolding lemma of `sumDenote` at the empty list. -/
@[simp] theorem sumDenote_nil : sumDenote ([] : List (ℝ × Nomial n)) = 0 := rfl

/-- Unfolding lemma of `sumDenote` at a cons. -/
@[simp] theorem sumDenote_cons (p : ℝ × Nomial n) (l : List (ℝ × Nomial n)) :
    sumDenote (p :: l) = (p.1 : ℂ) • denote p.2.toQPred + sumDenote l := by
  simp [sumDenote]

/-- `sumDenote` is additive over concatenation. -/
@[simp] theorem sumDenote_append (l₁ l₂ : List (ℝ × Nomial n)) :
    sumDenote (l₁ ++ l₂) = sumDenote l₁ + sumDenote l₂ := by
  simp [sumDenote]

/-- Scaling every coefficient scales the denotation. -/
theorem sumDenote_map_smul (c : ℝ) (l : List (ℝ × Nomial n)) :
    sumDenote (l.map fun p => (c * p.1, p.2)) = (c : ℂ) • sumDenote l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, sumDenote_cons, ih, Complex.ofReal_mul, mul_smul, smul_add]

/-- Applying a linear conjugation to every nomial applies it to the denotation. -/
theorem sumDenote_map (f : Nomial n → Nomial n) (F : Mat n →ₗ[ℂ] Mat n)
    (h : ∀ N, denote (f N).toQPred = F (denote N.toQPred)) (l : List (ℝ × Nomial n)) :
    sumDenote (l.map fun p => (p.1, f p.2)) = F (sumDenote l) := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, h, map_add]

/-- Tensoring every nomial with `N` multiplies the denotation by `⟦N⟧`. -/
theorem sumDenote_map_tensor (N : Nomial n) (c : ℝ) (l : List (ℝ × Nomial n)) :
    sumDenote (l.map fun r => (c * r.1, Nomial.tensor N r.2)) =
      (c : ℂ) • (denote N.toQPred * sumDenote l) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, sumDenote_cons, ih, Nomial.toQPred, denote, Complex.ofReal_mul,
      mul_smul, smul_add, mul_add, Matrix.mul_smul]

/-- The denotation of the tensor of two normal forms is the product of their denotations. -/
theorem sumDenote_flatMap_tensor (l₁ l₂ : List (ℝ × Nomial n)) :
    sumDenote (l₁.flatMap fun p => l₂.map fun r => (p.1 * r.1, Nomial.tensor p.2 r.2)) =
      sumDenote l₁ * sumDenote l₂ := by
  induction l₁ with
  | nil => simp
  | cons p l ih => simp [List.flatMap_cons, sumDenote_map_tensor, ih, add_mul]

/-- The additive normal form of a formula (Appendix B of the paper): a list of coefficients
    and nomials. -/
def normalize : QPred n → List (ℝ × Nomial n)
  | zero q => [(1, .zero q)]
  | one q => [(1, .one q)]
  | smul c A => (normalize A).map fun p => (c * p.1, p.2)
  | add A B => normalize A ++ normalize B
  | tensor A B =>
    (normalize A).flatMap fun p => (normalize B).map fun r => (p.1 * r.1, .tensor p.2 r.2)
  | shift i j q A => (normalize A).map fun p => (p.1, .shift i j q p.2)
  | gate g A => (normalize A).map fun p => (p.1, .gate g p.2)
  | meas m q A => (normalize A).map fun p => (p.1, .meas m q p.2)

/-- **Theorem 4.1.** Every formula is equivalent to its additive normal form: the denotation
    of `normalize A` is the denotation of `A`. -/
theorem denote_normalize : ∀ A : QPred n, sumDenote (normalize A) = denote A
  | zero q => by simp [normalize, Nomial.toQPred, denote]
  | one q => by simp [normalize, Nomial.toQPred, denote]
  | smul c A => by simp [normalize, sumDenote_map_smul, denote_normalize A, denote]
  | add A B => by simp [normalize, denote_normalize A, denote_normalize B, denote]
  | tensor A B => by
    simp [normalize, sumDenote_flatMap_tensor, denote_normalize A, denote_normalize B, denote]
  | shift i j q A => by
    rw [normalize, sumDenote_map _ ((LinearMap.mulLeft ℂ (embedGate1 n q (ket i j))).comp
      (LinearMap.mulRight ℂ (embedGate1 n q (ket j i)))) (fun N => by
        simp [Nomial.toQPred, denote, mul_assoc]), denote_normalize A]
    simp [denote, mul_assoc]
  | gate g A => by
    rw [normalize, sumDenote_map _ ((LinearMap.mulLeft ℂ (gateEmbedding g)ᴴ).comp
      (LinearMap.mulRight ℂ (gateEmbedding g))) (fun N => by
        simp [Nomial.toQPred, denote, mul_assoc]), denote_normalize A]
    simp [denote, mul_assoc]
  | meas m q A => by
    rw [normalize, sumDenote_map _ ((LinearMap.mulLeft ℂ (embedGate1 n q (projB m))).comp
      (LinearMap.mulRight ℂ (embedGate1 n q (projB m)))) (fun N => by
        simp [Nomial.toQPred, denote, mul_assoc]), denote_normalize A]
    simp [denote, mul_assoc]

/-! ## Example 4.1: an entangled assertion entails a parity assertion -/

theorem ctrl_conjTranspose {c t : Fin n} (hct : c ≠ t) :
    (ctrlMatrix c (embedGate1 n t pauliX))ᴴ = ctrlMatrix c (embedGate1 n t pauliX) := by
  have hX : CommOn c (embedGate1 n t pauliX) := commOn_embedGate1 (Ne.symm hct) _
  simp only [ctrlMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    embedGate1_conjTranspose, proj0_conjTranspose, proj1_conjTranspose, pauliX_conjTranspose]
  rw [← hX proj1]

/-- Action of `CNOT c t` on the atom `0_t`: `CNOT† (I ⊗ 0_t) CNOT = 0_c ⊗ 0_t + 1_c ⊗ 1_t`. -/
theorem cnot_conj_target_proj0 {c t : Fin n} (hct : c ≠ t) :
    (gateEmbedding (.CNOT c t))ᴴ * embedGate1 n t proj0 * gateEmbedding (.CNOT c t) =
      embedGate1 n c proj0 * embedGate1 n t proj0 +
        embedGate1 n c proj1 * embedGate1 n t proj1 := by
  rw [gateEmbedding_CNOT hct, ctrl_conjTranspose hct]
  have hX : CommOn c (embedGate1 n t pauliX) := commOn_embedGate1 (Ne.symm hct) _
  have hb : CommOn c (embedGate1 n t proj0) := commOn_embedGate1 (Ne.symm hct) _
  calc ctrlMatrix c (embedGate1 n t pauliX) * embedGate1 n t proj0 *
        ctrlMatrix c (embedGate1 n t pauliX)
      = branchMatrix c 1 (embedGate1 n t pauliX) * branchMatrix c (embedGate1 n t proj0)
        (embedGate1 n t proj0) * branchMatrix c 1 (embedGate1 n t pauliX) := by
        rw [branchMatrix_self, ctrlMatrix_eq_branchMatrix]
    _ = branchMatrix c (1 * embedGate1 n t proj0 * 1) (embedGate1 n t pauliX *
        embedGate1 n t proj0 * embedGate1 n t pauliX) := by
        rw [branchMatrix_mul (commOn_one c) hX, branchMatrix_mul ((commOn_one c).mul hb)
          (hX.mul hb)]
    _ = _ := by
        rw [branchMatrix, one_mul, mul_one, embedGate1_mul, embedGate1_mul, pauliX_proj0_pauliX]

/-- The sum `E⁺ + E⁻` of the two Bell-state predicates equals `D = P₀₀ + P₁₁`, from the laws
    of linearity, tensor distributivity, unitality and the action of `CNOT` on basis
    projectors. -/
theorem denote_bell_sum {c t : Fin n} (hct : c ≠ t) :
    denote (add (gate (.CNOT c t) (tensor (gate (.H c) (zero c)) (zero t)))
      (gate (.CNOT c t) (tensor (gate (.H c) (one c)) (zero t)))) =
    denote (add (tensor (zero c) (zero t)) (tensor (one c) (one t))) := by
  have hs : (gateEmbedding (.H c))ᴴ * embedGate1 n c proj0 * gateEmbedding (.H c) +
      (gateEmbedding (.H c))ᴴ * embedGate1 n c proj1 * gateEmbedding (.H c) = 1 := by
    rw [← add_mul, ← mul_add, embedGate1_proj0_add_proj1, mul_one,
      gateEmbedding_conjTranspose_mul]
  have h1 : denote (add (gate (.CNOT c t) (tensor (gate (.H c) (zero c)) (zero t)))
      (gate (.CNOT c t) (tensor (gate (.H c) (one c)) (zero t)))) =
      (gateEmbedding (.CNOT c t))ᴴ * (((gateEmbedding (.H c))ᴴ * embedGate1 n c proj0 *
        gateEmbedding (.H c) + (gateEmbedding (.H c))ᴴ * embedGate1 n c proj1 *
        gateEmbedding (.H c)) * embedGate1 n t proj0) * gateEmbedding (.CNOT c t) := by
    simp only [denote, mul_add, add_mul]
  rw [h1, hs, one_mul, cnot_conj_target_proj0 hct]
  simp [denote]

/-- `E⁺ := CNOT[q, r] (H[q] (0_q) ⊗ 0_r)` as a nomial. -/
def bellPlus (c t : Fin n) : Nomial n :=
  .gate (.CNOT c t) (.tensor (.gate (.H c) (.zero c)) (.zero t))

/-- `E⁻ := CNOT[q, r] (H[q] (1_q) ⊗ 0_r)` as a nomial. -/
def bellMinus (c t : Fin n) : Nomial n :=
  .gate (.CNOT c t) (.tensor (.gate (.H c) (.one c)) (.zero t))

/-- `D := P₀₀ + P₁₁`: the two qubits agree. -/
def parity (c t : Fin n) : QPred n :=
  add (tensor (zero c) (zero t)) (tensor (one c) (one t))

/-- `E⁺` is well formed. -/
theorem wf_bellPlus {c t : Fin n} (hct : c ≠ t) : WF (bellPlus c t).toQPred := by
  simp [bellPlus, Nomial.toQPred, WF, qv, wires, hct]

/-- `E⁻` is well formed. -/
theorem wf_bellMinus {c t : Fin n} (hct : c ≠ t) : WF (bellMinus c t).toQPred := by
  simp [bellMinus, Nomial.toQPred, WF, qv, wires, hct]

/-- **Example 4.1**: `E⁺ + E⁻ ≡ D`. -/
theorem equiv_bell_sum {c t : Fin n} (hct : c ≠ t) :
    Equiv (add (bellPlus c t).toQPred (bellMinus c t).toQPred) (parity c t) :=
  equiv_iff.2 (denote_bell_sum hct)

/-- `⟦E⁺⟧ + ⟦E⁻⟧ = ⟦D⟧`. -/
theorem bell_sum_denote {c t : Fin n} (hct : c ≠ t) :
    denote (bellPlus c t).toQPred + denote (bellMinus c t).toQPred = denote (parity c t) := by
  simpa [bellPlus, bellMinus, Nomial.toQPred, denote, parity] using denote_bell_sum hct

/-- **Example 4.1**: `E⁺ ⇒ D`. -/
theorem entails_bellPlus_parity {c t : Fin n} (hct : c ≠ t) :
    Entails (bellPlus c t).toQPred (parity c t) := by
  have hp := positive_nomial _ (wf_bellMinus hct)
  have e : denote (sub (parity c t) (bellPlus c t).toQPred) = denote (bellMinus c t).toQPred := by
    rw [denote_sub, ← bell_sum_denote hct, add_sub_cancel_left]
  unfold Entails Positive
  rw [e]; exact hp

/-- **Example 4.1**: `E⁻ ⇒ D`. -/
theorem entails_bellMinus_parity {c t : Fin n} (hct : c ≠ t) :
    Entails (bellMinus c t).toQPred (parity c t) := by
  have hp := positive_nomial _ (wf_bellPlus hct)
  have e : denote (sub (parity c t) (bellMinus c t).toQPred) = denote (bellPlus c t).toQPred := by
    rw [denote_sub, ← bell_sum_denote hct, add_sub_cancel_right]
  unfold Entails Positive
  rw [e]; exact hp

/-- The ring identity behind `1 - (P₀₀ + P₁₁) = P₀₁ + P₁₀`. -/
theorem sub_sum_eq_cross (a a' b b' : Mat n) (h : (a + a') * (b + b') = 1) :
    1 - (a * b + a' * b') = a * b' + a' * b := by
  calc 1 - (a * b + a' * b') = (a + a') * (b + b') - (a * b + a' * b') := by rw [h]
    _ = a * b' + a' * b := by noncomm_ring

/-- **Example 4.1**: `D ⇒ I`. -/
theorem entails_parity_Iq {c t : Fin n} (hct : c ≠ t) :
    Entails (parity c t) (tensor (Iq c) (Iq t)) := by
  have hd : Disjoint (qv (zero c)) (qv (one t)) := by simp [qv, hct]
  have hd' : Disjoint (qv (one c)) (qv (zero t)) := by simp [qv, hct]
  have hp : Positive (add (tensor (zero c) (one t)) (tensor (one c) (zero t))) :=
    positive_add (positive_tensor (positive_zero_atom c) (positive_one_atom t) trivial trivial hd)
      (positive_tensor (positive_one_atom c) (positive_zero_atom t) trivial trivial hd')
  have h1 : (embedGate1 n c proj0 + embedGate1 n c proj1) *
      (embedGate1 n t proj0 + embedGate1 n t proj1) = 1 := by
    rw [embedGate1_proj0_add_proj1, embedGate1_proj0_add_proj1, mul_one]
  have e : denote (sub (tensor (Iq c) (Iq t)) (parity c t)) =
      denote (add (tensor (zero c) (one t)) (tensor (one c) (zero t))) := by
    simp only [denote_sub, denote, parity, denote_Iq, mul_one]
    exact sub_sum_eq_cross _ _ _ _ h1
  unfold Entails Positive
  rw [e]; exact hp

end QPred

end CatCrypt.Quantum
