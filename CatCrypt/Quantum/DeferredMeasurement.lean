/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPL
public import CatCrypt.Quantum.LoweringSound
public import CatCryptCore.Quantum.PartialTrace

@[expose] public section

set_option autoImplicit false
set_option linter.dupNamespace false

/-!
# Deferred Measurement Principle

The deferred measurement principle for QPL programs: a measurement of a qubit
followed by a classically controlled continuation equals a CNOT from that qubit to a
fresh ancilla, the continuation controlled on the ancilla, and a measurement (or the
partial trace) of the ancilla at the end.

## The Deferred Measurement Principle (Nielsen & Chuang, Section 4.4)

1. Each `meas i` is replaced by `CNOT(i, ancilla_j)`.
2. Each continuation chosen by the outcome is replaced by the continuation
   controlled on `ancilla_j`.
3. The ancillae are measured at the end, or traced out.

The deferral of a program is the unitary `deferU` on the register and one ancilla
qubit per measurement node; the gate circuit that realises it is
`Deferral.deferCirc` in `DeferredCircuit.lean`.

## Main results

* `QPL.denote_eq_unitaryDenote`, `QPL.denote_eq_toCircuit_unitaryDenote` -- on a
  measurement-free program, `denote` is the unitary-channel semantics of the program
  and of its lowered circuit.
* `Deferral.measThen_branch_eq_deferOne` -- one measurement of qubit `i` followed by
  the unitary `U b` equals, outcome by outcome, the CNOT from `i` to an ancilla in
  `|0⟩`, `U` controlled on the ancilla, a measurement of the ancilla and the partial
  trace `partialTrace₂`; `Deferral.measThen_discard_eq_partialTrace` is the form with
  the outcome discarded.
* `Deferral.deferU_mem_unitaryGroup` -- the deferred unitary of a program, on the
  register and one ancilla qubit per measurement node, is unitary.
* `Deferral.denote_branch_eq_deferU` -- outcome `x` of `p.denote` is the sum of the
  ancilla blocks of `deferU p (ρ ⊗ |0⟩⟨0|) (deferU p)†` over the ancilla
  configurations whose outcome is `x`.
* `Deferral.sum_denote_branch_eq_ancTrace` -- for a program without `fail`, the sum
  over outcomes of `p.denote` is the partial trace over the ancillae.

## References

* Nielsen, Chuang -- QCQI, Section 4.4 (Deferred Measurement Principle)
* Selinger -- Towards a Quantum Programming Language, MSCS 2004
-/

open CatCrypt.Quantum CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.UnitaryChannel CatCrypt.Quantum.Measurement
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.QPLToCircuit
open scoped Matrix ComplexOrder ENNReal

noncomputable section

namespace CatCrypt.Quantum.QPL

variable {n : ℕ} {α : Type}

/-! ## Ancilla Lifting

Gates and qubit indices of the `n`-qubit register lifted to the extended
`(n + k)`-qubit register. -/

/-- Lift a `Fin n` qubit index into `Fin (n + k)` (original qubits sit in
    the first `n` positions of the extended register). -/
def liftFin (k : ℕ) (i : Fin n) : Fin (n + k) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n k)⟩

/-- Lift a gate on `n` qubits to a gate on `n + k` qubits (acting on the same
    physical qubits, ignoring the ancillae). -/
def liftGate (k : ℕ) : Gate n → Gate (n + k)
  | .H i      => .H (liftFin k i)
  | .X i      => .X (liftFin k i)
  | .Y i      => .Y (liftFin k i)
  | .Z i      => .Z (liftFin k i)
  | .T i      => .T (liftFin k i)
  | .Tdg i    => .Tdg (liftFin k i)
  | .S i      => .S (liftFin k i)
  | .CNOT c t => .CNOT (liftFin k c) (liftFin k t)
  | .CZ c t   => .CZ (liftFin k c) (liftFin k t)
  | .Rz i θ   => .Rz (liftFin k i) θ
  | .RzQ i q  => .RzQ (liftFin k i) q

/-- Index of the `j`-th ancilla qubit in the extended `(n + k)` register.
    Ancilla `j` sits at position `n + j`. -/
def ancillaIdx {k : ℕ} (j : Fin k) : Fin (n + k) :=
  ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩

/-! ## Lifting QPL Programs

Lift a QPL program from `n` qubits to `n + k` qubits (gates act on the
original positions; ancilla qubits are untouched). -/

/-- Lift a QPL program from `n` to `n + k` qubits. Gates are lifted;
    measurement indices are lifted; the ancilla qubits are unused. -/
def liftQPL (k : ℕ) : QPL n α → QPL (n + k) α
  | .ret a       => .ret a
  | .gate g body => .gate (liftGate k g) (liftQPL k body)
  | .meas i t f  => .meas (liftFin k i) (liftQPL k t) (liftQPL k f)
  | .fail        => .fail

theorem liftQPL_isMeasFree (k : ℕ) (p : QPL n α) (h : p.isMeasFree) :
    (liftQPL k p).isMeasFree := by
  induction p with
  | custom e => exact e.elim
  | ret _ => exact h
  | gate _ body ih => exact ih h
  | meas _ _ _ => exact absurd h (by simp [XQPL.isMeasFree])
  | fail => exact h

/-! ## Binding measurement-free programs -/

/-- Binding a measurement-free program with a function that always produces
    measurement-free programs gives a measurement-free result. -/
theorem bind_isMeasFree {β : Type} (p : QPL n α) (f : α → QPL n β)
    (hp : p.isMeasFree) (hf : ∀ a, (f a).isMeasFree) :
    (p.bind f).isMeasFree := by
  induction p with
  | custom e => exact e.elim
  | ret a => exact hf a
  | gate _ body ih =>
    simp only [XQPL.bind, XQPL.isMeasFree]
    exact ih hp
  | meas _ _ _ => exact absurd hp (by simp [XQPL.isMeasFree])
  | fail => unfold XQPL.isMeasFree at hp; exact hp

/-! ## Measurement-free programs: denotation and circuit semantics -/

namespace QPL

/-- On a measurement-free program the denotation `denote` is the unitary-channel
    semantics `unitaryDenote`. -/
theorem denote_eq_unitaryDenote (p : QPL n Unit) (h : p.isMeasFree) :
    p.denote = p.unitaryDenote h := by
  induction p with
  | custom e => exact e.elim
  | ret a => cases a; rfl
  | gate g k ih =>
    rw [XQPL.denote_gate, unitaryDenote_gate]
    congr 1
    funext _
    exact ih h
  | meas i kt kf => exact absurd h (by simp [XQPL.isMeasFree])
  | fail => exact absurd h id

/-- On a measurement-free program the denotation `denote` is the channel of the
    lowered circuit `toCircuit`. -/
theorem denote_eq_toCircuit_unitaryDenote (p : QPL n Unit) (h : p.isMeasFree) :
    p.denote = GateUnitarity.unitaryDenote (p.toCircuit h) := by
  rw [toCircuit_unitaryDenote, denote_eq_unitaryDenote]

end QPL

/-! ## Deferred measurement of one qubit

The register of `n` qubits is extended by one ancilla qubit as the second factor of
`Fin (2 ^ n * 2)`. Measuring qubit `i` and continuing with the unitary `U b` on
outcome `b` agrees with the unitary `ctrlAnc U * cnotAnc i` applied to `ρ ⊗ |0⟩⟨0|`
followed by a measurement of the ancilla, outcome by outcome, and followed by the
partial trace over the ancilla, summed over outcomes. -/

namespace Deferral

open CatCrypt.Quantum.TensorProduct CatCrypt.Quantum.PartialTrace

/-- The ancilla flip `X^b`: the identity for `false`, Pauli `X` for `true`. -/
def ancFlip (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ := if b then !![0, 1; 1, 0] else 1

/-- The one-qubit matrix unit `|b⟩⟨b'|`. -/
def ketBra : Bool → Bool → Matrix (Fin 2) (Fin 2) ℂ
  | false, false => !![1, 0; 0, 0]
  | false, true => !![0, 1; 0, 0]
  | true, false => !![0, 0; 1, 0]
  | true, true => !![0, 0; 0, 1]

theorem ancFlip_mul_qubitProj_false_mul (b b' : Bool) :
    ancFlip b * QPL.qubitProj false * (ancFlip b')ᴴ = ketBra b b' := by
  cases b <;> cases b' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ancFlip, QPL.qubitProj, ketBra, Matrix.mul_apply, Fin.sum_univ_two]

theorem qubitProj_mul_ketBra (c b b' : Bool) :
    QPL.qubitProj c * ketBra b b' = if c = b then ketBra b b' else 0 := by
  cases c <;> cases b <;> cases b' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [QPL.qubitProj, ketBra, Matrix.mul_apply, Fin.sum_univ_two]

theorem ketBra_mul_qubitProj (b b' c : Bool) :
    ketBra b b' * QPL.qubitProj c = if b' = c then ketBra b b' else 0 := by
  cases c <;> cases b <;> cases b' <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [QPL.qubitProj, ketBra, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_ketBra (b b' : Bool) : (ketBra b b').trace = if b = b' then 1 else 0 := by
  cases b <;> cases b' <;> simp [ketBra, Matrix.trace, Fin.sum_univ_two]

theorem kronecker_zero_right' {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    A ⊗ₖ (0 : Matrix (Fin d₂) (Fin d₂) ℂ) = 0 := by
  ext i j; simp [kronecker_apply]

/-- The CNOT from qubit `i` to the ancilla: `∑_b P_b ⊗ X^b`, with `P_b` the
    projector of qubit `i` onto `|b⟩`. -/
def cnotAnc (i : Fin n) : Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℂ :=
  ∑ b : Bool, embedGate1 n i (QPL.qubitProj b) ⊗ₖ ancFlip b

/-- The family `U` controlled on the ancilla: `∑_b U b ⊗ |b⟩⟨b|`. -/
def ctrlAnc (U : Bool → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℂ :=
  ∑ b : Bool, U b ⊗ₖ QPL.qubitProj b

/-- The CNOT to an ancilla in `|0⟩` copies the computational-basis value of qubit
    `i`: `CNOT (ρ ⊗ |0⟩⟨0|) CNOT† = ∑_{b,b'} P_b ρ P_b' ⊗ |b⟩⟨b'|`. -/
theorem cnotAnc_conj (i : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    cnotAnc i * (ρ ⊗ₖ QPL.qubitProj false) * (cnotAnc i)ᴴ =
      ∑ b : Bool, ∑ b' : Bool, (embedGate1 n i (QPL.qubitProj b) * ρ *
        embedGate1 n i (QPL.qubitProj b')) ⊗ₖ ketBra b b' := by
  unfold cnotAnc
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [kronecker_mul_kronecker, conjTranspose_kronecker, kronecker_mul_kronecker,
    GateUnitarity.embedGate1_conjTranspose, QPL.qubitProj_conjTranspose,
    ancFlip_mul_qubitProj_false_mul]

/-- Conjugating a matrix unit block by the controlled family selects `U b` on the
    left and `U b'` on the right. -/
theorem ctrlAnc_conj_ketBra (U : Bool → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (b b' : Bool) :
    ctrlAnc U * (X ⊗ₖ ketBra b b') * (ctrlAnc U)ᴴ =
      (U b * X * (U b')ᴴ) ⊗ₖ ketBra b b' := by
  unfold ctrlAnc
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul_sum]
  simp only [kronecker_mul_kronecker, conjTranspose_kronecker, QPL.qubitProj_conjTranspose,
    qubitProj_mul_ketBra, Fintype.sum_bool]
  cases b <;> cases b' <;> simp [kronecker_zero_right', ketBra_mul_qubitProj]

/-- The deferred circuit of one measurement: CNOT from qubit `i` to the ancilla,
    then the continuation `U` controlled on the ancilla. -/
def deferOne (i : Fin n) (U : Bool → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℂ :=
  ctrlAnc U * cnotAnc i

theorem deferOne_conj (i : Fin n) (U : Bool → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    deferOne i U * (ρ ⊗ₖ QPL.qubitProj false) * (deferOne i U)ᴴ =
      ∑ b : Bool, ∑ b' : Bool, (U b * embedGate1 n i (QPL.qubitProj b) * ρ *
        (U b' * embedGate1 n i (QPL.qubitProj b'))ᴴ) ⊗ₖ ketBra b b' := by
  have h : deferOne i U * (ρ ⊗ₖ QPL.qubitProj false) * (deferOne i U)ᴴ =
      ctrlAnc U * (cnotAnc i * (ρ ⊗ₖ QPL.qubitProj false) * (cnotAnc i)ᴴ) *
        (ctrlAnc U)ᴴ := by
    simp only [deferOne, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h, cnotAnc_conj, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [ctrlAnc_conj_ketBra, Matrix.conjTranspose_mul, GateUnitarity.embedGate1_conjTranspose,
    QPL.qubitProj_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Measuring qubit `i` and continuing with `U b` on outcome `b`: the instrument
    whose outcome `b` maps `ρ` to `U b P_b ρ P_b (U b)†`. -/
def measThen (i : Fin n) (U : Bool → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    QComp (2 ^ n) Bool :=
  QComp.qbind (QPL.measQubit i) fun b =>
    QComp.qbind (unitaryChannel (U b)) fun _ => QComp.qpure b

theorem measThen_branch (i : Fin n) (U : Bool → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (c : Bool) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (measThen i U).branch c ρ =
      (U c : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * embedGate1 n i (QPL.qubitProj c) * ρ *
        ((U c : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
          embedGate1 n i (QPL.qubitProj c))ᴴ := by
  show ∑' b, ∑' u : Unit, (QComp.qpure (d := 2 ^ n) b).branch c
      (conjugate (U b : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (embedGate1 n i (QPL.qubitProj b) * ρ * (embedGate1 n i (QPL.qubitProj b))ᴴ)) = _
  simp only [tsum_fintype, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
    QComp.qpure, conjugate_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  cases c <;> simp

/-- **Deferred measurement of one qubit, outcome by outcome.** Measuring qubit `i`
    and continuing with the unitary `U b` yields, on outcome `c`, the state obtained
    by the CNOT from `i` to a fresh ancilla in `|0⟩`, the continuation controlled on
    the ancilla, a measurement of the ancilla with outcome `c`, and the partial trace
    over the ancilla. -/
theorem measThen_branch_eq_deferOne (i : Fin n)
    (U : Bool → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (c : Bool)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (measThen i U).branch c ρ =
      partialTrace₂ ((1 ⊗ₖ QPL.qubitProj c) *
        (deferOne i (fun b => (U b : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) *
          (ρ ⊗ₖ QPL.qubitProj false) *
          (deferOne i (fun b => (U b : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))ᴴ) *
        (1 ⊗ₖ QPL.qubitProj c)) := by
  rw [measThen_branch, deferOne_conj]
  simp only [Fintype.sum_bool]
  cases c <;> simp [Matrix.mul_add, Matrix.add_mul, kronecker_mul_kronecker,
    qubitProj_mul_ketBra, ketBra_mul_qubitProj, kronecker_zero_right',
    partialTrace₂_kronecker, trace_ketBra, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- **Deferred measurement of one qubit, outcomes discarded.** Measuring qubit `i`
    and continuing with the unitary `U b` equals the CNOT from `i` to a fresh
    ancilla in `|0⟩`, the continuation controlled on the ancilla, and the partial
    trace over the ancilla. -/
theorem measThen_discard_eq_partialTrace (i : Fin n)
    (U : Bool → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (QComp.qbind (QPL.measQubit i) fun b => unitaryChannel (U b)).branch () ρ =
      partialTrace₂
        (deferOne i (fun b => (U b : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) *
          (ρ ⊗ₖ QPL.qubitProj false) *
          (deferOne i (fun b => (U b : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))ᴴ) := by
  show ∑' b, conjugate (U b : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (embedGate1 n i (QPL.qubitProj b) * ρ * (embedGate1 n i (QPL.qubitProj b))ᴴ) = _
  rw [deferOne_conj]
  simp [tsum_fintype, conjugate_apply, partialTrace₂_kronecker,
    trace_ketBra, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Deferral

/-! ## Deferred measurement of a program

Every program `p : QPL n α` defers to a unitary `deferU p` on the register
`Fin (2 ^ n) × Anc p`, where the ancilla register `Anc p` holds one `Bool` for each
measurement node of `p`. Each measurement node becomes the CNOT from the measured
qubit to its ancilla (`measRec`) followed by the two continuations controlled on that
ancilla (`ctrlB`). Run on `ρ ⊗ |0⟩⟨0|`, followed by a measurement of the ancilla
register, the configuration `a` read off by `ancOut p a` carries exactly the output
of `p.denote` on that outcome (`denote_branch_eq_deferU`). -/

namespace Deferral

local notation:100 A " ⊗ᵖ " B => Matrix.kroneckerMap (· * ·) A B

variable {α : Type}

/-- The ancilla register of the deferred program: one `Bool` for each measurement
    node, the registers of both branches side by side. -/
def Anc : QPL n α → Type
  | .ret _ => Unit
  | .gate _ k => Anc k
  | .meas _ t f => Bool × Anc t × Anc f
  | .fail => Unit

instance instFintypeAnc : (p : QPL n α) → Fintype (Anc p)
  | .ret _ => inferInstanceAs (Fintype Unit)
  | .gate _ k => instFintypeAnc k
  | .meas _ t f =>
    letI := instFintypeAnc t
    letI := instFintypeAnc f
    inferInstanceAs (Fintype (Bool × Anc t × Anc f))
  | .fail => inferInstanceAs (Fintype Unit)

instance instDecidableEqAnc : (p : QPL n α) → DecidableEq (Anc p)
  | .ret _ => inferInstanceAs (DecidableEq Unit)
  | .gate _ k => instDecidableEqAnc k
  | .meas _ t f =>
    letI := instDecidableEqAnc t
    letI := instDecidableEqAnc f
    inferInstanceAs (DecidableEq (Bool × Anc t × Anc f))
  | .fail => inferInstanceAs (DecidableEq Unit)

/-- The all-`|0⟩` configuration of the ancilla register. -/
def ancZero : (p : QPL n α) → Anc p
  | .ret _ => ()
  | .gate _ k => ancZero k
  | .meas _ t f => (false, ancZero t, ancZero f)
  | .fail => ()

/-- The classical outcome read off an ancilla configuration: the value of the leaf
    reached by following the recorded measurement outcomes, and `none` at `fail`. -/
def ancOut : (p : QPL n α) → Anc p → Option α
  | .ret a, _ => some a
  | .gate _ k, x => ancOut k x
  | .meas _ t f, x => if x.1 then ancOut t x.2.1 else ancOut f x.2.2
  | .fail, _ => none

/-- The flip `|c⟩ ↦ |e ⊕ c⟩` of a `Bool`-indexed ancilla. -/
def boolFlip (e : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun r c => if r = xor e c then 1 else 0

/-- The CNOT from qubit `i` to the first ancilla of `Bool × R`:
    `∑_e P_e ⊗ X^e ⊗ 1`. -/
def measRec (i : Fin n) (R : Type) [Fintype R] [DecidableEq R] :
    Matrix (Fin (2 ^ n) × (Bool × R)) (Fin (2 ^ n) × (Bool × R)) ℂ :=
  ∑ e : Bool, embedGate1 n i (QPL.qubitProj e) ⊗ᵖ (boolFlip e ⊗ᵖ (1 : Matrix R R ℂ))

/-- Two continuations controlled on the first ancilla of `Bool × At × Af`: `Mt` acts
    on the register and `At` when the ancilla is `|1⟩`, `Mf` on the register and `Af`
    when it is `|0⟩`. -/
def ctrlB {S At Af : Type} [DecidableEq At] [DecidableEq Af] (Mt : Matrix (S × At) (S × At) ℂ)
    (Mf : Matrix (S × Af) (S × Af) ℂ) :
    Matrix (S × (Bool × At × Af)) (S × (Bool × At × Af)) ℂ :=
  Matrix.of fun x y =>
    if x.2.1 then
      (if y.2.1 then Mt (x.1, x.2.2.1) (y.1, y.2.2.1) * (if x.2.2.2 = y.2.2.2 then 1 else 0)
        else 0)
    else
      (if y.2.1 then 0
        else Mf (x.1, x.2.2.2) (y.1, y.2.2.2) * (if x.2.2.1 = y.2.2.1 then 1 else 0))

/-- The deferred unitary of a program. -/
def deferU : (p : QPL n α) → Matrix (Fin (2 ^ n) × Anc p) (Fin (2 ^ n) × Anc p) ℂ
  | .ret _ => 1
  | .gate g k => deferU k * (gateEmbedding g ⊗ᵖ (1 : Matrix (Anc k) (Anc k) ℂ))
  | .meas i t f => ctrlB (deferU t) (deferU f) * measRec i (Anc t × Anc f)
  | .fail => 1

/-! ### Unitarity -/

theorem ctrlB_mul {S At Af : Type} [Fintype S] [Fintype At] [Fintype Af]
    [DecidableEq At] [DecidableEq Af]
    (Mt Nt : Matrix (S × At) (S × At) ℂ) (Mf Nf : Matrix (S × Af) (S × Af) ℂ) :
    ctrlB Mt Mf * ctrlB Nt Nf = ctrlB (Mt * Nt) (Mf * Nf) := by
  ext ⟨s, b, xt, xf⟩ ⟨s', b', yt, yf⟩
  cases b <;> cases b' <;>
    simp [ctrlB, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, ite_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem ctrlB_conjTranspose {S At Af : Type} [DecidableEq At] [DecidableEq Af]
    (Mt : Matrix (S × At) (S × At) ℂ) (Mf : Matrix (S × Af) (S × Af) ℂ) :
    (ctrlB Mt Mf)ᴴ = ctrlB Mtᴴ Mfᴴ := by
  ext ⟨s, b, xt, xf⟩ ⟨s', b', yt, yf⟩
  cases b <;> cases b' <;> simp [ctrlB, Matrix.conjTranspose_apply] <;> split_ifs <;> simp_all

theorem ctrlB_one {S At Af : Type} [DecidableEq S] [DecidableEq At] [DecidableEq Af] :
    ctrlB (1 : Matrix (S × At) (S × At) ℂ) (1 : Matrix (S × Af) (S × Af) ℂ) = 1 := by
  ext ⟨s, b, xt, xf⟩ ⟨s', b', yt, yf⟩
  cases b <;> cases b' <;> simp [ctrlB, Matrix.one_apply] <;> split_ifs <;> simp_all

theorem boolFlip_mul_conjTranspose (e : Bool) : boolFlip e * (boolFlip e)ᴴ = 1 := by
  cases e <;> ext r c <;> cases r <;> cases c <;>
    simp [boolFlip, Matrix.mul_apply]

theorem qubitProj_embed_mul (i : Fin n) (e e' : Bool) :
    embedGate1 n i (QPL.qubitProj e) * embedGate1 n i (QPL.qubitProj e') =
      if e = e' then embedGate1 n i (QPL.qubitProj e) else 0 := by
  rw [GateUnitarity.embedGate1_mul]
  have h0 : embedGate1 n i (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext r c; simp only [embedGate1, Matrix.of_apply, Matrix.zero_apply]; split_ifs <;> rfl
  cases e <;> cases e'
  · rw [QPL.qubitProj_mul_self]; rfl
  · rw [ite_eq_right (by decide), ← h0]; congr 1
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [QPL.qubitProj, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [ite_eq_right (by decide), ← h0]; congr 1
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [QPL.qubitProj, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [QPL.qubitProj_mul_self]; rfl

/-- The two projectors of qubit `i` sum to the identity. -/
theorem embedGate1_qubitProj_add (i : Fin n) :
    embedGate1 n i (QPL.qubitProj true) + embedGate1 n i (QPL.qubitProj false) = 1 := by
  have h := (QPL.measQubitPM i).completeness
  rw [Fintype.sum_bool] at h
  simpa [QPL.measQubitPM, GateUnitarity.embedGate1_conjTranspose, QPL.qubitProj_conjTranspose,
    GateUnitarity.embedGate1_mul, QPL.qubitProj_mul_self] using h

theorem measRec_mul_conjTranspose (i : Fin n) (R : Type) [Fintype R] [DecidableEq R] :
    measRec i R * (measRec i R)ᴴ = 1 := by
  unfold measRec
  rw [Matrix.conjTranspose_sum, Finset.sum_mul_sum]
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    GateUnitarity.embedGate1_conjTranspose, QPL.qubitProj_conjTranspose,
    qubitProj_embed_mul, Matrix.conjTranspose_one, Matrix.mul_one, Fintype.sum_bool,
    boolFlip_mul_conjTranspose, Matrix.one_kronecker_one]
  simp only [Bool.false_eq_true, ite_false, ite_true, Matrix.zero_kronecker, zero_add]
  simp only [Bool.true_eq_false, ite_false, Matrix.zero_kronecker, add_zero,
    ← Matrix.add_kronecker, embedGate1_qubitProj_add, Matrix.one_kronecker_one]

theorem mul_mul_conjTranspose_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {V W : Matrix ι ι ℂ} (hV : V * Vᴴ = 1) (hW : W * Wᴴ = 1) : V * W * (V * W)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW, Matrix.one_mul, hV]

theorem deferU_mul_conjTranspose : (p : QPL n α) → deferU p * (deferU p)ᴴ = 1
  | .ret _ => by simp [deferU]
  | .gate g k => by
    have hg : gateEmbedding g * (gateEmbedding g)ᴴ = 1 :=
      mul_eq_one_comm.mp (GateUnitarity.gateEmbedding_conjTranspose_mul g)
    have hk : (gateEmbedding g ⊗ᵖ (1 : Matrix (Anc k) (Anc k) ℂ)) *
        (gateEmbedding g ⊗ᵖ (1 : Matrix (Anc k) (Anc k) ℂ))ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        hg, Matrix.mul_one, Matrix.one_kronecker_one]
    exact mul_mul_conjTranspose_eq_one (deferU_mul_conjTranspose k) hk
  | .meas i t f => by
    have hc : ctrlB (deferU t) (deferU f) * (ctrlB (deferU t) (deferU f))ᴴ = 1 := by
      rw [ctrlB_conjTranspose, ctrlB_mul, deferU_mul_conjTranspose t,
        deferU_mul_conjTranspose f, ctrlB_one]
    exact mul_mul_conjTranspose_eq_one hc (measRec_mul_conjTranspose i _)
  | .fail => by simp [deferU]

/-- The deferred unitary of a program is unitary. -/
theorem deferU_mem_unitaryGroup (p : QPL n α) :
    deferU p ∈ Matrix.unitaryGroup (Fin (2 ^ n) × Anc p) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact deferU_mul_conjTranspose p

/-! ### Kraus operators of the deferred unitary -/

section Kraus

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]

/-- The isometry `|s⟩ ↦ |s⟩ ⊗ |z⟩` of the register into register and ancilla. -/
def ancEmbed (z : A) : Matrix (S × A) S ℂ :=
  Matrix.of fun x s => if x = (s, z) then 1 else 0

/-- The block `⟨a| M |a⟩` of `M` at the ancilla configuration `a`: the unnormalised
    register state after a computational-basis measurement of the ancilla with
    outcome `a`. -/
def ancBlock (a : A) (M : Matrix (S × A) (S × A) ℂ) : Matrix S S ℂ :=
  M.submatrix (fun s => (s, a)) (fun s => (s, a))

/-- The Kraus operator `⟨a| V |z⟩` of `V` for the ancilla input `z` and the ancilla
    outcome `a`. -/
def krausOf (V : Matrix (S × A) (S × A) ℂ) (z a : A) : Matrix S S ℂ :=
  Matrix.of fun s s' => V (s, a) (s', z)

omit [Fintype A] in
/-- `ancEmbed z ρ (ancEmbed z)†` is `ρ ⊗ |z⟩⟨z|`. -/
theorem ancEmbed_conj (z : A) (ρ : Matrix S S ℂ) :
    ancEmbed z * ρ * (ancEmbed z)ᴴ =
      ρ ⊗ᵖ (Matrix.of fun a b : A => if a = z ∧ b = z then (1 : ℂ) else 0) := by
  ext ⟨s, a⟩ ⟨s', b⟩
  simp only [ancEmbed, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Prod.mk.injEq]
  by_cases ha : a = z <;> by_cases hb : b = z <;> simp [ha, hb]

/-- The ancilla block of `V (ρ ⊗ |z⟩⟨z|) V†` at `a` is `K ρ K†` for the Kraus
    operator `K = ⟨a| V |z⟩`. -/
theorem ancBlock_conj (V : Matrix (S × A) (S × A) ℂ) (z a : A) (ρ : Matrix S S ℂ) :
    ancBlock a (V * (ancEmbed z * ρ * (ancEmbed z)ᴴ) * Vᴴ) =
      krausOf V z a * ρ * (krausOf V z a)ᴴ := by
  have hK : krausOf V z a = (V * ancEmbed z).submatrix (fun s => (s, a)) id := by
    ext s s'
    simp [krausOf, ancEmbed, Matrix.mul_apply]
  have h : V * (ancEmbed z * ρ * (ancEmbed z)ᴴ) * Vᴴ =
      (V * ancEmbed (S := S) z) * ρ * (V * ancEmbed (S := S) z)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hK, ancBlock, h, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.conjTranspose_submatrix]
  rfl

omit [DecidableEq S] in
theorem krausOf_mul_kronecker (V : Matrix (S × A) (S × A) ℂ) (U : Matrix S S ℂ) (z a : A) :
    krausOf (V * (U ⊗ᵖ (1 : Matrix A A ℂ))) z a = krausOf V z a * U := by
  ext s s'
  simp [krausOf, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

end Kraus

theorem krausOf_ctrlB_measRec {At Af : Type} [Fintype At] [Fintype Af] [DecidableEq At]
    [DecidableEq Af] (i : Fin n) (Vt : Matrix (Fin (2 ^ n) × At) (Fin (2 ^ n) × At) ℂ)
    (Vf : Matrix (Fin (2 ^ n) × Af) (Fin (2 ^ n) × Af) ℂ) (zt at' : At) (zf af : Af)
    (b : Bool) :
    krausOf (ctrlB Vt Vf * measRec i (At × Af)) (false, zt, zf) (b, at', af) =
      if b then (if af = zf then krausOf Vt zt at' * embedGate1 n i (QPL.qubitProj true)
        else 0)
      else (if at' = zt then krausOf Vf zf af * embedGate1 n i (QPL.qubitProj false)
        else 0) := by
  cases b <;> ext s s' <;> by_cases haf : af = zf <;> by_cases hat : at' = zt <;>
    simp [haf, hat, krausOf, ctrlB, measRec, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, boolFlip]

/-! ### Correctness of the deferral -/

open Classical in
/-- The Kraus form of the denotation: outcome `x` of `p.denote` on `ρ` is the sum of
    `K_a ρ K_a†` over the ancilla configurations `a` with outcome `x`, where
    `K_a = ⟨a| deferU p |0⟩`. -/
theorem denote_branch_eq_kraus (p : QPL n α) (x : α) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    p.denote.branch x ρ = ∑ a : Anc p, if ancOut p a = some x then
      krausOf (deferU p) (ancZero p) a * ρ * (krausOf (deferU p) (ancZero p) a)ᴴ else 0 := by
  induction p generalizing ρ with
  | custom e => exact e.elim
  | ret y =>
    have h1 : ∀ a : Anc (XQPL.ret y : QPL n α),
        krausOf (deferU (XQPL.ret y : QPL n α)) (ancZero _) a = 1 := by
      intro a; ext s s'
      show (1 : Matrix (Fin (2 ^ n) × Unit) (Fin (2 ^ n) × Unit) ℂ) (s, a) (s', ()) =
        (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) s s'
      cases a
      simp [Matrix.one_apply]
    simp only [h1]
    show (QComp.qpure (d := 2 ^ n) y).branch x ρ =
      ∑ _a : Unit, if some y = some x then 1 * ρ * (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ
        else 0
    by_cases h : x = y <;> simp [QComp.qpure, h, eq_comm]
  | gate g k ih =>
    rw [XQPL.denote_gate]
    show ∑' u : Unit, k.denote.branch x ((GateUnitarity.denoteGateU g).branch u ρ) = _
    rw [tsum_fintype, Fintype.univ_unit, Finset.sum_singleton]
    show k.denote.branch x (gateEmbedding g * ρ * (gateEmbedding g)ᴴ) = _
    rw [ih]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = if ancOut k a = some x then
      krausOf (deferU k * (gateEmbedding g ⊗ᵖ (1 : Matrix (Anc k) (Anc k) ℂ))) (ancZero k) a *
        ρ * (krausOf (deferU k * (gateEmbedding g ⊗ᵖ (1 : Matrix (Anc k) (Anc k) ℂ)))
          (ancZero k) a)ᴴ else 0
    rw [krausOf_mul_kronecker]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  | meas i t f iht ihf =>
    rw [XQPL.denote_meas]
    show ∑' b : Bool, (if b then t.denote else f.denote).branch x
      (embedGate1 n i (QPL.qubitProj b) * ρ * (embedGate1 n i (QPL.qubitProj b))ᴴ) = _
    rw [tsum_fintype, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [iht, ihf]
    show _ = ∑ a : Bool × Anc t × Anc f, if (if a.1 then ancOut t a.2.1 else ancOut f a.2.2) =
        some x then krausOf (ctrlB (deferU t) (deferU f) * measRec i (Anc t × Anc f))
          (false, ancZero t, ancZero f) a * ρ *
        (krausOf (ctrlB (deferU t) (deferU f) * measRec i (Anc t × Anc f))
          (false, ancZero t, ancZero f) a)ᴴ else 0
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, krausOf_ctrlB_measRec, ite_true,
      Bool.false_eq_true, ite_false]
    have hsq : ∀ (c : Prop) [Decidable c] (K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        (if c then K else 0) * ρ * (if c then K else 0)ᴴ = if c then K * ρ * Kᴴ else 0 := by
      intro c _ K; split_ifs <;> simp
    simp only [hsq]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (ancZero f) (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single (ancZero t) (fun b _ hb => by simp [hb])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [ite_true, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  | fail =>
    show (QComp.qfail : QComp (2 ^ n) α).branch x ρ = ∑ a : Unit, _
    simp [QComp.qfail, ancOut]

open Classical in
/-- **Deferred measurement of a program, outcome by outcome.** Outcome `x` of
    `p.denote` on `ρ` is obtained by running the unitary `deferU p` on
    `ρ ⊗ |0⟩⟨0|`, measuring the ancilla register in the computational basis, and
    collecting the ancilla configurations `a` with `ancOut p a = some x`. -/
theorem denote_branch_eq_deferU (p : QPL n α) (x : α)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    p.denote.branch x ρ = ∑ a : Anc p, if ancOut p a = some x then
      ancBlock a (deferU p * (ancEmbed (ancZero p) * ρ * (ancEmbed (ancZero p))ᴴ) *
        (deferU p)ᴴ) else 0 := by
  rw [denote_branch_eq_kraus]
  simp only [ancBlock_conj]

/-- A program without `fail`. -/
def noFail : QPL n α → Prop
  | .ret _ => True
  | .gate _ k => noFail k
  | .meas _ t f => noFail t ∧ noFail f
  | .fail => False

/-- In a program without `fail` every ancilla configuration has an outcome. -/
theorem ancOut_isSome : (p : QPL n α) → noFail p → ∀ a : Anc p, (ancOut p a).isSome
  | .ret _, _, _ => rfl
  | .gate _ k, h, a => ancOut_isSome k h a
  | .meas _ t f, h, a => by
    show (if a.1 then ancOut t a.2.1 else ancOut f a.2.2).isSome
    split
    · exact ancOut_isSome t h.1 _
    · exact ancOut_isSome f h.2 _
  | .fail, h, _ => absurd h id

/-- The partial trace over the ancilla register. -/
def ancTrace {S A : Type} [Fintype A] (M : Matrix (S × A) (S × A) ℂ) : Matrix S S ℂ :=
  ∑ a, ancBlock a M

/-- **Deferred measurement of a program, outcomes discarded.** For a program
    without `fail` and a finite outcome type, the sum over outcomes of `p.denote`
    on `ρ` is the partial trace over the ancilla register of the deferred unitary
    applied to `ρ ⊗ |0⟩⟨0|`. -/
theorem sum_denote_branch_eq_ancTrace [Fintype α] (p : QPL n α) (hp : noFail p)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ∑ x, p.denote.branch x ρ =
      ancTrace (deferU p * (ancEmbed (ancZero p) * ρ * (ancEmbed (ancZero p))ᴴ) *
        (deferU p)ᴴ) := by
  classical
  simp only [denote_branch_eq_deferU]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ancOut_isSome p hp a)
  simp only [hy, Option.some.injEq]
  rw [Finset.sum_ite_eq]
  simp

end Deferral

end CatCrypt.Quantum.QPL
