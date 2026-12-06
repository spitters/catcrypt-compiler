/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLWP
public import CatCrypt.Quantum.Loop.Ranking

/-!
# QPL with a measurement-guarded while loop

The language `QPLW n α` extends `QPL n α` by sequential composition and the
loop `whileMeas i body`: measure qubit `i` in the computational basis; on
outcome `true` run `body` and repeat, on outcome `false` stop. The loop is
denoted by the quantum while loop `qwhile` of `Loop/While.lean` with the
measurement instrument `QPL.measQubit i` as guard, so the partial- and
total-correctness rules, the ranking-function rule and the characterisation of
termination by ranking functions apply to `whileMeas` directly.

`QPL` itself has no loop constructor: its programs are lowered to circuits by
deferred measurement, and a loop has no unitary circuit.

## Main definitions

* `QPLW n α` — programs with the constructors of `QPL`, `seq` and `whileMeas`.
* `QPLW.denote` — the denotation into `QComp (2 ^ n) α`, with
  `whileMeas i body ↦ qwhile (measQubit i) body.denote`.
* `QPL.QPL.toQPLW` — the embedding of `QPL` into `QPLW`.
* `QPLW.wp` — the weakest precondition of `QPLW`: the clauses of `wpQPL`, the
  composition of transformers at `seq`, and `wpQComp` of the loop at
  `whileMeas`.
* `qubitEffect i b` — the projector of qubit `i` onto `|b⟩` as an effect.
* `repeatUntilZero i` — the loop `while (measure qubit i = 1) do H i`.

## Main results

* `denote_toQPLW` — the embedding preserves the denotation.
* `QPLW.wp_toQPLW` — on embedded programs `QPLW.wp` is `wpQPL`.
* `QPLW.wp_eq_wpQComp_denote` — soundness: `QPLW.wp p Q = wpQComp p.denote Q`.
* `QPLW.qTotal_denote_iff_le_wp` — `{P} p {Q}` holds totally exactly when
  `P ≤ QPLW.wp p Q`.
* `QPLW.wp_whileMeas_unfold` — the fixed-point equation of the loop's
  weakest precondition.
* `whileMeas_partial`, `whileMeas_partial_qPartial` — the invariant rule for
  partial correctness.
* `whileMeas_total`, `whileMeas_total_of_isRanking` — the total-correctness
  rule, with termination or with a ranking function.
* `whileMeas_terminates_iff_exists_isRanking` — the loop terminates exactly
  when it has a ranking function.
* `repeatUntilZero_isRanking`, `repeatUntilZero_total` — the
  repeat-until-success loop has the ranking function `ρ ↦ 2 tr(P₁ ρ)` and
  ends with qubit `i` in `|0⟩` with probability one:
  `{I} repeatUntilZero i {P₀}`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.Measurement
open CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QHLTotal CatCrypt.Quantum.Loop
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.QPLWP
open CatCrypt.Quantum.QHL (Effect)
open CatCrypt.Quantum.QPL (QPL XQPL)
open CatCrypt.Quantum.QPL.QPL (qubitProj measQubitPM measQubit qubitProj_mul_self
  qubitProj_conjTranspose)

noncomputable section

namespace CatCrypt.Quantum.QPLLoop

variable {n : ℕ}

/-! ## Syntax -/

/-- A program on `n` qubits with a measurement-guarded while loop, producing a
    classical value of type `α`.

    * `ret a`, `gate g k`, `meas i kt kf`, `fail` — as in `QPL`;
    * `seq p k` — run the `Unit`-valued program `p`, then `k`;
    * `whileMeas i body` — measure qubit `i`; on `|1⟩` run `body` and repeat,
      on `|0⟩` stop. -/
inductive QPLW (n : ℕ) : Type → Type 1 where
  | ret {α : Type} : α → QPLW n α
  | gate {α : Type} : Gate n → QPLW n α → QPLW n α
  | meas {α : Type} : Fin n → QPLW n α → QPLW n α → QPLW n α
  | fail {α : Type} : QPLW n α
  | seq {α : Type} : QPLW n Unit → QPLW n α → QPLW n α
  | whileMeas : Fin n → QPLW n Unit → QPLW n Unit

namespace QPLW

/-! ## Denotation -/

/-- The denotation of a `QPLW` program as a `QComp`: the clauses of
    `XQPL.denote`, `qbind` at `seq`, and the quantum while loop guarded by the
    measurement of qubit `i` at `whileMeas i body`. -/
def denote : {α : Type} → QPLW n α → QComp (2 ^ n) α
  | _, .ret a => QComp.qpure a
  | _, .gate g k => QComp.qbind (GateUnitarity.denoteGateU g) (fun () => k.denote)
  | _, .meas i kt kf =>
    QComp.qbind (measQubit i) fun b => if b then kt.denote else kf.denote
  | _, .fail => QComp.qfail
  | _, .seq p k => QComp.qbind p.denote (fun () => k.denote)
  | _, .whileMeas i body => qwhile (measQubit i) body.denote

@[simp] theorem denote_whileMeas (i : Fin n) (body : QPLW n Unit) :
    (QPLW.whileMeas i body).denote = qwhile (measQubit i) body.denote := rfl

theorem denote_seq {α : Type} (p : QPLW n Unit) (k : QPLW n α) :
    (QPLW.seq p k).denote = QComp.qbind p.denote (fun () => k.denote) := rfl

end QPLW

/-! ## The embedding of QPL -/

set_option linter.dupNamespace false in
/-- The embedding of `QPL` into `QPLW`, constructor by constructor. -/
def _root_.CatCrypt.Quantum.QPL.QPL.toQPLW {α : Type} : QPL n α → QPLW n α
  | .ret a => .ret a
  | .gate g k => .gate g (toQPLW k)
  | .meas i kt kf => .meas i (toQPLW kt) (toQPLW kf)
  | .fail => .fail

/-- The embedding preserves the denotation. -/
theorem denote_toQPLW {α : Type} (p : QPL n α) : p.toQPLW.denote = p.denote := by
  induction p with
  | custom e => exact e.elim
  | ret a => rfl
  | gate g k ih =>
    simp only [QPL.QPL.toQPLW, QPLW.denote, ih]
    rfl
  | meas i kt kf iht ihf =>
    simp only [QPL.QPL.toQPLW, QPLW.denote, iht, ihf]
    rfl
  | fail => rfl

/-! ## Weakest preconditions -/

/-- The weakest precondition of a `QPLW` program at an outcome-indexed
    postcondition: the clauses of `wpQPL`, the composition of transformers at
    `seq`, and the instrument-level transformer of the loop at `whileMeas`. -/
def QPLW.wp : {α : Type} → QPLW n α → (α → Effect (2 ^ n)) → Effect (2 ^ n)
  | _, .ret a, Q => Q a
  | _, .gate g k, Q => wpQComp (GateUnitarity.denoteGateU g) fun _ => QPLW.wp k Q
  | _, .meas i kt kf, Q =>
    wpQComp (measQubit i) fun b => if b then QPLW.wp kt Q else QPLW.wp kf Q
  | _, .fail, _ => Effect.zero
  | _, .seq p k, Q => QPLW.wp p fun _ => QPLW.wp k Q
  | _, .whileMeas i body, Q => wpQComp (qwhile (measQubit i) body.denote) Q

/-- On embedded `QPL` programs, `QPLW.wp` is `wpQPL`. -/
theorem QPLW.wp_toQPLW {α : Type} (p : QPL n α) (Q : α → Effect (2 ^ n)) :
    QPLW.wp p.toQPLW Q = wpQPL p Q := by
  induction p with
  | custom e => exact e.elim
  | ret a => rfl
  | gate g k ih => simp only [QPL.QPL.toQPLW, QPLW.wp, wpQPL, ih]
  | meas i kt kf iht ihf => simp only [QPL.QPL.toQPLW, QPLW.wp, wpQPL, iht, ihf]
  | fail => rfl

/-- Soundness of the syntax-directed transformer: `QPLW.wp` agrees with the
    instrument-level transformer of the denotation. -/
theorem QPLW.wp_eq_wpQComp_denote : {α : Type} → [Fintype α] → (p : QPLW n α) →
    (Q : α → Effect (2 ^ n)) → QPLW.wp p Q = wpQComp p.denote Q
  | _, _, .ret a, Q => (wpQComp_qpure a Q).symm
  | _, _, .gate g k, Q => by
    rw [QPLW.denote, wpQComp_qbind]
    simp only [QPLW.wp, QPLW.wp_eq_wpQComp_denote k]
  | _, _, .meas i kt kf, Q => by
    rw [QPLW.denote, wpQComp_qbind]
    simp only [QPLW.wp]
    congr 1
    funext b
    cases b <;> simp [QPLW.wp_eq_wpQComp_denote kt, QPLW.wp_eq_wpQComp_denote kf]
  | _, _, .fail, Q => (wpQComp_qfail Q).symm
  | _, _, .seq p k, Q => by
    rw [QPLW.denote_seq, wpQComp_qbind]
    simp only [QPLW.wp, QPLW.wp_eq_wpQComp_denote p, QPLW.wp_eq_wpQComp_denote k]
  | _, _, .whileMeas i body, Q => by
    rw [QPLW.wp, QPLW.denote]
    congr
    exact Subsingleton.elim _ _

/-- The total-correctness triple of a `QPLW` program is the Löwner inequality
    against `QPLW.wp`. -/
theorem QPLW.qTotal_denote_iff_le_wp {α : Type} [Fintype α] {P : Effect (2 ^ n)}
    {p : QPLW n α} {Q : α → Effect (2 ^ n)} :
    qTotal P p.denote Q ↔ P ≤ QPLW.wp p Q := by
  rw [qTotal_iff_le_wpQComp, QPLW.wp_eq_wpQComp_denote]

/-- The fixed-point equation of the loop's weakest precondition:
    `wp(while, Q) = wp(meas i, true ↦ wp(body, wp(while, Q)), false ↦ Q)`. -/
theorem QPLW.wp_whileMeas_unfold (i : Fin n) (body : QPLW n Unit)
    (Q : Unit → Effect (2 ^ n)) :
    QPLW.wp (.whileMeas i body) Q =
      wpQComp (measQubit i) fun b =>
        cond b (QPLW.wp body fun _ => QPLW.wp (.whileMeas i body) Q) (Q ()) := by
  conv_lhs => rw [QPLW.wp, ← loopStep_qwhile, loopStep, wpQComp_qbind]
  congr 1
  funext b
  cases b
  · exact wpQComp_qpure () Q
  · rw [Bool.cond_true, Bool.cond_true, wpQComp_qbind, QPLW.wp_eq_wpQComp_denote body]
    rfl

/-! ## Rules for the loop -/

/-- **Invariant rule for partial correctness** of `whileMeas`: if
    `P ⊑ wpPartial(meas i, true ↦ R, false ↦ Q)` and `{R} body {P}` holds
    partially, then `{P} whileMeas i body {Q}` holds partially. -/
theorem whileMeas_partial (i : Fin n) (body : QPLW n Unit) {P Q R : Effect (2 ^ n)}
    (hguard : P ≤ wpQCompPartial (measQubit i) (fun b => cond b R Q))
    (hbody : qHoarePartialU R body.denote P) :
    qHoarePartialU P (QPLW.whileMeas i body).denote Q :=
  qwhile_partial _ _ hguard hbody

/-- The invariant rule for partial correctness of `whileMeas`, stated with the
    triple `qPartial`. -/
theorem whileMeas_partial_qPartial (i : Fin n) (body : QPLW n Unit)
    {P Q R : Effect (2 ^ n)}
    (hguard : P ≤ wpQCompPartial (measQubit i) (fun b => cond b R Q))
    (hbody : qPartial R body.denote (fun _ => P)) :
    qPartial P (QPLW.whileMeas i body).denote (fun _ => Q) :=
  qPartial_iff_qHoarePartialU.mpr
    (whileMeas_partial i body hguard (qPartial_iff_qHoarePartialU.mp hbody))

/-- **Total-correctness rule** of `whileMeas`: the invariant rule together with
    termination of the loop. -/
theorem whileMeas_total (i : Fin n) (body : QPLW n Unit) {P Q R : Effect (2 ^ n)}
    (hguard : P ≤ wpQComp (measQubit i) (fun b => cond b R Q))
    (hbody : qTotal R body.denote (fun _ => P))
    (hterm : qwhileTerminates (measQubit i) body.denote) :
    qTotal P (QPLW.whileMeas i body).denote (fun _ => Q) :=
  qwhile_total _ _ hguard hbody hterm

/-- The total-correctness rule of `whileMeas` with a ranking function as the
    termination argument. -/
theorem whileMeas_total_of_isRanking (i : Fin n) (body : QPLW n Unit)
    {P Q R : Effect (2 ^ n)} {f : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → ℝ} {ε : ℝ}
    (hguard : P ≤ wpQComp (measQubit i) (fun b => cond b R Q))
    (hbody : qTotal R body.denote (fun _ => P))
    (hf : IsRanking (measQubit i) body.denote f ε) :
    qTotal P (QPLW.whileMeas i body).denote (fun _ => Q) :=
  qwhile_total_of_isRanking _ _ hguard hbody hf

/-- **Termination iff ranking function** for `whileMeas`: the loop terminates
    exactly when it has a ranking function. -/
theorem whileMeas_terminates_iff_exists_isRanking (i : Fin n) (body : QPLW n Unit) :
    qwhileTerminates (measQubit i) body.denote ↔
      ∃ (f : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → ℝ) (ε : ℝ),
        IsRanking (measQubit i) body.denote f ε :=
  qwhileTerminates_iff_exists_isRanking

/-! ## The computational-basis effects of one qubit -/

/-- The weakest precondition of the measurement of qubit `i` is the projective
    sum `P₀ Q(false) P₀ + P₁ Q(true) P₁`. -/
theorem wpQComp_measQubit_val (i : Fin n) (Q : Bool → Effect (2 ^ n)) :
    (wpQComp (measQubit i) Q).val
      = embedGate1 n i (qubitProj false) * (Q false).val * embedGate1 n i (qubitProj false)
        + embedGate1 n i (qubitProj true) * (Q true).val
          * embedGate1 n i (qubitProj true) := by
  rw [measQubit, projectiveMeasure, wpQComp_measureOps, Fintype.sum_bool]
  simp only [(measQubitPM i).self_adjoint]
  exact add_comm _ _

/-- The projector of qubit `i` onto `|b⟩` as an effect: the weakest
    precondition of the measurement of qubit `i` at the indicator of `b`. -/
def qubitEffect (i : Fin n) (b : Bool) : Effect (2 ^ n) :=
  wpQComp (measQubit i) fun c => if c = b then Effect.one else Effect.zero

theorem qubitEffect_val (i : Fin n) (b : Bool) :
    (qubitEffect i b).val = embedGate1 n i (qubitProj b) := by
  rw [qubitEffect, wpQComp_measQubit_val]
  cases b <;>
    simp [Effect.one, Effect.zero, GateUnitarity.embedGate1_mul, qubitProj_mul_self]

/-! ## Example: repeat until success -/

/-- Repeat until success: measure qubit `i`; on `|1⟩` apply a Hadamard gate to
    it and measure again. Each pass leaves the loop with probability `1/2`. -/
def repeatUntilZero (i : Fin n) : QPLW n Unit :=
  .whileMeas i (.gate (.H i) (.ret ()))

/-- The scalar `-1/√2`, the `|1⟩⟨1|` entry of the Hadamard matrix. -/
def hadamardCorner : ℂ := -↑(1 / Real.sqrt 2)

theorem hadamardCorner_mul_self : hadamardCorner * hadamardCorner = (2 : ℂ)⁻¹ := by
  rw [hadamardCorner, neg_mul_neg, ← Complex.ofReal_mul, one_div,
    ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp

/-- Compressed to `|1⟩`, the Hadamard matrix is the scalar `-1/√2`. -/
theorem qubitProj_true_mul_hadamard_mul :
    qubitProj true * Programs.Qubit.hadamard * qubitProj true
      = hadamardCorner • qubitProj true := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [qubitProj, Programs.Qubit.hadamard, hadamardCorner, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Compressed to `|1⟩`, the adjoint of the Hadamard matrix is the scalar
    `-1/√2`. -/
theorem qubitProj_true_mul_hadamard_conjTranspose_mul :
    qubitProj true * Programs.Qubit.hadamardᴴ * qubitProj true
      = hadamardCorner • qubitProj true := by
  have hH : Programs.Qubit.hadamardᴴ = Programs.Qubit.hadamard := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Programs.Qubit.hadamard, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hH, qubitProj_true_mul_hadamard_mul]

/-- The body of `repeatUntilZero` denotes the Hadamard channel. -/
theorem repeatUntilZero_body_denote (i : Fin n) :
    (QPLW.gate (.H i) (.ret ()) : QPLW n Unit).denote = GateUnitarity.denoteGateU (.H i) :=
  QComp.qbind_qpure _

/-- One guarded pass of `repeatUntilZero`: `ρ ↦ H P₁ ρ P₁ H†`. -/
theorem contMap_repeatUntilZero (i : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    contMap (measQubit i) (QPLW.gate (.H i) (.ret ()) : QPLW n Unit).denote ρ
      = embedGate1 n i Programs.Qubit.hadamard
          * (embedGate1 n i (qubitProj true) * ρ * embedGate1 n i (qubitProj true))
          * embedGate1 n i Programs.Qubit.hadamardᴴ := by
  rw [repeatUntilZero_body_denote]
  show embedGate1 n i Programs.Qubit.hadamard
      * (embedGate1 n i (qubitProj true) * ρ * (embedGate1 n i (qubitProj true))ᴴ)
      * (embedGate1 n i Programs.Qubit.hadamard)ᴴ = _
  rw [GateUnitarity.embedGate1_conjTranspose, GateUnitarity.embedGate1_conjTranspose,
    qubitProj_conjTranspose]

/-- The trace that stays in `repeatUntilZero` after one pass is the
    probability of outcome `|1⟩`. -/
theorem trace_contMap_repeatUntilZero (i : Fin n)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (contMap (measQubit i) (QPLW.gate (.H i) (.ret ()) : QPLW n Unit).denote ρ).trace
      = (embedGate1 n i (qubitProj true) * ρ).trace := by
  have hH : embedGate1 n i Programs.Qubit.hadamardᴴ * embedGate1 n i Programs.Qubit.hadamard
      = 1 := by
    rw [← GateUnitarity.embedGate1_conjTranspose]
    exact GateUnitarity.gateEmbedding_conjTranspose_mul (.H i)
  rw [contMap_repeatUntilZero, Matrix.trace_mul_cycle, hH, one_mul, Matrix.trace_mul_cycle,
    GateUnitarity.embedGate1_mul, qubitProj_mul_self]

/-- After one pass of `repeatUntilZero`, outcome `|1⟩` has half the
    probability it had before the pass. -/
theorem trace_qubitProj_contMap_repeatUntilZero (i : Fin n)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (embedGate1 n i (qubitProj true)
        * contMap (measQubit i) (QPLW.gate (.H i) (.ret ()) : QPLW n Unit).denote ρ).trace
      = (2 : ℂ)⁻¹ * (embedGate1 n i (qubitProj true) * ρ).trace := by
  set P := embedGate1 n i (qubitProj true)
  set U := embedGate1 n i Programs.Qubit.hadamard
  set V := embedGate1 n i Programs.Qubit.hadamardᴴ
  have hP : P * P = P := by
    rw [GateUnitarity.embedGate1_mul, qubitProj_mul_self]
  have hU : P * U * P = hadamardCorner • P := by
    rw [GateUnitarity.embedGate1_mul, GateUnitarity.embedGate1_mul,
      qubitProj_true_mul_hadamard_mul, GateUnitarity.embedGate1_smul]
  have hV : P * V * P = hadamardCorner • P := by
    rw [GateUnitarity.embedGate1_mul, GateUnitarity.embedGate1_mul,
      qubitProj_true_mul_hadamard_conjTranspose_mul, GateUnitarity.embedGate1_smul]
  have hρ : (P * ρ * P).trace = (P * ρ).trace := by
    rw [Matrix.trace_mul_cycle, hP]
  have key : P * (U * (P * ρ * P) * V) * P
      = (hadamardCorner * hadamardCorner) • (P * ρ * P) := by
    have h : P * (U * (P * ρ * P) * V) * P = (P * U * P) * ρ * (P * V * P) := by
      simp only [Matrix.mul_assoc]
    rw [h, hU, hV, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [contMap_repeatUntilZero]
  calc (P * (U * (P * ρ * P) * V)).trace
      = (P * P * (U * (P * ρ * P) * V)).trace := by rw [hP]
    _ = (P * (U * (P * ρ * P) * V) * P).trace := by
      rw [Matrix.mul_assoc P P, Matrix.trace_mul_comm P]
    _ = (2 : ℂ)⁻¹ * (P * ρ).trace := by
      rw [key, Matrix.trace_smul, hρ, hadamardCorner_mul_self, smul_eq_mul]

/-- The ranking function of `repeatUntilZero`: twice the probability of
    outcome `|1⟩` on qubit `i`. -/
def repeatUntilZeroRank (i : Fin n) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  2 * (embedGate1 n i (qubitProj true) * ρ).trace.re

/-- `ρ ↦ 2 tr(P₁ ρ)` is a ranking function of `repeatUntilZero` with
    decrease `1`. -/
theorem repeatUntilZero_isRanking (i : Fin n) :
    IsRanking (measQubit i) (QPLW.gate (.H i) (.ret ()) : QPLW n Unit).denote
      (repeatUntilZeroRank i) 1 where
  pos := one_pos
  nonneg ρ hρ := by
    have h := (trace_re_effect_mul_mem (qubitEffect i true) hρ).1
    rw [qubitEffect_val] at h
    unfold repeatUntilZeroRank
    positivity
  decrease ρ _ := by
    unfold repeatUntilZeroRank
    rw [trace_qubitProj_contMap_repeatUntilZero, trace_contMap_repeatUntilZero,
      Complex.mul_re]
    norm_num
    linarith

/-- The guard of `repeatUntilZero` with invariant `I`, body precondition `I`
    and postcondition `P₀`: the measurement of qubit `i` leaves `I` invariant. -/
theorem repeatUntilZero_guard (i : Fin n) :
    (Effect.one : Effect (2 ^ n))
      ≤ wpQComp (measQubit i) (fun b => cond b Effect.one (qubitEffect i false)) := by
  have h : (wpQComp (measQubit i)
      (fun b => cond b Effect.one (qubitEffect i false))).val = 1 := by
    rw [wpQComp_measQubit_val]
    simp only [Bool.cond_false, Bool.cond_true, qubitEffect_val, Effect.one, Matrix.mul_one,
      GateUnitarity.embedGate1_mul, qubitProj_mul_self]
    rw [← GateUnitarity.embedGate1_map_add, QPL.QPL.qubitProj_false_add_true,
      GateUnitarity.embedGate1_one]
  show QHL.Effect.le _ _
  rw [QHL.Effect.le, h]
  simpa [Effect.one] using Matrix.PosSemidef.zero

/-- The Hadamard body of `repeatUntilZero` preserves `I` totally. -/
theorem repeatUntilZero_body_total (i : Fin n) :
    qTotal (Effect.one : Effect (2 ^ n)) (QPLW.gate (.H i) (.ret ()) : QPLW n Unit).denote
      (fun _ => Effect.one) := by
  rw [QPLW.qTotal_denote_iff_le_wp]
  have h : (QPLW.wp (QPLW.gate (.H i) (.ret ()) : QPLW n Unit)
      (fun _ => Effect.one)).val = 1 := by
    rw [QPLW.wp, GateUnitarity.denoteGateU, wpQComp_unitaryChannel]
    simp only [QPLW.wp, Effect.one, Matrix.mul_one]
    exact GateUnitarity.gateEmbedding_conjTranspose_mul (.H i)
  show QHL.Effect.le _ _
  rw [QHL.Effect.le, h]
  simpa [Effect.one] using Matrix.PosSemidef.zero

/-- **Total correctness of repeat until success**: from every state,
    `repeatUntilZero i` terminates with probability one and leaves qubit `i`
    in `|0⟩`, `{I} repeatUntilZero i {P₀}`. -/
theorem repeatUntilZero_total (i : Fin n) :
    qTotal (Effect.one : Effect (2 ^ n)) (repeatUntilZero i).denote
      (fun _ => qubitEffect i false) :=
  whileMeas_total_of_isRanking i _ (repeatUntilZero_guard i) (repeatUntilZero_body_total i)
    (repeatUntilZero_isRanking i)

end CatCrypt.Quantum.QPLLoop
