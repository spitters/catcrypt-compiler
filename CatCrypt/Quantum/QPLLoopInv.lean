/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLLoop
public import CatCrypt.Quantum.Loop.WhileWP

/-!
# Annotated weakest preconditions of QPLW

The weakest precondition of a `QPLW` program in which every loop is replaced by an invariant
from a list, read in program order (an outer loop before the loops of its body, a branch or the
first part of a sequence before the rest), together with the conditions under which each
invariant is valid. Soundness says that under these conditions the annotated weakest
precondition lies below the weakest precondition of the program, in total correctness
(`QPLW.wp`, with a termination condition per loop) and in partial correctness
(`wpQCompPartial` of the denotation).

## Main definitions

* `QPLW.loops`: the number of loops of a program;
* `QPLW.wpI`, `QPLW.vcI`: the annotated weakest precondition and the loop conditions, total
  correctness;
* `QPLW.wlpI`, `QPLW.vclI`: the same for partial correctness.

## Main results

* `QPLW.wpI_le_wp`: `vcI p invs Q → wpI p invs Q ≤ wp p Q`;
* `QPLW.wlpI_le_wpQCompPartial`: `vclI p invs Q → wlpI p invs Q ≤ wp_p(⟦p⟧, Q)`;
* the clause equations `QPLW.loops_*`, `QPLW.wpI_*`, `QPLW.vcI_*`, `QPLW.wlpI_*`,
  `QPLW.vclI_*`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QHLTotal CatCrypt.Quantum.Loop
open CatCrypt.Quantum.QHL (Effect)
open CatCrypt.Quantum.QPL.QPL (measQubit)
open CatCrypt.Quantum.QCircuit (Gate)

noncomputable section

namespace CatCrypt.Quantum.QPLLoop

variable {n : ℕ}

/-! ## Loop count -/

/-- The number of loops of a program. -/
def QPLW.loops : {α : Type} → QPLW n α → ℕ
  | _, .ret _ => 0
  | _, .gate _ k => QPLW.loops k
  | _, .meas _ kt kf => QPLW.loops kt + QPLW.loops kf
  | _, .fail => 0
  | _, .seq p k => QPLW.loops p + QPLW.loops k
  | _, .whileMeas _ body => 1 + QPLW.loops body

/-! ## Total correctness -/

/-- The weakest precondition with each loop replaced by its invariant: the `k`-th loop in
program order takes the `k`-th effect of the list, and `Effect.zero` when the list is too
short. -/
def QPLW.wpI : {α : Type} → QPLW n α → List (Effect (2 ^ n)) → (α → Effect (2 ^ n)) →
    Effect (2 ^ n)
  | _, .ret a, _, Q => Q a
  | _, .gate g k, L, Q => wpQComp (GateUnitarity.denoteGateU g) fun _ => QPLW.wpI k L Q
  | _, .meas i kt kf, L, Q =>
    wpQComp (measQubit i) fun b =>
      if b then QPLW.wpI kt L Q else QPLW.wpI kf (L.drop (QPLW.loops kt)) Q
  | _, .fail, _, _ => Effect.zero
  | _, .seq p k, L, Q => QPLW.wpI p L fun _ => QPLW.wpI k (L.drop (QPLW.loops p)) Q
  | _, .whileMeas _ _, L, _ => L.headD Effect.zero

/-- The loop conditions of total correctness: each invariant is preserved by a guarded pass
through its body, implies the postcondition at exit, and its loop terminates. -/
def QPLW.vcI : {α : Type} → QPLW n α → List (Effect (2 ^ n)) → (α → Effect (2 ^ n)) → Prop
  | _, .ret _, _, _ => True
  | _, .gate _ k, L, Q => QPLW.vcI k L Q
  | _, .meas _ kt kf, L, Q => QPLW.vcI kt L Q ∧ QPLW.vcI kf (L.drop (QPLW.loops kt)) Q
  | _, .fail, _, _ => True
  | _, .seq p k, L, Q =>
    QPLW.vcI p L (fun _ => QPLW.wpI k (L.drop (QPLW.loops p)) Q) ∧
      QPLW.vcI k (L.drop (QPLW.loops p)) Q
  | _, .whileMeas i body, L, Q =>
    QPLW.vcI body L.tail (fun _ => L.headD Effect.zero) ∧
      L.headD Effect.zero ≤ wpQComp (measQubit i)
        (fun b => cond b (QPLW.wpI body L.tail fun _ => L.headD Effect.zero) (Q ())) ∧
      qwhileTerminates (measQubit i) body.denote

/-! ## Clause equations -/

section Equations

variable {α : Type} (L : List (Effect (2 ^ n))) (Q : α → Effect (2 ^ n))

/-- Unfolding lemma: `loops` at `ret`. -/
theorem QPLW.loops_ret (a : α) : (QPLW.ret a : QPLW n α).loops = 0 := rfl
/-- Unfolding lemma: `loops` at `gate`. -/
theorem QPLW.loops_gate (g : Gate n) (k : QPLW n α) : (QPLW.gate g k).loops = k.loops := rfl
/-- Unfolding lemma: `loops` at `meas`. -/
theorem QPLW.loops_meas (i : Fin n) (kt kf : QPLW n α) :
    (QPLW.meas i kt kf).loops = kt.loops + kf.loops := rfl
/-- Unfolding lemma: `loops` at `fail`. -/
theorem QPLW.loops_fail : (QPLW.fail : QPLW n α).loops = 0 := rfl
/-- Unfolding lemma: `loops` at `seq`. -/
theorem QPLW.loops_seq (p : QPLW n Unit) (k : QPLW n α) :
    (QPLW.seq p k).loops = p.loops + k.loops := rfl
/-- Unfolding lemma: `loops` at `whileMeas`. -/
theorem QPLW.loops_whileMeas (i : Fin n) (body : QPLW n Unit) :
    (QPLW.whileMeas i body).loops = 1 + body.loops := rfl

/-- Unfolding lemma: `wpI` at `ret`. -/
theorem QPLW.wpI_ret (a : α) : QPLW.wpI (.ret a) L Q = Q a := rfl
/-- Unfolding lemma: `wpI` at `gate`. -/
theorem QPLW.wpI_gate (g : Gate n) (k : QPLW n α) :
    QPLW.wpI (.gate g k) L Q =
      wpQComp (GateUnitarity.denoteGateU g) fun _ => QPLW.wpI k L Q := rfl
/-- Unfolding lemma: `wpI` at `meas`. -/
theorem QPLW.wpI_meas (i : Fin n) (kt kf : QPLW n α) :
    QPLW.wpI (.meas i kt kf) L Q =
      wpQComp (measQubit i) fun b =>
        if b then QPLW.wpI kt L Q else QPLW.wpI kf (L.drop kt.loops) Q := rfl
/-- Unfolding lemma: `wpI` at `fail`. -/
theorem QPLW.wpI_fail : QPLW.wpI (.fail : QPLW n α) L Q = Effect.zero := rfl
/-- Unfolding lemma: `wpI` at `seq`. -/
theorem QPLW.wpI_seq (p : QPLW n Unit) (k : QPLW n α) :
    QPLW.wpI (.seq p k) L Q = QPLW.wpI p L fun _ => QPLW.wpI k (L.drop p.loops) Q := rfl
/-- Unfolding lemma: `wpI` at `whileMeas`: the head of the invariant list. -/
theorem QPLW.wpI_whileMeas (i : Fin n) (body : QPLW n Unit) (Q : Unit → Effect (2 ^ n)) :
    QPLW.wpI (.whileMeas i body) L Q = L.headD Effect.zero := rfl

/-- Unfolding lemma: `vcI` at `ret`. -/
theorem QPLW.vcI_ret (a : α) : QPLW.vcI (.ret a) L Q = True := rfl
/-- Unfolding lemma: `vcI` at `gate`. -/
theorem QPLW.vcI_gate (g : Gate n) (k : QPLW n α) :
    QPLW.vcI (.gate g k) L Q = QPLW.vcI k L Q := rfl
/-- Unfolding lemma: `vcI` at `meas`. -/
theorem QPLW.vcI_meas (i : Fin n) (kt kf : QPLW n α) :
    QPLW.vcI (.meas i kt kf) L Q = (QPLW.vcI kt L Q ∧ QPLW.vcI kf (L.drop kt.loops) Q) := rfl
/-- Unfolding lemma: `vcI` at `fail`. -/
theorem QPLW.vcI_fail : QPLW.vcI (.fail : QPLW n α) L Q = True := rfl
/-- Unfolding lemma: `vcI` at `seq`. -/
theorem QPLW.vcI_seq (p : QPLW n Unit) (k : QPLW n α) :
    QPLW.vcI (.seq p k) L Q =
      (QPLW.vcI p L (fun _ => QPLW.wpI k (L.drop p.loops) Q) ∧
        QPLW.vcI k (L.drop p.loops) Q) := rfl
/-- Unfolding lemma: `vcI` at `whileMeas`. -/
theorem QPLW.vcI_whileMeas (i : Fin n) (body : QPLW n Unit) (Q : Unit → Effect (2 ^ n)) :
    QPLW.vcI (.whileMeas i body) L Q =
      (QPLW.vcI body L.tail (fun _ => L.headD Effect.zero) ∧
        L.headD Effect.zero ≤ wpQComp (measQubit i)
          (fun b => cond b (QPLW.wpI body L.tail fun _ => L.headD Effect.zero) (Q ())) ∧
        qwhileTerminates (measQubit i) body.denote) := rfl

end Equations

/-- Monotonicity of `QPLW.wp` at the outcome type `Unit`. -/
theorem QPLW.wp_mono_unit (p : QPLW n Unit) {Q Q' : Unit → Effect (2 ^ n)}
    (h : ∀ u, Q u ≤ Q' u) : QPLW.wp p Q ≤ QPLW.wp p Q' := by
  rw [QPLW.wp_eq_wpQComp_denote, QPLW.wp_eq_wpQComp_denote]
  exact EffectAlgebra.wpQComp_mono _ h

/-- Soundness of `QPLW.wpI` against `QPLW.wp`, by recursion on the program. -/
theorem QPLW.wpI_le_wp_aux : {α : Type} → (p : QPLW n α) → (L : List (Effect (2 ^ n))) →
    (Q : α → Effect (2 ^ n)) → QPLW.vcI p L Q → QPLW.wpI p L Q ≤ QPLW.wp p Q
  | _, .ret _, _, _, _ => le_rfl
  | _, .gate _ k, L, Q, h =>
    EffectAlgebra.wpQComp_mono _ fun _ => QPLW.wpI_le_wp_aux k L Q h
  | _, .meas _ kt kf, L, Q, h =>
    EffectAlgebra.wpQComp_mono _ fun b => by
      cases b
      · exact QPLW.wpI_le_wp_aux kf _ Q h.2
      · exact QPLW.wpI_le_wp_aux kt L Q h.1
  | _, .fail, _, _, _ => le_rfl
  | _, .seq p k, L, Q, h =>
    (QPLW.wpI_le_wp_aux p L _ h.1).trans
      (QPLW.wp_mono_unit p fun _ => QPLW.wpI_le_wp_aux k _ Q h.2)
  | _, .whileMeas i body, L, Q, h => by
    have hbody : QPLW.wpI body L.tail (fun _ => L.headD Effect.zero) ≤
        wpQComp body.denote (fun _ => L.headD Effect.zero) :=
      (QPLW.wpI_le_wp_aux body L.tail _ h.1).trans_eq (QPLW.wp_eq_wpQComp_denote body _)
    have hstep : L.headD Effect.zero ≤ wpQComp (measQubit i)
        (fun b => cond b (wpQComp body.denote fun _ => L.headD Effect.zero) (Q ())) :=
      h.2.1.trans (EffectAlgebra.wpQComp_mono _ fun b => by
        cases b
        · exact le_rfl
        · exact hbody)
    exact le_wpQComp_qwhile (measQubit i) body.denote hstep h.2.2

/-- **Soundness of the annotated transformer** (the loop rule of QPLW): under the loop
conditions, the weakest precondition with invariants is below the weakest precondition. -/
theorem QPLW.wpI_le_wp (invs : List (Effect (2 ^ n))) {α : Type} {p : QPLW n α}
    {Q : α → Effect (2 ^ n)} (hvc : QPLW.vcI p invs Q) :
    QPLW.wpI p invs Q ≤ QPLW.wp p Q :=
  QPLW.wpI_le_wp_aux p invs Q hvc

/-! ## Partial correctness -/

/-- The weakest liberal precondition with each loop replaced by its invariant: `wpI` with
`wpQCompPartial` in place of `wpQComp` and `Effect.one` at `fail`. -/
def QPLW.wlpI : {α : Type} → QPLW n α → List (Effect (2 ^ n)) → (α → Effect (2 ^ n)) →
    Effect (2 ^ n)
  | _, .ret a, _, Q => Q a
  | _, .gate g k, L, Q =>
    wpQCompPartial (GateUnitarity.denoteGateU g) fun _ => QPLW.wlpI k L Q
  | _, .meas i kt kf, L, Q =>
    wpQCompPartial (measQubit i) fun b =>
      if b then QPLW.wlpI kt L Q else QPLW.wlpI kf (L.drop (QPLW.loops kt)) Q
  | _, .fail, _, _ => Effect.one
  | _, .seq p k, L, Q => QPLW.wlpI p L fun _ => QPLW.wlpI k (L.drop (QPLW.loops p)) Q
  | _, .whileMeas _ _, L, _ => L.headD Effect.zero

/-- The loop conditions of partial correctness: each invariant is preserved by a guarded pass
through its body and implies the postcondition at exit. -/
def QPLW.vclI : {α : Type} → QPLW n α → List (Effect (2 ^ n)) → (α → Effect (2 ^ n)) → Prop
  | _, .ret _, _, _ => True
  | _, .gate _ k, L, Q => QPLW.vclI k L Q
  | _, .meas _ kt kf, L, Q => QPLW.vclI kt L Q ∧ QPLW.vclI kf (L.drop (QPLW.loops kt)) Q
  | _, .fail, _, _ => True
  | _, .seq p k, L, Q =>
    QPLW.vclI p L (fun _ => QPLW.wlpI k (L.drop (QPLW.loops p)) Q) ∧
      QPLW.vclI k (L.drop (QPLW.loops p)) Q
  | _, .whileMeas i body, L, Q =>
    QPLW.vclI body L.tail (fun _ => L.headD Effect.zero) ∧
      L.headD Effect.zero ≤ wpQCompPartial (measQubit i)
        (fun b => cond b (QPLW.wlpI body L.tail fun _ => L.headD Effect.zero) (Q ()))

section EquationsPartial

variable {α : Type} (L : List (Effect (2 ^ n))) (Q : α → Effect (2 ^ n))

/-- Unfolding lemma: `wlpI` at `ret`. -/
theorem QPLW.wlpI_ret (a : α) : QPLW.wlpI (.ret a) L Q = Q a := rfl
/-- Unfolding lemma: `wlpI` at `gate`. -/
theorem QPLW.wlpI_gate (g : Gate n) (k : QPLW n α) :
    QPLW.wlpI (.gate g k) L Q =
      wpQCompPartial (GateUnitarity.denoteGateU g) fun _ => QPLW.wlpI k L Q := rfl
/-- Unfolding lemma: `wlpI` at `meas`. -/
theorem QPLW.wlpI_meas (i : Fin n) (kt kf : QPLW n α) :
    QPLW.wlpI (.meas i kt kf) L Q =
      wpQCompPartial (measQubit i) fun b =>
        if b then QPLW.wlpI kt L Q else QPLW.wlpI kf (L.drop kt.loops) Q := rfl
/-- Unfolding lemma: `wlpI` at `fail`. -/
theorem QPLW.wlpI_fail : QPLW.wlpI (.fail : QPLW n α) L Q = Effect.one := rfl
/-- Unfolding lemma: `wlpI` at `seq`. -/
theorem QPLW.wlpI_seq (p : QPLW n Unit) (k : QPLW n α) :
    QPLW.wlpI (.seq p k) L Q = QPLW.wlpI p L fun _ => QPLW.wlpI k (L.drop p.loops) Q := rfl
/-- Unfolding lemma: `wlpI` at `whileMeas`: the head of the invariant list. -/
theorem QPLW.wlpI_whileMeas (i : Fin n) (body : QPLW n Unit) (Q : Unit → Effect (2 ^ n)) :
    QPLW.wlpI (.whileMeas i body) L Q = L.headD Effect.zero := rfl

/-- Unfolding lemma: `vclI` at `ret`. -/
theorem QPLW.vclI_ret (a : α) : QPLW.vclI (.ret a) L Q = True := rfl
/-- Unfolding lemma: `vclI` at `gate`. -/
theorem QPLW.vclI_gate (g : Gate n) (k : QPLW n α) :
    QPLW.vclI (.gate g k) L Q = QPLW.vclI k L Q := rfl
/-- Unfolding lemma: `vclI` at `meas`. -/
theorem QPLW.vclI_meas (i : Fin n) (kt kf : QPLW n α) :
    QPLW.vclI (.meas i kt kf) L Q =
      (QPLW.vclI kt L Q ∧ QPLW.vclI kf (L.drop kt.loops) Q) := rfl
/-- Unfolding lemma: `vclI` at `fail`. -/
theorem QPLW.vclI_fail : QPLW.vclI (.fail : QPLW n α) L Q = True := rfl
/-- Unfolding lemma: `vclI` at `seq`. -/
theorem QPLW.vclI_seq (p : QPLW n Unit) (k : QPLW n α) :
    QPLW.vclI (.seq p k) L Q =
      (QPLW.vclI p L (fun _ => QPLW.wlpI k (L.drop p.loops) Q) ∧
        QPLW.vclI k (L.drop p.loops) Q) := rfl
/-- Unfolding lemma: `vclI` at `whileMeas`. -/
theorem QPLW.vclI_whileMeas (i : Fin n) (body : QPLW n Unit) (Q : Unit → Effect (2 ^ n)) :
    QPLW.vclI (.whileMeas i body) L Q =
      (QPLW.vclI body L.tail (fun _ => L.headD Effect.zero) ∧
        L.headD Effect.zero ≤ wpQCompPartial (measQubit i)
          (fun b => cond b (QPLW.wlpI body L.tail fun _ => L.headD Effect.zero) (Q ()))) := rfl

end EquationsPartial

/-- Soundness of `QPLW.wlpI` against the partial-correctness transformer of the denotation,
by recursion on the program. -/
theorem QPLW.wlpI_le_wpQCompPartial_aux : {α : Type} → [Fintype α] → (p : QPLW n α) →
    (L : List (Effect (2 ^ n))) → (Q : α → Effect (2 ^ n)) → QPLW.vclI p L Q →
    QPLW.wlpI p L Q ≤ wpQCompPartial p.denote Q
  | _, _, .ret a, _, Q, _ => (wpQCompPartial_qpure a Q).ge
  | _, _, .gate _ k, L, Q, h => by
    rw [QPLW.denote, wpQCompPartial_qbind]
    exact wpQCompPartial_mono _ fun _ => QPLW.wlpI_le_wpQCompPartial_aux k L Q h
  | _, _, .meas _ kt kf, L, Q, h => by
    rw [QPLW.denote, wpQCompPartial_qbind]
    refine wpQCompPartial_mono _ fun b => ?_
    cases b
    · exact QPLW.wlpI_le_wpQCompPartial_aux kf _ Q h.2
    · exact QPLW.wlpI_le_wpQCompPartial_aux kt L Q h.1
  | _, _, .fail, _, Q, _ => (wpQCompPartial_qfail Q).ge
  | _, _, .seq p k, L, Q, h => by
    rw [QPLW.denote_seq, wpQCompPartial_qbind]
    exact (QPLW.wlpI_le_wpQCompPartial_aux p L _ h.1).trans
      (wpQCompPartial_mono _ fun _ => QPLW.wlpI_le_wpQCompPartial_aux k _ Q h.2)
  | _, inst, .whileMeas i body, L, Q, h => by
    obtain rfl : inst = Unit.fintype := Subsingleton.elim _ _
    have hbody : QPLW.wlpI body L.tail (fun _ => L.headD Effect.zero) ≤
        wpQCompPartial body.denote (fun _ => L.headD Effect.zero) :=
      QPLW.wlpI_le_wpQCompPartial_aux body L.tail _ h.1
    have hstep : L.headD Effect.zero ≤ wpQCompPartial (measQubit i)
        (fun b => cond b (wpQCompPartial body.denote fun _ => L.headD Effect.zero) (Q ())) :=
      h.2.trans (wpQCompPartial_mono _ fun b => by
        cases b
        · exact le_rfl
        · exact hbody)
    exact le_wpQCompPartial_qwhile (measQubit i) body.denote hstep

/-- **Soundness of the annotated liberal transformer** (the partial loop rule of QPLW): under
the partial loop conditions, the weakest liberal precondition with invariants is below the
partial-correctness transformer of the denotation. -/
theorem QPLW.wlpI_le_wpQCompPartial (invs : List (Effect (2 ^ n))) {α : Type} [Fintype α]
    {p : QPLW n α} {Q : α → Effect (2 ^ n)} (hvc : QPLW.vclI p invs Q) :
    QPLW.wlpI p invs Q ≤ wpQCompPartial p.denote Q :=
  QPLW.wlpI_le_wpQCompPartial_aux p invs Q hvc

end CatCrypt.Quantum.QPLLoop
