/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Loop.Total

/-!
# Weakest-precondition inequalities of the quantum while loop

The invariant rules of the loop `qwhile M C` (`qwhile_partial`, `qwhile_total`) stated as
Löwner inequalities against the weakest-precondition transformers `wpQCompPartial` (partial
correctness) and `wpQComp` (total correctness). In both, the precondition of the body is its
weakest precondition at the invariant, so the only hypotheses are the guard inequality of the
invariant and, for total correctness, termination of the loop.

## Main results

* `le_wpQCompPartial_qwhile`: an invariant `I` with
  `I ≤ wp_p(M, true ↦ wp_p(C, I), false ↦ Q)` lies below `wp_p(while M do C, Q)`;
* `le_wpQComp_qwhile`: an invariant `I` with `I ≤ wp(M, true ↦ wp(C, I), false ↦ Q)`
  lies below `wp(while M do C, Q)` when the loop terminates.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Loop

open EffectWP QHLTotal
open QHL (Effect)

variable {d : ℕ}

/-- Invariant rule of the loop, partial correctness, in weakest-precondition form. -/
theorem le_wpQCompPartial_qwhile (M : QComp d Bool) (C : QComp d Unit) {I Q : Effect d}
    (hstep : I ≤ wpQCompPartial M (fun b => cond b (wpQCompPartial C fun _ => I) Q)) :
    I ≤ wpQCompPartial (qwhile M C) (fun _ => Q) :=
  qPartial_iff_le_wpQCompPartial.1 <| qPartial_iff_qHoarePartialU.2 <|
    qwhile_partial M C hstep <| qPartial_iff_qHoarePartialU.1 <|
      qPartial_iff_le_wpQCompPartial.2 le_rfl

/-- Invariant rule of the loop, total correctness, in weakest-precondition form. -/
theorem le_wpQComp_qwhile (M : QComp d Bool) (C : QComp d Unit) {I Q : Effect d}
    (hstep : I ≤ wpQComp M (fun b => cond b (wpQComp C fun _ => I) Q))
    (hterm : qwhileTerminates M C) :
    I ≤ wpQComp (qwhile M C) (fun _ => Q) :=
  qTotal_iff_le_wpQComp.1 <|
    qwhile_total M C hstep (qTotal_iff_le_wpQComp.2 le_rfl) hterm

end CatCrypt.Quantum.Loop
