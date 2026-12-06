/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Quantum.QSysCat
public import CatCrypt.Quantum.Loop.WhileOmega
public import CatCrypt.Quantum.QPLCP
public import CatCrypt.Quantum.QPLLoop

/-!
# The quantum while loop as the trace of the quantum system category

The guard `M : CPComp d Bool` and the body `C : CPComp d Unit` of a quantum while loop give a
quantum reactive system `whileSys M C` on the register `Fin d` with the boundary
`Unit ⊕ Unit → Unit ⊕ Unit`. On either event (`inl ()`: start, `inr ()`: loop back) one step
measures `M`; on `true` it runs `C` and answers `inr ()` (continue), on `false` it answers
`inl ()` (exit). The unbounded loopback `QRSys.loopbackω` of this system, the trace of the
traced symmetric monoidal category `QSysCat (Fin d)` (`QSysCat.tracedCategory`), has as its step
the quantum while loop `CPComp.qwhile M C`: the execution formula of the loop is the categorical
trace (Selinger, *Towards a quantum programming language*, MSCS 2004, §6).

The activation of the loopback with fuel `n` (`QRSys.fbRunFail`) is the bounded unfolding
`CPComp.unfold M C (n + 1)`, and both sides are suprema of these chains in Selinger's order
(`QRSys.fbRunω`, `CPComp.qwhile_eq_ωSup`).

## Main definitions

* `CPComp.whileSys M C`: the one-step system of the loop on the boundary `Unit ⊕ Unit`.

## Main results

* `CPComp.unfold_succ_eq`: the unfolding equation of the bounded unfoldings as `CPComp`s.
* `CPComp.fbRunFail_whileSys`: the fuel-`n` activation of the loopback is the unfolding
  `unfold M C (n + 1)`.
* `CPComp.loopbackω_whileSys_step`: the step of the loopback is `qwhile M C`.
* `QPLLoop.QPLW.loopbackω_whileSys_whileMeas`: the step of the loopback of the system of a
  `whileMeas` loop is the denotation of the loop.
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder

noncomputable section

namespace CatCrypt.Quantum

open ReactiveUC

namespace CPComp

variable {d : ℕ}

/-- The bounded unfolding with no pass allowed is the failing instrument. -/
theorem unfold_zero_eq (M : CPComp d Bool) (C : CPComp d Unit) : unfold M C 0 = qfail := by
  apply CPComp.ext
  simp [Loop.unfold_zero]

/-- The unfolding equation of the bounded unfoldings:
`W_{n+1} = M; (true ↦ C; W_n, false ↦ return)`. -/
theorem unfold_succ_eq (M : CPComp d Bool) (C : CPComp d Unit) (n : ℕ) :
    unfold M C (n + 1) =
      M.qbind fun b => cond b (C.qbind fun _ => unfold M C n) (qpure ()) := by
  apply CPComp.ext
  rw [toQComp_unfold, Loop.unfold_succ, toQComp_qbind, Loop.loopStep]
  congr 1
  funext b
  cases b <;> simp

/-- The one-step system of `while M do C` on the boundary `Unit ⊕ Unit → Unit ⊕ Unit`: on either
event it measures `M`; on `true` it runs `C` and answers `inr ()` (continue), on `false` it
answers `inl ()` (exit). -/
def whileSys (M : CPComp d Bool) (C : CPComp d Unit) :
    QRSys (Fin d) Unit (Unit ⊕ Unit) (Unit ⊕ Unit) where
  init := ()
  step _ _ := M.bind fun b =>
    cond b (C.bind fun _ => _root_.Quantum.SubInstrument.pure ((), .inr ()))
      (_root_.Quantum.SubInstrument.pure ((), .inl ()))

/-- Unfolding lemma of `whileSys`: a step. -/
theorem whileSys_step (M : CPComp d Bool) (C : CPComp d Unit) (t : Unit) (g : Unit ⊕ Unit) :
    (whileSys M C).step t g = M.bind fun b =>
      cond b (C.bind fun _ => _root_.Quantum.SubInstrument.pure ((), .inr ()))
        (_root_.Quantum.SubInstrument.pure ((), .inl ())) :=
  rfl

/-- The activation of the loopback of `whileSys M C` with fuel `n` is the bounded unfolding
`unfold M C (n + 1)`. -/
theorem fbRunFail_whileSys (M : CPComp d Bool) (C : CPComp d Unit) (n : ℕ)
    (g : Unit ⊕ Unit) (t : Unit) :
    (whileSys M C).fbRunFail n g t = (unfold M C (n + 1)).map fun u => ((), u) := by
  induction n generalizing g t with
  | zero =>
    rw [unfold_succ_eq, unfold_zero_eq, _root_.Quantum.SubInstrument.map_eq_bind_pure,
      QRSys.fbRunFail]
    simp only [whileSys_step, qbind, _root_.Quantum.SubInstrument.bind_assoc]
    congr 1
    funext b
    cases b <;> simp [qpure, qfail, _root_.Quantum.SubInstrument.bind_assoc]
  | succ n ih =>
    rw [unfold_succ_eq, _root_.Quantum.SubInstrument.map_eq_bind_pure, QRSys.fbRunFail]
    simp only [whileSys_step, qbind, _root_.Quantum.SubInstrument.bind_assoc]
    congr 1
    funext b
    cases b <;> simp [qpure, ih, _root_.Quantum.SubInstrument.bind_assoc,
      _root_.Quantum.SubInstrument.map_eq_bind_pure]

/-- **The while loop is the trace.** The step of the unbounded loopback of `whileSys M C`, the
trace of `QSysCat (Fin d)`, is the quantum while loop `qwhile M C`, its outcome paired with the
unit state. -/
theorem loopbackω_whileSys_step (M : CPComp d Bool) (C : CPComp d Unit) (t : Unit) (e : Unit) :
    (whileSys M C).loopbackω.step t e = (qwhile M C).map fun u => ((), u) := by
  rw [QRSys.loopbackω_step, qwhile_eq_ωSup, _root_.Quantum.SubInstrument.map_eq_bind_pure,
    _root_.Quantum.SubInstrument.ωSup_bind]
  apply le_antisymm
  · refine ωSup_le _ _ fun n => le_ωSup_of_le (n + 1) ?_
    change (whileSys M C).fbRunFail n _ t ≤ _
    rw [fbRunFail_whileSys, _root_.Quantum.SubInstrument.map_eq_bind_pure]
    exact le_rfl
  · refine ωSup_le _ _ fun n => le_ωSup_of_le n ?_
    change (unfold M C n).bind _ ≤ (whileSys M C).fbRunFail n _ t
    rw [fbRunFail_whileSys, _root_.Quantum.SubInstrument.map_eq_bind_pure]
    exact _root_.Quantum.SubInstrument.bind_mono_left (unfold_mono M C (Nat.le_succ n)) _

end CPComp

namespace QPLLoop.QPLW

variable {n : ℕ}

/-- The step of the loopback of the one-step system of `whileMeas i body` (guard: the
measurement of qubit `i`) is the completely positive denotation of the loop. -/
theorem loopbackω_whileSys_whileMeas (i : Fin n) (body : QPLW n Unit) (t : Unit) (e : Unit) :
    (CPComp.whileSys (cpMeasQubit i) body.denoteCP).loopbackω.step t e =
      (QPLW.whileMeas i body).denoteCP.map fun u => ((), u) :=
  CPComp.loopbackω_whileSys_step _ _ t e

end QPLLoop.QPLW

end CatCrypt.Quantum
