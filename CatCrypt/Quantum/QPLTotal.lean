/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DeferredMeasurement

/-!
# Trace preservation of QPL programs without `fail`

The denotation of a QPL program without `fail` (`Deferral.noFail`) is a
trace-preserving instrument: for every input matrix `ρ` the traces of its
branches sum to `tr ρ`. Gates denote unitary channels, measurements denote
complete projective measurements, and `qbind` composes trace preservation.

## Main results

* `QComp.tsum_trace_qbind_of_tp` — a bind whose first instrument and whose
  continuations preserve the trace of their inputs preserves the trace.
* `tsum_trace_measureOps` — an instrument of measurement operators preserves the
  trace.
* `denote_tp_of_noFail` — a QPL program without `fail` denotes a
  trace-preserving instrument.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix

namespace CatCrypt.Quantum.QPL

open CatCrypt.Quantum.UnitaryChannel CatCrypt.Quantum.Measurement

variable {d : ℕ} {α β : Type}

/-- A bind preserves the trace of `ρ` when its first instrument preserves the
trace of `ρ` and each continuation preserves the trace of the corresponding
branch. -/
theorem QComp.tsum_trace_qbind_of_tp (I : QComp d α) (f : α → QComp d β)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hI : ∑' a, (I.branch a ρ).trace = ρ.trace)
    (hf : ∀ a, ∑' b, ((f a).branch b (I.branch a ρ)).trace = (I.branch a ρ).trace) :
    ∑' b, ((QComp.qbind I f).branch b ρ).trace = ρ.trace := by
  have hbranch : ∀ b, (QComp.qbind I f).branch b ρ =
      ∑' a, (f a).branch b (I.branch a ρ) := fun _ => rfl
  have hinner : ∀ b, (∑' a, (f a).branch b (I.branch a ρ)).trace =
      ∑' a, ((f a).branch b (I.branch a ρ)).trace := fun b =>
    trace_tsum (QComp.bind_summable I f b ρ)
  simp_rw [hbranch, hinner]
  have huncurry : Summable (Function.uncurry fun a b =>
      ((f a).branch b (I.branch a ρ)).trace) :=
    trace_summable (QComp.bind_uncurry_summable I f ρ)
  rw [huncurry.tsum_comm'
    (fun a => trace_summable ((f a).branch_summable (I.branch a ρ)))
    (fun b => trace_summable (QComp.bind_summable I f b ρ))]
  simp_rw [hf]
  exact hI

/-- An instrument of measurement operators preserves the trace. -/
theorem tsum_trace_measureOps [Fintype α] (M : MeasurementOps d α)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∑' a, ((measureOps M).branch a ρ).trace = ρ.trace := by
  rw [tsum_fintype]
  change ∑ a, (M.op a * ρ * (M.op a)ᴴ).trace = ρ.trace
  simp_rw [trace_mul_cycle (M.op _)]
  rw [← trace_sum, ← Finset.sum_mul, M.completeness, Matrix.one_mul]

/-- A unitary channel preserves the trace. -/
theorem tsum_trace_unitaryChannel (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    ∑' u, ((unitaryChannel U).branch u ρ).trace = ρ.trace := by
  rw [tsum_fintype, Fintype.sum_unique]
  change ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ).trace = ρ.trace
  rw [trace_mul_cycle, ← star_eq_conjTranspose, UnitaryGroup.star_mul_self, Matrix.one_mul]

/-- **Trace preservation.** A QPL program without `fail` denotes a
trace-preserving instrument: the traces of its branches at `ρ` sum to `tr ρ`. -/
theorem denote_tp_of_noFail {n : ℕ} :
    (p : QPL n α) → Deferral.noFail p → (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) →
      ∑' a, (p.denote.branch a ρ).trace = ρ.trace
  | .ret a, _, ρ => by
    rw [tsum_eq_single a fun b hb => by simp [XQPL.denote, QComp.qpure, hb]]
    simp [XQPL.denote, QComp.qpure]
  | .gate g k, h, ρ =>
    QComp.tsum_trace_qbind_of_tp _ _ ρ (tsum_trace_unitaryChannel _ ρ)
      fun _ => denote_tp_of_noFail k h _
  | .meas i t f, h, ρ =>
    QComp.tsum_trace_qbind_of_tp _ _ ρ (tsum_trace_measureOps _ ρ) fun b => by
      cases b
      · exact denote_tp_of_noFail f h.2 _
      · exact denote_tp_of_noFail t h.1 _
  | .fail, h, _ => absurd h id

end CatCrypt.Quantum.QPL
