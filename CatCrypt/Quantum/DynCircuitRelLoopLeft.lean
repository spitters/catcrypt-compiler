/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitRelLoop

/-!
# One-sided loops of dynamic circuits in the relational logic

The one-sided loop rule of the outcome-relational judgement `qRHoareOut`: a loop
`DCircuit.whileBit` on the left against the trivial program `QComp.qpure ()` on the right
(Unruh's rule While1, POPL 2019). The rule needs termination of the loop: related programs have
equal total output traces, and `qpure ()` keeps the trace of its input.

The approximants of a terminating loop lose mass, so the induction over them uses the judgement
`qRHoareOutLeft`, in which the right marginals of the witnesses sum to a state below the right
input instead of equal to it. That judgement has a pure, a failure and a bind rule, and it passes
to limits of programs. At a total left program it gives `qRHoareOut` back: the dominated
marginal and the right input have equal traces, so their positive semidefinite difference is
zero.

## Main results

* `RelationalOutcome.qRHoareOutLeft` — the left program against the trivial one, with the right
  marginal dominated.
* `RelationalOutcome.qRHoareOutLeft_of_qRHoareOut`,
  `RelationalOutcome.qRHoareOut_of_left_of_total` — the two judgements agree at total programs.
* `RelationalOutcome.qRHoareOutLeft_qfail`, `RelationalOutcome.qRHoareOutLeft_qpure`,
  `RelationalOutcome.qRHoareOutLeft_qbind` — the structural rules.
* `RelationalOutcome.qRHoareOutLeft_of_tendsto`, `RelationalOutcome.qRHoareOutLeft_ωSup` —
  limits of related programs are related.
* `DCircuitRel.qRHoareOutLeft_loopIterate` — the approximants of a loop are related.
* `DCircuitRel.qRHoareOut_whileBit_left` — the one-sided loop rule with termination.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder Topology
open Matrix Filter

noncomputable section

namespace CatCrypt.Quantum.RelationalOutcome

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.PartialTrace

variable {d₁ d₂ : ℕ} {α γ : Type}

/-- The left program against the trivial one, with witnesses whose right marginals sum to a
state below the right input. -/
def qRHoareOutLeft [Fintype α] (P : Proj (d₁ * d₂)) (C : QComp d₁ α)
    (Q : α → Proj (d₁ * d₂)) : Prop :=
  ∀ ⦃ρ₁ : Matrix (Fin d₁) (Fin d₁) ℂ⦄ ⦃ρ₂ : Matrix (Fin d₂) (Fin d₂) ℂ⦄, QCoupling P ρ₁ ρ₂ →
    ∃ σ : α → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ,
      (∀ a, (σ a).PosSemidef ∧ SuppLE (σ a) (Q a)) ∧
      (∀ a, partialTrace₂ (σ a) = C.branch a ρ₁) ∧
      (ρ₂ - ∑ a, partialTrace₁ (σ a)).PosSemidef

/-- The outcome judgement against `qpure ()` gives the dominated judgement. -/
theorem qRHoareOutLeft_of_qRHoareOut [Fintype α] {P : Proj (d₁ * d₂)} {C : QComp d₁ α}
    {Q : α → Proj (d₁ * d₂)}
    (h : qRHoareOut P C (QComp.qpure () : QComp d₂ Unit) (fun a _ => Q a)) :
    qRHoareOutLeft P C Q := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ, h₁, h₂⟩ := h hc
  refine ⟨fun a => σ a (), fun a => hσ a (), fun a => ?_, ?_⟩
  · simpa using h₁ a
  · have e := h₂ ()
    simp only [QComp.qpure, ite_true, LinearMap.id_apply] at e
    rw [e, sub_self]
    exact PosSemidef.zero

/-- **Closing step.** At a left program that keeps the trace, the dominated judgement gives the
outcome judgement against `qpure ()`. -/
theorem qRHoareOut_of_left_of_total [Fintype α] {P : Proj (d₁ * d₂)} {C : QComp d₁ α}
    {Q : α → Proj (d₁ * d₂)} (h : qRHoareOutLeft P C Q)
    (hC : ∀ ρ : Matrix (Fin d₁) (Fin d₁) ℂ, ρ.PosSemidef →
      ∑ a, (C.branch a ρ).trace = ρ.trace) :
    qRHoareOut P C (QComp.qpure () : QComp d₂ Unit) (fun a _ => Q a) := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ, h₁, h₂⟩ := h hc
  have htr : (ρ₂ - ∑ a, partialTrace₁ (σ a)).trace = 0 := by
    rw [trace_sub, trace_sum, ← hc.trace_eq, ← hC ρ₁ hc.psd_fst, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [trace_partialTrace₁, ← h₁ a, trace_partialTrace₂]
  have hz : ρ₂ = ∑ a, partialTrace₁ (σ a) := sub_eq_zero.mp (h₂.trace_eq_zero_iff.mp htr)
  refine ⟨fun a _ => σ a, fun a _ => hσ a, fun a => ?_, fun _ => ?_⟩
  · simpa using h₁ a
  · simp only [QComp.qpure, ite_true]
    exact hz.symm

/-- The zero instrument on the left is related at every precondition and postcondition. -/
theorem qRHoareOutLeft_qfail [Fintype α] (P : Proj (d₁ * d₂)) (Q : α → Proj (d₁ * d₂)) :
    qRHoareOutLeft P (QComp.qfail : QComp d₁ α) Q := by
  intro ρ₁ ρ₂ hc
  refine ⟨fun _ => 0, fun _ => ⟨PosSemidef.zero, SuppLE.zero _⟩, fun a => ?_, ?_⟩
  · simp [QComp.qfail]
  · simpa using hc.psd_snd

/-- **Pure rule** of the dominated judgement. -/
theorem qRHoareOutLeft_qpure [Fintype α] {P : Proj (d₁ * d₂)}
    {Q : α → Proj (d₁ * d₂)} (a₀ : α) (h : P.Le (Q a₀)) :
    qRHoareOutLeft P (QComp.qpure a₀ : QComp d₁ α) Q := by
  classical
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ⟩ := hc
  refine ⟨fun a => if a = a₀ then σ else 0, fun a => ?_, fun a => ?_, ?_⟩
  · by_cases ha : a = a₀
    · subst ha
      simp only [ite_true]
      exact ⟨hσ.psd, hσ.supp.mono h⟩
    · simp only [ha, ite_false]
      exact ⟨PosSemidef.zero, SuppLE.zero _⟩
  · by_cases ha : a = a₀
    · subst ha
      simp [QComp.qpure, hσ.marg_fst]
    · simp [ha, QComp.qpure]
  · rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [ha]) (by simp)]
    simp only [ite_true, hσ.marg_snd, sub_self]
    exact PosSemidef.zero

/-- **Bind rule** of the dominated judgement. -/
theorem qRHoareOutLeft_qbind [Fintype α] [Fintype γ] {P : Proj (d₁ * d₂)}
    {Q : α → Proj (d₁ * d₂)} {R : γ → Proj (d₁ * d₂)} {C : QComp d₁ α}
    {f : α → QComp d₁ γ} (hC : qRHoareOutLeft P C Q)
    (hf : ∀ a, qRHoareOutLeft (Q a) (f a) R) :
    qRHoareOutLeft P (QComp.qbind C f) R := by
  intro ρ₁ ρ₂ hc
  obtain ⟨σ, hσ, h₁, h₂⟩ := hC hc
  have hc' : ∀ a, QCoupling (Q a) (partialTrace₂ (σ a)) (partialTrace₁ (σ a)) :=
    fun a => ⟨σ a, (hσ a).1, (hσ a).2, rfl, rfl⟩
  choose τ hτ hτ₁ hτ₂ using fun a => hf a (hc' a)
  refine ⟨fun c => ∑ a, τ a c, fun c => ⟨?_, ?_⟩, fun c => ?_, ?_⟩
  · exact posSemidef_sum _ fun a _ => (hτ a c).1
  · exact SuppLE.sum fun a _ => (hτ a c).2
  · rw [qbind_branch_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hτ₁ a c, h₁ a]
  · have e : ρ₂ - ∑ c, partialTrace₁ (∑ a, τ a c) = (ρ₂ - ∑ a, partialTrace₁ (σ a)) +
        ∑ a, (partialTrace₁ (σ a) - ∑ c, partialTrace₁ (τ a c)) := by
      simp only [map_sum, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun c a => partialTrace₁ (τ a c))]
      abel
    rw [e]
    exact h₂.add (posSemidef_sum _ fun a _ => hτ₂ a)

/-- **Limits of related programs are related** in the dominated judgement. If the branches of a
sequence of programs converge pointwise and the programs are related at every index, the limit
is related. -/
theorem qRHoareOutLeft_of_tendsto [Fintype α] {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    {C : ℕ → QComp d₁ α} {D : QComp d₁ α}
    (hC : ∀ a ρ, Tendsto (fun k => (C k).branch a ρ) atTop (𝓝 (D.branch a ρ)))
    (h : ∀ k, qRHoareOutLeft P (C k) Q) : qRHoareOutLeft P D Q := by
  intro ρ₁ ρ₂ hc
  choose σ hσ e₁ e₂ using fun k => h k hc
  -- the total trace of the branches is bounded along the sequence
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k, ∑ a, ((C k).branch a ρ₁).trace.re ≤ B := by
    have ht : Tendsto (fun k => ∑ a, ((C k).branch a ρ₁).trace.re) atTop
        (𝓝 (∑ a, (D.branch a ρ₁).trace.re)) :=
      tendsto_finsetSum _ fun a _ =>
        (Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.tendsto.comp
          (hC a ρ₁)
    obtain ⟨B, hB⟩ := ht.bddAbove_range
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  have htr : ∀ k a, (σ k a).trace.re = ((C k).branch a ρ₁).trace.re := by
    intro k a
    rw [← e₁ k a, trace_partialTrace₂]
  have hbd : ∀ k a i j, ‖σ k a i j‖ ≤ B := by
    intro k a i j
    calc ‖σ k a i j‖ ≤ (σ k a).trace.re :=
          norm_apply_le_trace_re_of_posSemidef (hσ k a).1 i j
      _ = ((C k).branch a ρ₁).trace.re := htr k a
      _ ≤ ∑ a', ((C k).branch a' ρ₁).trace.re :=
          Finset.single_le_sum (f := fun a' => ((C k).branch a' ρ₁).trace.re)
            (fun a' _ => by rw [← htr k a']; exact trace_re_nonneg_of_psd (hσ k a').1)
            (Finset.mem_univ a)
      _ ≤ B := hB k
  -- the families with entries bounded by `B` form a compact set
  have hS : IsCompact {F : α → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ |
      ∀ a i j, ‖F a i j‖ ≤ B} := by
    have : {F : α → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ | ∀ a i j, ‖F a i j‖ ≤ B} =
        Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
          Metric.closedBall (0 : ℂ) B := by
      ext F
      exact ⟨fun h a _ i _ j _ => by simpa using h a i j,
        fun h a i j => by simpa using h a trivial i trivial j trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall _ _
  have : FirstCountableTopology (Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin (d₁ * d₂) → Fin (d₁ * d₂) → ℂ))
  obtain ⟨τ, -, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := σ) fun k => hbd k
  have hlim' : ∀ a, Tendsto (fun k => σ (φ k) a) atTop (𝓝 (τ a)) := fun a =>
    tendsto_pi_nhds.1 hlim a
  refine ⟨τ, fun a => ⟨?_, ?_⟩, fun a => ?_, ?_⟩
  · exact IsClosed.mem_of_tendsto isClosed_setOfPred_posSemidef (hlim' a)
      (Eventually.of_forall fun k => (hσ (φ k) a).1)
  · have hc : Tendsto (fun k => (Q a).val * σ (φ k) a * (Q a).val) atTop
        (𝓝 ((Q a).val * τ a * (Q a).val)) :=
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).tendsto _).comp
        (hlim' a)
    exact tendsto_nhds_unique (hc.congr fun k => (hσ (φ k) a).2) (hlim' a)
  · have hA : Tendsto (fun k => partialTrace₂ (σ (φ k) a)) atTop (𝓝 (partialTrace₂ (τ a))) :=
      ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (hlim' a)
    exact tendsto_nhds_unique hA
      (((hC a ρ₁).comp hφ.tendsto_atTop).congr fun k => (e₁ (φ k) a).symm)
  · have hA : Tendsto (fun k => ρ₂ - ∑ a, partialTrace₁ (σ (φ k) a)) atTop
        (𝓝 (ρ₂ - ∑ a, partialTrace₁ (τ a))) :=
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun a _ =>
        ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (hlim' a))
    exact IsClosed.mem_of_tendsto isClosed_setOfPred_posSemidef hA
      (Eventually.of_forall fun k => e₂ (φ k))

/-- The chain form of the limit rule for completely positive instruments. -/
theorem qRHoareOutLeft_ωSup [Fintype α] {P : Proj (d₁ * d₂)} {Q : α → Proj (d₁ * d₂)}
    (c : OmegaCompletePartialOrder.Chain (CPComp d₁ α))
    (h : ∀ k, qRHoareOutLeft P (c k).toQComp Q) :
    qRHoareOutLeft P (OmegaCompletePartialOrder.ωSup c).toQComp Q :=
  qRHoareOutLeft_of_tendsto (fun a ρ => _root_.Quantum.SubInstrument.tendsto_branch_ωSup c a ρ) h

end CatCrypt.Quantum.RelationalOutcome

namespace CatCrypt.Quantum.DCircuitRel

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.RelationalOutcome

variable {n m d₂ : ℕ}

/-- The approximants of a loop are related to `qpure ()` at the invariant in the dominated
judgement. -/
theorem qRHoareOutLeft_loopIterate (b : Fin m) (body : DCircuit n m)
    (I : CReg m → Proj (2 ^ n * d₂))
    (hbody : ∀ s, s b = true → qRHoareOutLeft (I s) (body.denoteCP s).toQComp I) :
    ∀ (k : ℕ) (s : CReg m),
      qRHoareOutLeft (I s)
        (((DCircuit.loopStep b body.denoteCP)^[k] fun _ => CPComp.qfail) s).toQComp
        (fun t => if t b = false then I t else Proj.bot _) := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [Function.iterate_zero, id, CPComp.toQComp_qfail]
    exact qRHoareOutLeft_qfail _ _
  | succ k ih =>
    intro s
    simp only [Function.iterate_succ_apply', DCircuit.loopStep]
    cases hb : s b
    · classical
      simp only [Bool.false_eq_true, ite_false, CPComp.toQComp_qpure]
      exact qRHoareOutLeft_qpure s (by simp [hb, Proj.Le.refl])
    · simp only [ite_true, CPComp.toQComp_qbind]
      exact qRHoareOutLeft_qbind (hbody s hb) fun t => ih t

/-- **One-sided loop rule** (While1). An invariant that the body preserves where the guard holds
relates a terminating loop to `qpure ()`; at exit the invariant holds where the guard is
clear. -/
theorem qRHoareOut_whileBit_left (b : Fin m) (body : DCircuit n m)
    (I : CReg m → Proj (2 ^ n * d₂))
    (hbody : ∀ s, s b = true → qRHoareOutLeft (I s) (body.denoteCP s).toQComp I)
    (hterm : ∀ (s : CReg m) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), ρ.PosSemidef →
      ∑ t, (((DCircuit.whileBit b body).denoteCP s).toQComp.branch t ρ).trace = ρ.trace)
    (s : CReg m) :
    qRHoareOut (I s) ((DCircuit.whileBit b body).denoteCP s).toQComp
      (QComp.qpure () : QComp d₂ Unit)
      (fun t _ => if t b = false then I t else Proj.bot _) :=
  qRHoareOut_of_left_of_total
    (qRHoareOutLeft_ωSup _ fun k => qRHoareOutLeft_loopIterate b body I hbody k s) (hterm s)

end CatCrypt.Quantum.DCircuitRel
