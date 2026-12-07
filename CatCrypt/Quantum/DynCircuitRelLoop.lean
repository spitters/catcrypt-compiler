/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitRel
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Loops of dynamic circuits in the relational logic

The lock-step loop rule of the outcome-relational judgement `qRHoareOut` at the loop
`DCircuit.whileBit` (Unruh's rule JointWhile, POPL 2019). The invariant is a family of
projectors indexed by the two classical registers; it vanishes where the two guards disagree,
so the two loops leave at the same round, and no termination hypothesis is needed. The proof
relates the approximants of the two loops by induction and passes to the limit: witnesses of
related programs are positive semidefinite with entries bounded by the trace of the input, so a
subsequence of them converges, and the limit witnesses relate the limit programs.

## Main results

* `RelationalOutcome.qRHoareOut_qfail`, `RelationalOutcome.qRHoareOut_bot` — the zero
  instruments, and the zero precondition.
* `RelationalOutcome.norm_apply_le_trace_re_of_posSemidef` — an entry of a positive
  semidefinite matrix is bounded by its trace.
* `RelationalOutcome.qRHoareOut_of_tendsto`, `RelationalOutcome.qRHoareOut_ωSup` — limits of
  related programs are related.
* `DCircuitRel.qRHoareOut_loopIterate` — the approximants of two loops are related.
* `DCircuitRel.qRHoareOut_whileBit` — the lock-step loop rule.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder Topology
open Matrix Filter

noncomputable section

namespace CatCrypt.Quantum.RelationalOutcome

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.PartialTrace

variable {d₁ d₂ : ℕ} {α β : Type}

/-- The zero instruments are related at every precondition and postcondition. -/
theorem qRHoareOut_qfail [Fintype α] [Fintype β] (P : Proj (d₁ * d₂))
    (Q : α → β → Proj (d₁ * d₂)) :
    qRHoareOut P (QComp.qfail : QComp d₁ α) (QComp.qfail : QComp d₂ β) Q := by
  intro ρ₁ ρ₂ _
  refine ⟨fun _ _ => 0, fun _ _ => ⟨PosSemidef.zero, SuppLE.zero _⟩, fun a => ?_, fun b => ?_⟩ <;>
    simp [QComp.qfail]

/-- At the zero precondition every pair of programs is related: the coupled inputs are zero. -/
theorem qRHoareOut_bot [Fintype α] [Fintype β] (C₁ : QComp d₁ α) (C₂ : QComp d₂ β)
    (Q : α → β → Proj (d₁ * d₂)) : qRHoareOut (Proj.bot (d₁ * d₂)) C₁ C₂ Q := by
  rintro ρ₁ ρ₂ ⟨σ, hσ⟩
  obtain rfl : σ = 0 := eq_zero_of_suppLE_bot hσ.supp
  obtain rfl : ρ₁ = 0 := by rw [← hσ.marg_fst, map_zero]
  obtain rfl : ρ₂ = 0 := by rw [← hσ.marg_snd, map_zero]
  refine ⟨fun _ _ => 0, fun _ _ => ⟨PosSemidef.zero, SuppLE.zero _⟩, fun a => ?_, fun b => ?_⟩ <;>
    simp

/-- An entry of a positive semidefinite matrix is bounded by the real part of its trace. -/
theorem norm_apply_le_trace_re_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (h : M.PosSemidef) (i j : Fin n) : ‖M i j‖ ≤ M.trace.re := by
  classical
  have hre : ∀ k, M k k = ((M k k).re : ℂ) := fun k =>
    (Complex.ext rfl (Complex.nonneg_iff.mp (h.diag_nonneg (i := k))).2.symm)
  have hd : ∀ k, 0 ≤ (M k k).re := fun k => (Complex.nonneg_iff.mp (h.diag_nonneg (i := k))).1
  have htr : M.trace.re = ∑ k, (M k k).re := by
    simp only [trace, diag_apply, Complex.re_sum]
  by_cases hij : i = j
  · subst hij
    rw [hre i, Complex.norm_real, Real.norm_of_nonneg (hd i), htr]
    exact Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ i)
  · have hpair : (M i i).re + (M j j).re ≤ M.trace.re := by
      rw [htr, ← Finset.sum_pair (f := fun k => (M k k).re) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hd k
    have hsq : ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by
      have hN := (h.submatrix ![i, j]).det_nonneg
      rw [det_fin_two] at hN
      have hji : M j i = star (M i j) := (h.1.apply j i).symm
      simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hji] at hN
      rw [hre i, hre j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hN
      norm_cast at hN
      linarith
    nlinarith [norm_nonneg (M i j), hd i, hd j]

/-- **Limits of related programs are related.** If the branches of two sequences of programs
converge pointwise and the programs are related at every index, the limits are related. -/
theorem qRHoareOut_of_tendsto [Fintype α] [Fintype β] {P : Proj (d₁ * d₂)}
    {Q : α → β → Proj (d₁ * d₂)} {C₁ : ℕ → QComp d₁ α} {C₂ : ℕ → QComp d₂ β}
    {D₁ : QComp d₁ α} {D₂ : QComp d₂ β}
    (h₁ : ∀ a ρ, Tendsto (fun k => (C₁ k).branch a ρ) atTop (𝓝 (D₁.branch a ρ)))
    (h₂ : ∀ b ρ, Tendsto (fun k => (C₂ k).branch b ρ) atTop (𝓝 (D₂.branch b ρ)))
    (h : ∀ k, qRHoareOut P (C₁ k) (C₂ k) Q) : qRHoareOut P D₁ D₂ Q := by
  intro ρ₁ ρ₂ hc
  choose σ hσ e₁ e₂ using fun k => h k hc
  -- the total trace of the left branches is bounded along the sequence
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k, ∑ a, ((C₁ k).branch a ρ₁).trace.re ≤ B := by
    have ht : Tendsto (fun k => ∑ a, ((C₁ k).branch a ρ₁).trace.re) atTop
        (𝓝 (∑ a, (D₁.branch a ρ₁).trace.re)) :=
      tendsto_finsetSum _ fun a _ =>
        (Complex.continuous_re.comp continuous_id.matrix_trace).continuousAt.tendsto.comp
          (h₁ a ρ₁)
    obtain ⟨B, hB⟩ := ht.bddAbove_range
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  have htr : ∀ k a, ∑ b, (σ k a b).trace.re = ((C₁ k).branch a ρ₁).trace.re := by
    intro k a
    rw [← e₁ k a, trace_sum, Complex.re_sum]
    simp only [trace_partialTrace₂]
  have hbd : ∀ k a b i j, ‖σ k a b i j‖ ≤ B := by
    intro k a b i j
    calc ‖σ k a b i j‖ ≤ (σ k a b).trace.re :=
          norm_apply_le_trace_re_of_posSemidef (hσ k a b).1 i j
      _ ≤ ∑ b', (σ k a b').trace.re :=
          Finset.single_le_sum (f := fun b' => (σ k a b').trace.re)
            (fun b' _ => trace_re_nonneg_of_psd (hσ k a b').1) (Finset.mem_univ b)
      _ = ((C₁ k).branch a ρ₁).trace.re := htr k a
      _ ≤ ∑ a', ((C₁ k).branch a' ρ₁).trace.re :=
          Finset.single_le_sum (f := fun a' => ((C₁ k).branch a' ρ₁).trace.re)
            (fun a' _ => by rw [← htr k a']; exact Finset.sum_nonneg fun b' _ =>
              trace_re_nonneg_of_psd (hσ k a' b').1) (Finset.mem_univ a)
      _ ≤ B := hB k
  -- the families with entries bounded by `B` form a compact set
  have hS : IsCompact {F : α → β → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ |
      ∀ a b i j, ‖F a b i j‖ ≤ B} := by
    have : {F : α → β → Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ | ∀ a b i j, ‖F a b i j‖ ≤ B} =
        Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
          Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) B := by
      ext F
      exact ⟨fun h a _ b _ i _ j _ => by simpa using h a b i j,
        fun h a b i j => by simpa using h a trivial b trivial i trivial j trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have : FirstCountableTopology (Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin (d₁ * d₂) → Fin (d₁ * d₂) → ℂ))
  obtain ⟨τ, -, φ, hφ, hlim⟩ := hS.tendsto_subseq (x := σ) fun k => hbd k
  have hlim' : ∀ a b, Tendsto (fun k => σ (φ k) a b) atTop (𝓝 (τ a b)) := fun a b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim a) b
  refine ⟨τ, fun a b => ⟨?_, ?_⟩, fun a => ?_, fun b => ?_⟩
  · exact IsClosed.mem_of_tendsto isClosed_setOfPred_posSemidef (hlim' a b)
      (Eventually.of_forall fun k => (hσ (φ k) a b).1)
  · have hc : Tendsto (fun k => (Q a b).val * σ (φ k) a b * (Q a b).val) atTop
        (𝓝 ((Q a b).val * τ a b * (Q a b).val)) :=
      (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).tendsto _).comp
        (hlim' a b)
    exact tendsto_nhds_unique (hc.congr fun k => (hσ (φ k) a b).2) (hlim' a b)
  · have hA : Tendsto (fun k => ∑ b, partialTrace₂ (σ (φ k) a b)) atTop
        (𝓝 (∑ b, partialTrace₂ (τ a b))) :=
      tendsto_finsetSum _ fun b _ =>
        ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (hlim' a b)
    exact tendsto_nhds_unique hA
      (((h₁ a ρ₁).comp hφ.tendsto_atTop).congr fun k => (e₁ (φ k) a).symm)
  · have hA : Tendsto (fun k => ∑ a, partialTrace₁ (σ (φ k) a b)) atTop
        (𝓝 (∑ a, partialTrace₁ (τ a b))) :=
      tendsto_finsetSum _ fun a _ =>
        ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (hlim' a b)
    exact tendsto_nhds_unique hA
      (((h₂ b ρ₂).comp hφ.tendsto_atTop).congr fun k => (e₂ (φ k) b).symm)

/-- The chain form for completely positive instruments. -/
theorem qRHoareOut_ωSup [Fintype α] [Fintype β] {P : Proj (d₁ * d₂)}
    {Q : α → β → Proj (d₁ * d₂)} (c₁ : OmegaCompletePartialOrder.Chain (CPComp d₁ α))
    (c₂ : OmegaCompletePartialOrder.Chain (CPComp d₂ β))
    (h : ∀ k, qRHoareOut P (c₁ k).toQComp (c₂ k).toQComp Q) :
    qRHoareOut P (OmegaCompletePartialOrder.ωSup c₁).toQComp
      (OmegaCompletePartialOrder.ωSup c₂).toQComp Q :=
  qRHoareOut_of_tendsto
    (fun a ρ => _root_.Quantum.SubInstrument.tendsto_branch_ωSup c₁ a ρ)
    (fun b ρ => _root_.Quantum.SubInstrument.tendsto_branch_ωSup c₂ b ρ) h

end CatCrypt.Quantum.RelationalOutcome

namespace CatCrypt.Quantum.DCircuitRel

open CatCrypt.Quantum.RelationalWP CatCrypt.Quantum.RelationalOutcome

variable {n m : ℕ}

/-- The approximants of the two loops are related at the invariant. -/
theorem qRHoareOut_loopIterate {m' d : ℕ} (b : Fin m) (b' : Fin m') (body : DCircuit n m)
    (body' : DCircuit d m') (I : CReg m → CReg m' → Proj (2 ^ n * 2 ^ d))
    (hsync : ∀ s s', s b ≠ s' b' → I s s' = Proj.bot _)
    (hbody : ∀ s s', s b = true → s' b' = true →
      qRHoareOut (I s s') (body.denoteCP s).toQComp (body'.denoteCP s').toQComp I) :
    ∀ (k : ℕ) (s : CReg m) (s' : CReg m'),
      qRHoareOut (I s s')
        (((DCircuit.loopStep b body.denoteCP)^[k] fun _ => CPComp.qfail) s).toQComp
        (((DCircuit.loopStep b' body'.denoteCP)^[k] fun _ => CPComp.qfail) s').toQComp
        (fun t t' => if t b = false ∧ t' b' = false then I t t' else Proj.bot _) := by
  intro k
  induction k with
  | zero =>
    intro s s'
    simp only [Function.iterate_zero, id, CPComp.toQComp_qfail]
    exact qRHoareOut_qfail _ _
  | succ k ih =>
    intro s s'
    simp only [Function.iterate_succ_apply', DCircuit.loopStep]
    cases hb : s b <;> cases hb' : s' b'
    · classical
      simp only [Bool.false_eq_true, ite_false, CPComp.toQComp_qpure]
      exact qRHoareOut_qpure s s' (by simp [hb, hb', Proj.Le.refl])
    · rw [hsync s s' (by simp [hb, hb'])]; exact qRHoareOut_bot _ _ _
    · rw [hsync s s' (by simp [hb, hb'])]; exact qRHoareOut_bot _ _ _
    · simp only [ite_true, CPComp.toQComp_qbind]
      exact qRHoareOut_qbind (hbody s s' hb hb') fun t t' => ih t t'

/-- **Loops in lock step** (JointWhile). An invariant that forces the two guards to agree and
that the bodies preserve where both guards hold relates the two loops; at exit the invariant
holds where both guards are clear. -/
theorem qRHoareOut_whileBit {m' d : ℕ} (b : Fin m) (b' : Fin m') (body : DCircuit n m)
    (body' : DCircuit d m') (I : CReg m → CReg m' → Proj (2 ^ n * 2 ^ d))
    (hsync : ∀ s s', s b ≠ s' b' → I s s' = Proj.bot _)
    (hbody : ∀ s s', s b = true → s' b' = true →
      qRHoareOut (I s s') (body.denoteCP s).toQComp (body'.denoteCP s').toQComp I)
    (s : CReg m) (s' : CReg m') :
    qRHoareOut (I s s') ((DCircuit.whileBit b body).denoteCP s).toQComp
      ((DCircuit.whileBit b' body').denoteCP s').toQComp
      (fun t t' => if t b = false ∧ t' b' = false then I t t' else Proj.bot _) :=
  qRHoareOut_ωSup _ _ fun k => qRHoareOut_loopIterate b b' body body' I hsync hbody k s s'

end CatCrypt.Quantum.DCircuitRel
