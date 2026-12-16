/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.DynRefinesWP
public import CatCrypt.Quantum.DynKernelReplace
public import CatCryptCore.ForMathlib.Matrix.TraceInequalities
public import CatCryptCore.Refinement.RRelWRPQuantumUpTo

/-!
# Refinement of dynamic circuits up to an error on a set of states

`prob c Q s ρ` is the expectation `tr(wp c Q s · ρ)` of the weakest precondition of a dynamic
circuit. `DRefinesOn S ε c a` states that `prob a Q s ρ ≤ prob c Q s ρ + ε tr ρ` for every
postcondition `Q`, register `s` and positive semidefinite `ρ` in `S`.

## Main results

* `refinesOn_of_dRefines`: exact refinement `DRefines` is refinement up to `0` on every set.
* `DRefinesOn.trans`: errors add under vertical composition.
* `DRefinesOn.prob_ge`: transport of a lower bound on an outcome probability.
* `DRefinesOn.seq_right`, `DRefinesOn.seq_left`: a common continuation, and a common prefix
  whose branches map the state set into the set of the refinement.
* `approx_kernel_refinesOn`: gate lists whose matrices are within `ε` up to a phase refine each
  other up to `2 ε` on all states.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.QPLWP
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QHL (Effect)
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.Optimization.DynRefinesWP

noncomputable section

namespace CatCrypt.Quantum.Optimization

variable {n m : ℕ}

/-- The expectation of the weakest precondition of c at Q from the register s in ρ. -/
def prob (c : DCircuit n m) (Q : CReg m → Effect (2 ^ n)) (s : CReg m)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  ((DCircuit.wp c Q s).val * ρ).trace.re

/-- The circuit c refines a up to ε on the positive operators of S. -/
def DRefinesOn (S : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) (ε : ℝ) (c a : DCircuit n m) :
    Prop :=
  ∀ Q s, ∀ ρ ∈ S, ρ.PosSemidef → prob a Q s ρ ≤ prob c Q s ρ + ε * ρ.trace.re

/-- Exact refinement is refinement up to 0 on every set. -/
theorem refinesOn_of_dRefines {c a : DCircuit n m} (h : DRefines c a)
    (S : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) : DRefinesOn S 0 c a := by
  intro Q s ρ _ hρ
  have hle : DCircuit.wp a Q s ≤ DCircuit.wp c Q s := h Q s
  have hd : ((DCircuit.wp c Q s).val - (DCircuit.wp a Q s).val).PosSemidef := hle
  have := Matrix.PosSemidef.re_trace_mul_nonneg hd hρ
  simp only [prob, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at this ⊢
  linarith

/-- Vertical pasting: errors add. -/
theorem DRefinesOn.trans {S : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)} {ε₁ ε₂ : ℝ}
    {c b a : DCircuit n m} (h₂ : DRefinesOn S ε₂ c b) (h₁ : DRefinesOn S ε₁ b a) :
    DRefinesOn S (ε₁ + ε₂) c a := by
  intro Q s ρ hS hρ
  have h1 := h₁ Q s ρ hS hρ
  have h2 := h₂ Q s ρ hS hρ
  linarith

/-- Transport of a lower bound on an outcome probability. -/
theorem DRefinesOn.prob_ge {S : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)} {ε : ℝ}
    {c a : DCircuit n m} (h : DRefinesOn S ε c a) {Q : CReg m → Effect (2 ^ n)} {s : CReg m}
    {ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hS : ρ ∈ S) (hρ : ρ.PosSemidef) {r : ℝ}
    (hr : r ≤ prob a Q s ρ) : r - ε * ρ.trace.re ≤ prob c Q s ρ := by
  have := h Q s ρ hS hρ
  linarith

/-- Horizontal pasting on the right: a common continuation. -/
theorem DRefinesOn.seq_right {S : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)} {ε : ℝ}
    {c a : DCircuit n m} (h : DRefinesOn S ε c a) (r : DCircuit n m) :
    DRefinesOn S ε (.seq c r) (.seq a r) := by
  intro Q s ρ hS hρ
  exact h (DCircuit.wp r Q) s ρ hS hρ

/-- Horizontal pasting on the left: a common prefix whose branches map S into T. -/
theorem DRefinesOn.seq_left {S T : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)} {ε : ℝ}
    (hε : 0 ≤ ε) {c a : DCircuit n m} (p : DCircuit n m) (h : DRefinesOn T ε c a)
    (hp : ∀ s t, ∀ ρ ∈ S, (p.denoteCP s).toQComp.branch t ρ ∈ T) :
    DRefinesOn S ε (.seq p c) (.seq p a) := by
  intro Q s ρ hS hρ
  have key : ∀ X : DCircuit n m, prob (.seq p X) Q s ρ
      = ∑ t, prob X Q t ((p.denoteCP s).toQComp.branch t ρ) := by
    intro X
    simp only [prob]
    change ((DCircuit.wp p (DCircuit.wp X Q) s).val * ρ).trace.re = _
    rw [DCircuit.wp_eq_wpQComp_denoteCP, EffectWP.wpQComp_adequacy, Complex.re_sum]
  have hpsd : ∀ t, ((p.denoteCP s).toQComp.branch t ρ).PosSemidef :=
    fun t => (p.denoteCP s).toQComp.branch_psd t ρ hρ
  have hsum : ∑ t, ((p.denoteCP s).toQComp.branch t ρ).trace.re ≤ ρ.trace.re := by
    have h1 := Matrix.PosSemidef.re_trace_mul_nonneg
      (EffectWP.qcomp_dual_one_le_one (p.denoteCP s).toQComp) hρ
    have h2 : ((∑ t, dualMap ((p.denoteCP s).toQComp.branch t)
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) * ρ).trace
        = ∑ t, ((p.denoteCP s).toQComp.branch t ρ).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun t _ => by grind [dual_spec]
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.one_mul, h2, Complex.sub_re,
      Complex.re_sum] at h1
    linarith
  rw [key, key]
  calc ∑ t, prob a Q t ((p.denoteCP s).toQComp.branch t ρ)
      ≤ ∑ t, (prob c Q t ((p.denoteCP s).toQComp.branch t ρ)
        + ε * ((p.denoteCP s).toQComp.branch t ρ).trace.re) :=
        Finset.sum_le_sum fun t _ => h Q t _ (hp s t ρ hS) (hpsd t)
    _ = ∑ t, prob c Q t ((p.denoteCP s).toQComp.branch t ρ)
        + ε * ∑ t, ((p.denoteCP s).toQComp.branch t ρ).trace.re := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith

/-- The weakest precondition of a gate segment is the Heisenberg conjugate of the postcondition
by the unitary of the circuit. -/
theorem wp_ofCircuit_val (c : Circuit n) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    (DCircuit.wp (DCircuit.ofCircuit c : DCircuit n m) Q s).val
      = (RoutingPerm.circuitUnitary c : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ * (Q s).val
        * (RoutingPerm.circuitUnitary c : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  rw [DCircuit.wp_eq_wpQComp_denoteCP, DCircuit.denoteCP_ofCircuit]
  simp only [CPComp.toQComp_qbind, CPComp.toQComp_qpure, EffectWP.wpQComp_qbind,
    EffectWP.wpQComp_qpure, cpUnitaryDenote_toQComp, RoutingPerm.unitaryDenote_eq_channel]
  exact EffectWP.wpQComp_unitaryChannel _ _

/-- The expectation at a gate segment is the expectation of the effect at the conjugated state. -/
theorem prob_ofCircuit (c : Circuit n) (Q : CReg m → Effect (2 ^ n)) (s : CReg m)
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    prob (DCircuit.ofCircuit c : DCircuit n m) Q s ρ
      = ((Q s).val * ((RoutingPerm.circuitUnitary c : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) * ρ
        * (RoutingPerm.circuitUnitary c : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ)).trace.re := by
  rw [prob, wp_ofCircuit_val]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- A kernel within ε in operator norm up to a phase, as a refinement up to 2 ε. -/
theorem approx_kernel_refinesOn (K K' : List (Gate n)) (z : ℂ) (hz : ‖z‖ = 1) {ε : ℝ}
    (hU : ‖listMatrix K' - z • listMatrix K‖ ≤ ε) :
    DRefinesOn Set.univ (2 * ε) (DCircuit.ofCircuit (Circuit.ofList K') : DCircuit n m)
      (DCircuit.ofCircuit (Circuit.ofList K)) := by
  intro Q s ρ _ hρ
  rw [prob_ofCircuit, prob_ofCircuit]
  have hK : (RoutingPerm.circuitUnitary (Circuit.ofList K) :
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = listMatrix K := rfl
  have hK' : (RoutingPerm.circuitUnitary (Circuit.ofList K') :
      Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = listMatrix K' := rfl
  have hE : ‖(Q s).val‖ ≤ 1 :=
    CatCrypt.Refinement.ChannelWRP.norm_le_one_of_isEffect ⟨(Q s).psd, (Q s).le_one⟩
  have hcc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have hn1 : ‖z • listMatrix K‖ ≤ 1 := by
    rw [norm_smul, hz, one_mul, ← hK]; exact CatCrypt.Refinement.ChannelWRP.norm_unitary_le_one _
  have hn2 : ‖listMatrix K'‖ ≤ 1 := by
    rw [← hK']; exact CatCrypt.Refinement.ChannelWRP.norm_unitary_le_one _
  have h1 := Matrix.re_trace_mul_le_add_traceNorm_sub hE
    (listMatrix K * ρ * (listMatrix K)ᴴ) (listMatrix K' * ρ * (listMatrix K')ᴴ)
  have h2 := Matrix.traceNorm_mul_mul_conjTranspose_sub_le hn1 hn2 hρ
  have h3 : (z • listMatrix K) * ρ * (z • listMatrix K)ᴴ
      = listMatrix K * ρ * (listMatrix K)ᴴ := by
    have := UnitaryChannel.conjugate_smul_unit z hcc (listMatrix K)
    simpa [UnitaryChannel.conjugate_apply] using congrArg (fun f => f ρ) this
  rw [h3] at h2
  have h4 : ‖z • listMatrix K - listMatrix K'‖ ≤ ε := by rwa [norm_sub_rev]
  have htr : 0 ≤ ρ.trace.re := by rw [← hρ.traceNorm_eq]; exact Matrix.traceNorm_nonneg _
  rw [hK, hK']
  nlinarith

end CatCrypt.Quantum.Optimization
