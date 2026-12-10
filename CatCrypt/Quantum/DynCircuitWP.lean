/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuit
public import CatCrypt.Quantum.QPLWToDyn
public import CatCrypt.Quantum.QPLLoop
public import CatCrypt.Quantum.DynCircuitFunctor
public import CatCryptCore.Tactics.ScottInduction

/-!
# Weakest preconditions of dynamic circuits

A program logic for dynamic circuits `DCircuit n m`. A postcondition is an effect on the `n`
qubits for every value of the classical register (a register-indexed effect
`CReg m → Effect (2 ^ n)`), and the weakest precondition `DCircuit.wp c Q` is again
register-indexed. Its clauses are those of `QPLLoop.QPLW.wp`: the Heisenberg dual of the gate,
measurement and reset instruments, the composition of transformers at sequencing, the case split
on the register at `ifBit`, and at `whileBit` the dual of the denotation, the least fixed point
`DCircuit.whileLfp` of the one-step unfolding. The weakest precondition of a loop is the least
fixed point of the transformer `W ↦ if b then wp body W else Q` (`wp_whileBit_unfold`,
`wp_whileBit_le_of_prefixed`), proved by Scott induction along the Kleene chain of the denotation.

The partial-correctness transformer `DCircuit.wlp`, which counts divergence and failure as
success, satisfies the loop rule from an invariant (`le_wlp_whileBit`), also by Scott induction.

The frame rule states that a circuit placed on the first `n` of `n + k` qubits
(`DCircuit.lift`) maps a postcondition `Q s ⊗ F` to `wp c Q s ⊗ F`: the effect `F` on the
other `k` qubits is untouched.

Search words: weakest precondition, dynamic circuit, program logic, frame rule, loop rule,
invariant, Scott induction, mid-circuit measurement.

## Main definitions

* `DCircuit.wp c Q`: the weakest precondition of a dynamic circuit at a register-indexed
  postcondition
* `DCircuit.wlp c Q`: the partial-correctness (weakest liberal) precondition
* `DCircuit.liftEffect k E F`: the effect `E ⊗ F` on `n + k` qubits

## Main results

* `DCircuit.wp_eq_wpQComp_denoteCP`: soundness, `wp c Q s` is the Heisenberg dual of the
  denotation from register `s`
* `DCircuit.wp_ofQPLW`: through the compiler `DCircuit.ofQPLW`, `wp` is `QPLLoop.QPLW.wp`
* `DCircuit.wp_whileBit_unfold`, `DCircuit.wp_whileBit_le_of_prefixed`: the weakest
  precondition of a loop is the least fixed point of its transformer
* `DCircuit.le_wlp_whileBit`: the loop rule of partial correctness from an invariant
* `DCircuit.wp_lift`: the frame rule for `DCircuit.lift`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder MatrixOrder Topology
open Filter OmegaCompletePartialOrder
open CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QHLTotal
open CatCrypt.Quantum.QHL (Effect)
open CatCrypt.Quantum.EffectAlgebra (wpQComp_mono)

noncomputable section

namespace CatCrypt.Quantum

namespace DCircuit

variable {n m : ℕ}

/-- The Kronecker product on the product index type. -/
local infixl:100 " ⊗ᵏ " => Matrix.kroneckerMap (· * ·)

/-! ## Weakest preconditions along chains of instruments -/

section Chain

variable {d : ℕ} {α : Type}

/-- The dual of the branches of a chain of instruments converges to the dual of the branch of
its supremum. -/
theorem tendsto_dualMap_ωSup (c : Chain (CPComp d α)) (a : α)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    Tendsto (fun j => dualMap ((c j).branch a) Y) atTop
      (𝓝 (dualMap ((ωSup c).branch a) Y)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [dualMap_apply]
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  exact (((_root_.Quantum.SubInstrument.tendsto_branch_ωSup c a (matUnit j i)).apply_nhds
    l).apply_nhds k).const_mul _

variable [Fintype α]

/-- The weakest precondition of the supremum of a chain is the limit of the weakest
preconditions of its elements. -/
theorem tendsto_wpQComp_ωSup (c : Chain (CPComp d α)) (Q : α → Effect d) :
    Tendsto (fun j => (wpQComp (c j).toQComp Q).val) atTop
      (𝓝 (wpQComp (ωSup c).toQComp Q).val) := by
  simp only [wpQComp_val, CPComp.toQComp_branch]
  exact tendsto_finsetSum _ fun a _ => tendsto_dualMap_ωSup c a _

/-- The partial-correctness transformer of the supremum of a chain is the limit of those of its
elements. -/
theorem tendsto_wpQCompPartial_ωSup (c : Chain (CPComp d α)) (Q : α → Effect d) :
    Tendsto (fun j => (wpQCompPartial (c j).toQComp Q).val) atTop
      (𝓝 (wpQCompPartial (ωSup c).toQComp Q).val) := by
  simp only [wpQCompPartial_val]
  exact (tendsto_const_nhds.sub (tendsto_wpQComp_ωSup c _)).add (tendsto_wpQComp_ωSup c Q)

/-- An upper bound of the weakest preconditions of a chain bounds that of its supremum. -/
theorem wpQComp_ωSup_le (c : Chain (CPComp d α)) (Q : α → Effect d) {E : Effect d}
    (h : ∀ j, wpQComp (c j).toQComp Q ≤ E) : wpQComp (ωSup c).toQComp Q ≤ E := by
  change (E.val - (wpQComp (ωSup c).toQComp Q).val).PosSemidef
  exact Matrix.isClosed_posSemidef.mem_of_tendsto
    (tendsto_const_nhds.sub (tendsto_wpQComp_ωSup c Q)) (Eventually.of_forall h)

/-- A lower bound of the partial-correctness transformers of a chain bounds that of its
supremum. -/
theorem le_wpQCompPartial_ωSup (c : Chain (CPComp d α)) (Q : α → Effect d) {E : Effect d}
    (h : ∀ j, E ≤ wpQCompPartial (c j).toQComp Q) : E ≤ wpQCompPartial (ωSup c).toQComp Q := by
  change ((wpQCompPartial (ωSup c).toQComp Q).val - E.val).PosSemidef
  exact Matrix.isClosed_posSemidef.mem_of_tendsto
    ((tendsto_wpQCompPartial_ωSup c Q).sub tendsto_const_nhds) (Eventually.of_forall h)

end Chain

/-! ## The weakest precondition -/

/-- The weakest precondition of a dynamic circuit at a register-indexed postcondition: the dual
of the gate, measurement and reset instruments, the composition of transformers at `seq`, the
case split on the register at `ifBit`, and the dual of the least fixed point of the loop's
one-step unfolding at `whileBit`. -/
def wp : DCircuit n m → (CReg m → Effect (2 ^ n)) → CReg m → Effect (2 ^ n)
  | .skip, Q => Q
  | .gate g, Q => fun s => wpQComp (GateUnitarity.denoteGateU g) fun _ => Q s
  | .seq c₁ c₂, Q => wp c₁ (wp c₂ Q)
  | .measure i b, Q => fun s =>
    wpQComp (QPL.QPL.measQubit i) fun r => Q (Function.update s b r)
  | .reset i, Q => fun s => wpQComp (cpReset i).toQComp fun _ => Q s
  | .ifBit b c₁ c₂, Q => fun s => if s b then wp c₁ Q s else wp c₂ Q s
  | .assign f, Q => fun s => Q (f s)
  | .whileBit b body, Q => fun s => wpQComp (whileLfp b body.denoteCP s).toQComp Q

/-- **Soundness**: the weakest precondition at register `s` is the Heisenberg dual of the
denotation from `s`. -/
theorem wp_eq_wpQComp_denoteCP (c : DCircuit n m) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp c Q s = wpQComp (c.denoteCP s).toQComp Q := by
  induction c generalizing Q s with
  | skip => simp [wp, denoteCP, CPComp.toQComp_qpure, wpQComp_qpure]
  | gate g =>
    simp [wp, denoteCP, CPComp.toQComp_qbind, CPComp.toQComp_qpure, wpQComp_qbind,
      wpQComp_qpure, cpGate_toQComp]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [wp, denoteCP, CPComp.toQComp_qbind, wpQComp_qbind, ih₁]
    congr 1
    funext t
    exact ih₂ Q t
  | measure i b =>
    simp [wp, denoteCP, CPComp.toQComp_qbind, CPComp.toQComp_qpure, wpQComp_qbind,
      wpQComp_qpure, cpMeasQubit_toQComp]
  | reset i =>
    simp [wp, denoteCP, CPComp.toQComp_qbind, CPComp.toQComp_qpure, wpQComp_qbind,
      wpQComp_qpure]
  | ifBit b c₁ c₂ ih₁ ih₂ =>
    by_cases h : s b <;> simp [wp, denoteCP, h, ih₁, ih₂]
  | whileBit b body _ => rfl
  | assign f => simp [wp, denoteCP, CPComp.toQComp_qpure, wpQComp_qpure]

/-- The weakest precondition of an assignment substitutes in the postcondition. -/
@[simp, grind =]
theorem wp_assign (f : CReg m → CReg m) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp (.assign f : DCircuit n m) Q s = Q (f s) := rfl

/-- Discarding the outcome after an instrument does not change the weakest precondition of a
postcondition that ignores it. -/
theorem wpQComp_qbind_const {d : ℕ} {α : Type} [Fintype α] (X : CPComp d α) (E : Effect d) :
    wpQComp (X.qbind fun _ => CPComp.qpure ()).toQComp (fun _ => E) =
      wpQComp X.toQComp (fun _ => E) := by
  simp [CPComp.toQComp_qbind, CPComp.toQComp_qpure, wpQComp_qbind, wpQComp_qpure]

/-- **Agreement with `QPLW.wp` through the compiler**: for a program without `fail`, the weakest
precondition of the compiled circuit at a postcondition that ignores the register is
`QPLW.wp` of the program. -/
theorem wp_ofQPLW (b : Fin m) {α : Type} [Finite α] (p : QPLLoop.QPLW n α) (hp : p.noFail)
    (E : Effect (2 ^ n)) (s : CReg m) :
    wp (ofQPLW b p) (fun _ => E) s = QPLLoop.QPLW.wp p (fun _ => E) := by
  have := Fintype.ofFinite α
  have h := (writesOnly_ofQPLW b p hp).qbind (fun _ => CPComp.qpure ()) s false
  rw [wp_eq_wpQComp_denoteCP, ← wpQComp_qbind_const, h, wpQComp_qbind_const,
    wpQComp_qbind_const, QPLLoop.QPLW.denoteCP_toQComp, QPLLoop.QPLW.wp_eq_wpQComp_denote]

/-! ## Loops: the least fixed point -/

/-- The fixed-point equation of the weakest precondition of a loop. -/
theorem wp_whileBit_unfold (b : Fin m) (body : DCircuit n m) (Q : CReg m → Effect (2 ^ n))
    (s : CReg m) :
    wp (.whileBit b body) Q s =
      if s b then wp body (wp (.whileBit b body) Q) s else Q s := by
  rw [wp_eq_wpQComp_denoteCP, denoteCP_whileBit_unfold]
  by_cases h : s b
  · simp only [loopStep, h, ite_true, CPComp.toQComp_qbind, wpQComp_qbind,
      wp_eq_wpQComp_denoteCP]
    rfl
  · simp [loopStep, h, CPComp.toQComp_qpure, wpQComp_qpure]

/-- **Least fixed point**: the weakest precondition of a loop is below every prefixed point of
its transformer `W ↦ if b then wp body W else Q`. -/
theorem wp_whileBit_le_of_prefixed (b : Fin m) (body : DCircuit n m)
    (Q W : CReg m → Effect (2 ^ n))
    (hW : ∀ s, (if s b then wp body W s else Q s) ≤ W s) (s : CReg m) :
    wp (.whileBit b body) Q s ≤ W s := by
  revert s
  change ∀ s, wpQComp (whileLfp b body.denoteCP s).toQComp Q ≤ W s
  unfold whileLfp
  scott_induction
  case hP =>
    intro c hc s
    exact wpQComp_ωSup_le (c.map (Pi.evalOrderHom s)) Q fun j => hc j s
  case h0 =>
    intro s
    simp only [CPComp.toQComp_qfail, wpQComp_qfail]
    exact bot_le
  case hstep =>
    intro y hy s
    change wpQComp (loopStep b body.denoteCP y s).toQComp Q ≤ W s
    refine le_trans ?_ (hW s)
    by_cases h : s b
    · simp only [loopStep, h, ite_true, CPComp.toQComp_qbind, wpQComp_qbind]
      rw [wp_eq_wpQComp_denoteCP]
      exact wpQComp_mono _ fun t => hy t
    · simp [loopStep, h, CPComp.toQComp_qpure, wpQComp_qpure]

/-! ## The partial-correctness transformer and the loop rule -/

/-- The weakest liberal precondition of a dynamic circuit: the partial-correctness transformer
of its denotation, which counts failure and divergence as success. -/
def wlp (c : DCircuit n m) (Q : CReg m → Effect (2 ^ n)) : CReg m → Effect (2 ^ n) :=
  fun s => wpQCompPartial (c.denoteCP s).toQComp Q

/-- **Loop rule** of partial correctness: an invariant `I` that the body preserves where bit
`b` is set and that implies `Q` where it is clear is a precondition of the loop. -/
theorem le_wlp_whileBit (b : Fin m) (body : DCircuit n m) (I Q : CReg m → Effect (2 ^ n))
    (hbody : ∀ s, s b = true → I s ≤ wlp body I s) (hexit : ∀ s, s b = false → I s ≤ Q s)
    (s : CReg m) :
    I s ≤ wlp (.whileBit b body) Q s := by
  revert s
  change ∀ s, I s ≤ wpQCompPartial (whileLfp b body.denoteCP s).toQComp Q
  unfold whileLfp
  scott_induction
  case hP =>
    intro c hc s
    exact le_wpQCompPartial_ωSup (c.map (Pi.evalOrderHom s)) Q fun j => hc j s
  case h0 =>
    intro s
    simp only [CPComp.toQComp_qfail, wpQCompPartial_qfail]
    exact le_top
  case hstep =>
    intro y hy s
    change I s ≤ wpQCompPartial (loopStep b body.denoteCP y s).toQComp Q
    by_cases h : s b
    · simp only [loopStep, h, ite_true, CPComp.toQComp_qbind, wpQCompPartial_qbind]
      exact le_trans (hbody s h) (wpQCompPartial_mono _ fun t => hy t)
    · simp only [loopStep, h, Bool.false_eq_true, ite_false, CPComp.toQComp_qpure,
        wpQCompPartial_qpure]
      exact hexit s (by simpa using h)

/-! ## The frame rule -/

/-- The effect `E ⊗ F` on `n + k` qubits, `E` on the first `n` and `F` on the last `k`. -/
def liftEffect (k : ℕ) (E : Effect (2 ^ n)) (F : Effect (2 ^ k)) : Effect (2 ^ (n + k)) where
  val := ZXCalculus.ZXDiagram.tensorMatrix E.val F.val
  psd := by
    rw [ZXCalculus.ZXDiagram.tensorMatrix_eq_kronecker_submatrix]
    exact (E.psd.kronecker F.psd).submatrix _
  le_one := by
    rw [ZXCalculus.ZXDiagram.tensorMatrix_eq_kronecker_submatrix,
      ← Matrix.submatrix_one_equiv (ZXCalculus.ZXDiagram.finPow2Equiv n k),
      ← Matrix.one_kronecker_one]
    have h : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ᵏ (1 : Matrix (Fin (2 ^ k)) _ ℂ) -
        E.val ⊗ᵏ F.val = (1 - E.val) ⊗ᵏ F.val + (1 : Matrix (Fin (2 ^ n)) _ ℂ) ⊗ᵏ (1 - F.val) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
      ring
    refine Matrix.PosSemidef.submatrix (M := (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ᵏ
      (1 : Matrix (Fin (2 ^ k)) _ ℂ) - E.val ⊗ᵏ F.val) ?_ _
    rw [h]
    exact (E.le_one.kronecker F.psd).add (Matrix.PosSemidef.one.kronecker F.le_one)

/-- The trace pairing of `Y ⊗ F` with a matrix on a product index, block by block. -/
theorem trace_kronecker_mul {A R : Type} [Fintype A] [Fintype R]
    (Y : Matrix A A ℂ) (F : Matrix R R ℂ) (M : Matrix (A × R) (A × R) ℂ) :
    ((Y ⊗ᵏ F) * M).trace =
      ∑ r, ∑ r', F r r' * (Y * M.submatrix (·, r') (·, r)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.submatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun a' _ => ?_
  ring

/-- The trace pairing of `Y ⊗ F` with the amplification `Φ ⊗ id` is the pairing of
`Φ†(Y) ⊗ F` with the input. -/
theorem trace_kronecker_mul_amplify {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
    (Φ : _root_.Quantum.MatrixMap A A) (Y : Matrix A A ℂ) (F : Matrix R R ℂ)
    (σ : Matrix (A × R) (A × R) ℂ) :
    ((Y ⊗ᵏ F) * _root_.Quantum.MatrixMap.amplify Φ R σ).trace =
      ((dualMap Φ Y ⊗ᵏ F) * σ).trace := by
  rw [trace_kronecker_mul, trace_kronecker_mul]
  simp only [_root_.Quantum.MatrixMap.amplify_apply_submatrix, dual_spec]

/-- The weakest precondition of a placed instrument at `Q ⊗ F` is the weakest precondition of
the instrument at `Q`, tensored with `F`. -/
theorem wpQComp_liftCP (k : ℕ) {α : Type} [Fintype α] (X : CPComp (2 ^ n) α)
    (Q : α → Effect (2 ^ n)) (F : Effect (2 ^ k)) :
    wpQComp (liftCP k X).toQComp (fun a => liftEffect k (Q a) F) =
      liftEffect k (wpQComp X.toQComp Q) F := by
  set e := ZXCalculus.ZXDiagram.finPow2Equiv n k
  have htr : ∀ (Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (M : Matrix (Fin (2 ^ (n + k)))
      (Fin (2 ^ (n + k))) ℂ), (ZXCalculus.ZXDiagram.tensorMatrix Y F.val * M).trace =
        ((Y ⊗ᵏ F.val) * M.submatrix e.symm e.symm).trace := by
    intro Y M
    rw [ZXCalculus.ZXDiagram.tensorMatrix_eq_kronecker_submatrix]
    conv_lhs => rw [show M = (M.submatrix e.symm e.symm).submatrix e e by simp]
    rw [Matrix.submatrix_mul_equiv]
    exact ReactiveUC.trace_submatrix_equiv e.symm _
  apply Effect.ext'
  refine ext_of_trace_mul_psd (wpQComp _ _).psd.isHermitian
    (liftEffect k (wpQComp X.toQComp Q) F).psd.isHermitian fun ρ _ => ?_
  rw [wpQComp_adequacy]
  change ∑ a, (ZXCalculus.ZXDiagram.tensorMatrix (Q a).val F.val *
      ReactiveUC.reindexMap e.symm ((X.branch a).amplify (Fin (2 ^ k))) ρ).trace =
    (ZXCalculus.ZXDiagram.tensorMatrix (wpQComp X.toQComp Q).val F.val * ρ).trace
  simp only [htr, ReactiveUC.reindexMap_apply, Equiv.symm_symm, Matrix.submatrix_submatrix,
    Equiv.self_comp_symm, Matrix.submatrix_id_id, trace_kronecker_mul_amplify]
  rw [wpQComp_val, ← Matrix.trace_sum, ← Finset.sum_mul]
  congr 2
  ext i j
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **Frame rule**: a circuit placed on the first `n` of `n + k` qubits maps the postcondition
`Q ⊗ F` to `wp c Q ⊗ F`, leaving the effect `F` on the last `k` qubits untouched. -/
theorem wp_lift (k : ℕ) (c : DCircuit n m) (Q : CReg m → Effect (2 ^ n)) (F : Effect (2 ^ k))
    (s : CReg m) :
    wp (c.lift k) (fun t => liftEffect k (Q t) F) s = liftEffect k (wp c Q s) F := by
  rw [wp_eq_wpQComp_denoteCP, wp_eq_wpQComp_denoteCP, denoteCP_lift, wpQComp_liftCP]

end DCircuit

end CatCrypt.Quantum
