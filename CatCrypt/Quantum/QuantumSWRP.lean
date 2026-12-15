/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.Bridges.IrisBridge.QuantumPathWPLoop
public import CatCryptCore.Crypto.Bridges.IrisBridge.SepWRP
public import CatCrypt.Quantum.Optimization.UnitarySoundCapstone
public import CatCrypt.Quantum.DeferredMeasurement

/-!
# Separating refinement of QPL programs

The separating refinement judgment `swrp` of `SepWRP` at the monad `QPL n` and the BI
`UPred (PCam n)`, with the path-wise weakest precondition `qwp` as the abstract predicate
transformer, the identity concretization and the relation of equality. A program refines another
when its path relation is contained in the other's. Two measurement-free programs with the same
denotation have the same paths, so a measurement-free program is refined by the program of its
circuit and by the program of its optimized circuit, and a separation-logic triple of the program
transfers to the optimized circuit.

## Main definitions

* `QReg.circQPL c k`: the gates of the circuit `c` in front of the program `k`.

## Main results

* `QReg.qwpOf_anti`: `qwpOf` is antitone in the path relation.
* `QReg.swrp_of_pathOuts_subset`: path inclusion gives a separating refinement.
* `QReg.pathOuts_iff_of_isMeasFree`: a measurement-free program has the single path output
  given by the branch of its denotation.
* `QReg.qwp_eq_of_denote_eq`, `QReg.swrp_of_denote_eq`: measurement-free programs with equal
  denotations have equal weakest preconditions and refine each other.
* `QReg.denote_circQPL`, `QReg.denote_circQPL_ret`, `QReg.isMeasFree_circQPL`: the
  denotation and measurement freedom of `circQPL`.
* `QReg.swrp_circuit`, `QReg.swrp_fullOptimize`, `QReg.swrp_fullOptimize_frame`: a
  measurement-free program is refined by its circuit and by its optimized circuit, under any frame.
* `QReg.qslTriple_fullOptimize`: a separation-logic triple of a measurement-free program holds of
  its optimized circuit.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IrisBridge.QReg

open Iris Iris.BI Iris.CMRA
open CatCrypt.Quantum CatCrypt.Quantum.QPL CatCrypt.Quantum.SepTriple
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.Optimization
open Matrix
open scoped ComplexOrder

variable {n : ℕ} {α : Type}

/-! ## Refinement by path inclusion -/

/-- `qwpOf` is antitone in the path relation. -/
theorem qwpOf_anti {R R' : FMat n → α → FMat n → Prop} (h : ∀ ρ a σ, R' ρ a σ → R ρ a σ)
    (Q : α → UPred (PCam n)) : qwpOf R Q ⊢ qwpOf R' Q := by
  intro k x H f M hfull a σ hout htr
  exact H f M hfull a σ (h M a σ hout) htr

/-- A program whose paths are paths of `a` refines the weakest precondition of `a` at the
identity concretization and the relation of equality. -/
theorem swrp_of_pathOuts_subset {c a : QPL n α}
    (h : ∀ ρ b σ, pathOuts c ρ b σ → pathOuts a ρ b σ) :
    emp ⊢ swrp (Ω := UPred (PCam n)) (fun X => X) c (WPMonadBI.wp a)
      (fun v w => iprop(<affine> ⌜v = w⌝)) := by
  refine emp_entails_swrp_iff.2 fun Qa => (qwpOf_anti h Qa).trans
    (WPMonadBI.wp_mono (M := QPL n) (Ω := UPred (PCam n)) c fun v => ?_)
  unfold swrpPost
  iintro H
  iexists v
  iframe H
  ipureintro
  rfl

/-! ## Measurement-free programs -/

/-- A measurement-free program has exactly one path output from each state, the branch of its
denotation. -/
theorem pathOuts_iff_of_isMeasFree : ∀ (p : QPL n Unit), p.isMeasFree →
    ∀ (ρ σ : FMat n), pathOuts p ρ () σ ↔ σ = p.denote.branch () ρ
  | .ret u, _, ρ, σ => by
    have hd : (XQPL.ret u : QPL n Unit).denote.branch () ρ = ρ := by
      simp [XQPL.denote, QComp.qpure]
    rw [hd]; simp [pathOuts]
  | .gate g k, h, ρ, σ => by
    have hd : (XQPL.gate g k).denote.branch () ρ =
        k.denote.branch () ((GateUnitarity.denoteGateU g).branch () ρ) := by
      change (∑' u : Unit, _) = _
      rw [tsum_fintype, Fintype.sum_unique]
    rw [hd]; exact pathOuts_iff_of_isMeasFree k h _ σ
  | .meas _ _ _, h, _, _ => absurd h (by simp [XQPL.isMeasFree])
  | .fail, h, _, _ => absurd h id

/-- Measurement-free programs with equal denotations have equal path-wise weakest
preconditions. -/
theorem qwp_eq_of_denote_eq {p q : QPL n Unit} (hp : p.isMeasFree) (hq : q.isMeasFree)
    (h : p.denote = q.denote) (Q : Unit → UPred (PCam n)) : qwp p Q = qwp q Q := by
  have hpaths : pathOuts p = pathOuts q := by
    funext ρ u σ; cases u
    rw [pathOuts_iff_of_isMeasFree p hp, pathOuts_iff_of_isMeasFree q hq, h]
  unfold qwp; rw [hpaths]

/-- A measurement-free program refines the weakest precondition of a measurement-free program
with the same denotation. -/
theorem swrp_of_denote_eq {p q : QPL n Unit} (hp : p.isMeasFree) (hq : q.isMeasFree)
    (h : p.denote = q.denote) :
    emp ⊢ swrp (Ω := UPred (PCam n)) (fun X => X) q (WPMonadBI.wp p)
      (fun v w => iprop(<affine> ⌜v = w⌝)) :=
  swrp_of_pathOuts_subset fun ρ b σ hout => by
    cases b
    rw [pathOuts_iff_of_isMeasFree q hq] at hout
    rw [pathOuts_iff_of_isMeasFree p hp, h]; exact hout

/-! ## The program of a circuit -/

/-- The gates of a circuit in front of a program. -/
def circQPL : Circuit n → QPL n α → QPL n α
  | .empty, k => k
  | .gate g c, k => .gate g (circQPL c k)
  | .seq c₁ c₂, k => circQPL c₁ (circQPL c₂ k)

/-- The denotation of `circQPL c k` is the unitary denotation of `c` followed by that of `k`. -/
theorem denote_circQPL : ∀ (c : Circuit n) (k : QPL n α),
    (circQPL c k).denote = QComp.qbind (unitaryDenote c) (fun _ => k.denote)
  | .empty, k => by simp only [circQPL, unitaryDenote, QComp.qpure_qbind]
  | .gate g c, k => by
    rw [circQPL, XQPL.denote_gate, denote_circQPL c k, unitaryDenote, QComp.qbind_assoc]
  | .seq c₁ c₂, k => by
    rw [circQPL, denote_circQPL c₁, denote_circQPL c₂ k, unitaryDenote, QComp.qbind_assoc]

/-- The program of a circuit ending in `ret ()` denotes the unitary denotation of the circuit. -/
theorem denote_circQPL_ret (c : Circuit n) :
    (circQPL c (XQPL.ret () : QPL n Unit)).denote = unitaryDenote c := by
  rw [denote_circQPL]; exact QComp.qbind_qpure _

/-- `circQPL c k` is measurement-free when `k` is. -/
theorem isMeasFree_circQPL : ∀ (c : Circuit n) {k : QPL n α}, k.isMeasFree →
    (circQPL c k).isMeasFree
  | .empty, _, hk => hk
  | .gate _ c, _, hk => isMeasFree_circQPL c hk
  | .seq c₁ c₂, _, hk => isMeasFree_circQPL c₁ (isMeasFree_circQPL c₂ hk)

/-! ## Circuits and optimized circuits refine their programs -/

/-- A measurement-free program is refined by the program of its circuit. -/
theorem swrp_circuit (p : QPL n Unit) (h : p.isMeasFree) :
    emp ⊢ swrp (Ω := UPred (PCam n)) (fun X => X)
      (circQPL (p.toCircuit h) (XQPL.ret ())) (WPMonadBI.wp p)
      (fun v w => iprop(<affine> ⌜v = w⌝)) :=
  swrp_of_denote_eq h (isMeasFree_circQPL _ trivial)
    ((QPL.denote_eq_toCircuit_unitaryDenote p h).trans (denote_circQPL_ret _).symm)

/-- A measurement-free program is refined by the program of its optimized circuit. -/
theorem swrp_fullOptimize (level : FullOptimizer.OptLevel) (p : QPL n Unit)
    (h : p.isMeasFree) :
    emp ⊢ swrp (Ω := UPred (PCam n)) (fun X => X)
      (circQPL (FullOptimizer.fullOptimize level (p.toCircuit h)) (XQPL.ret ()))
      (WPMonadBI.wp p) (fun v w => iprop(<affine> ⌜v = w⌝)) :=
  swrp_of_denote_eq h (isMeasFree_circQPL _ trivial) <| by
    rw [denote_circQPL_ret,
      ← UnitarySoundCapstone.fullOptimize_unitaryCorrect level (p.toCircuit h)]
    exact QPL.denote_eq_toCircuit_unitaryDenote p h

/-- The refinement of `swrp_fullOptimize` under a frame `F`. -/
theorem swrp_fullOptimize_frame (level : FullOptimizer.OptLevel) (p : QPL n Unit)
    (h : p.isMeasFree) (F : UPred (PCam n)) :
    F ⊢ swrp (Ω := UPred (PCam n)) (fun X => X)
      (circQPL (FullOptimizer.fullOptimize level (p.toCircuit h)) (XQPL.ret ()))
      (WPMonadBI.wp p) (fun v w => iprop(<affine> ⌜v = w⌝ ∗ F)) :=
  emp_sep.2.trans ((sep_mono_left (swrp_fullOptimize level p h)).trans (swrp_frame F))

/-- A separation-logic triple of a measurement-free program holds of the program of its
optimized circuit. -/
theorem qslTriple_fullOptimize (level : FullOptimizer.OptLevel) (p : QPL n Unit)
    (h : p.isMeasFree) {P : UPred (PCam n)} {Q : Unit → UPred (PCam n)}
    (ht : qslTriple P p Q) :
    qslTriple P
      (circQPL (FullOptimizer.fullOptimize level (p.toCircuit h)) (XQPL.ret ())) Q := by
  have hden : p.denote = (circQPL (FullOptimizer.fullOptimize level (p.toCircuit h))
      (XQPL.ret () : QPL n Unit)).denote := by
    rw [denote_circQPL_ret,
      ← UnitarySoundCapstone.fullOptimize_unitaryCorrect level (p.toCircuit h)]
    exact QPL.denote_eq_toCircuit_unitaryDenote p h
  have hq : (circQPL (FullOptimizer.fullOptimize level (p.toCircuit h))
      (XQPL.ret () : QPL n Unit)).isMeasFree := isMeasFree_circQPL _ trivial
  rw [qslTriple_iff, ← qwp_eq_of_denote_eq h hq hden]
  exact ht

end CatCrypt.Crypto.IrisBridge.QReg
