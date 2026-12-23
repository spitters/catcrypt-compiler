/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuit
public import CatCrypt.Quantum.QPLWToDyn
public import CatCrypt.Quantum.Loop.WhileTrace
public import CatCrypt.Quantum.CircuitPar
public import CatCryptCore.Quantum.QSysCat
public import CatCryptCore.Quantum.QSysCatTensor

/-!
# Dynamic circuits as morphisms of the traced quantum system category

A dynamic circuit `c : DCircuit n m` gives the one-activation quantum reactive system
`DCircuit.toQRSys c` on the register `Fin (2 ^ n)`: its event is the classical register before
the circuit, its step is the completely positive denotation `c.denoteCP` on that register, and
its output is the register after the circuit. Its class is a morphism
`DCircuit.toHom c : CRegObj n m ⟶ CRegObj n m` of the traced symmetric monoidal category
`QSysCat (Fin (2 ^ n))`, whose monoidal product is the sum of ports `⊕`.

The interpretation preserves the structure of dynamic circuits: sequencing is composition (the
cascade), the conditional `ifBit b c₁ c₂` is the copairing of `c₁` and `c₂` along the case split
on bit `b`, and the loop `whileBit b body` is the trace along `⊕` of the system that tests bit
`b` and either runs `body` and loops back or exits. The loop case identifies the unbounded
loopback `QRSys.loopbackω` with the least fixed point `DCircuit.whileLfp`: the activation of
the loopback with fuel `k` is the `(k + 1)`-st Kleene iterate of the one-step unfolding.

Since the compiler `DCircuit.ofQPLW` is defined by structural recursion into these
constructors, the composite of the compiler and the interpretation is a functor on program
structure: sequence, branching and loops of `QPLW` programs go to composition, copairing and
trace, so compiler correctness for composite programs follows from the generator cases.

## Main definitions

* `DCircuit.CRegObj n m`: the port type `CReg m` as an object of `QSysCat (Fin (2 ^ n))`.
* `DCircuit.toQRSys c`: the one-activation system of a dynamic circuit.
* `DCircuit.toHom c`: its morphism of `QSysCat (Fin (2 ^ n))`.
* `DCircuit.splitBit b`, `DCircuit.loopSys b body`: the case split on bit `b` and the
  body-and-test system of a loop.
* `DCircuit.liftCP k`, `DCircuit.lift k`: an instrument and a dynamic circuit on `n` qubits
  placed on the first `n` of `n + k` qubits.

## Main results

* `DCircuit.toQRSys_seq`, `DCircuit.toHom_seq`: sequencing is the cascade, composition.
* `DCircuit.toHom_ifBit`: the conditional is the copairing into `⊕`.
* `DCircuit.toHom_assign`: the classical assignment is the morphism of its function.
* `DCircuit.loopbackω_loopSys`, `DCircuit.toHom_whileBit`: the loop is the `⊕`-trace.
* `DCircuit.toQRSys_frame`, `DCircuit.toHom_lift`: placement on a larger register is the
  framing tensor `QRSys.frameR` followed by the relabelling along `finPow2Equiv`, the index
  equivalence of `tensorMatrix`.
* `DCircuit.toHom_ofQPLW_seq`, `DCircuit.toHom_ofQPLW_gate`, `DCircuit.toHom_ofQPLW_meas`,
  `DCircuit.toHom_ofQPLW_whileMeas`: compiler correctness for composite programs reduces to the
  generator cases.
-/

@[expose] public section

set_option autoImplicit false

open OmegaCompletePartialOrder CategoryTheory MonoidalCategory
open scoped Matrix

noncomputable section

namespace CatCrypt.Quantum

open ReactiveUC

namespace DCircuit

variable {n m : ℕ}

/-- The classical register `CReg m` as a port type of systems on `n` qubits. -/
abbrev CRegObj (n m : ℕ) : QSysCat (Fin (2 ^ n)) := ⟨CReg m⟩

/-- The one-activation system of a dynamic circuit: the event is the register before the
circuit, the step is the completely positive denotation, and the output is the register after
the circuit. -/
def toQRSys (c : DCircuit n m) : QRSys (Fin (2 ^ n)) Unit (CReg m) (CReg m) where
  init := ()
  step _ s := (c.denoteCP s).bind fun s' => _root_.Quantum.SubInstrument.pure ((), s')

/-- Unfolding lemma of `toQRSys`: a step. -/
theorem toQRSys_step (c : DCircuit n m) (t : Unit) (s : CReg m) :
    (toQRSys c).step t s =
      (c.denoteCP s).bind fun s' => _root_.Quantum.SubInstrument.pure ((), s') :=
  rfl

/-- The morphism of `QSysCat (Fin (2 ^ n))` of a dynamic circuit. -/
def toHom (c : DCircuit n m) : CRegObj n m ⟶ CRegObj n m :=
  ⟦⟨Unit, toQRSys c⟩⟧

/-! ## Sequencing -/

/-- The cascade of the systems of `c₁` and `c₂` maps to the system of `seq c₁ c₂`. -/
theorem stepMap_seq (c₁ c₂ : DCircuit n m) :
    QRSys.StepMap ((toQRSys c₁).seq (toQRSys c₂)) (toQRSys (.seq c₁ c₂)) fun _ => () where
  init_map := rfl
  step t s := by
    simp only [QRSys.seq_step, toQRSys_step, denoteCP, CPComp.qbind,
      _root_.Quantum.SubInstrument.bind_assoc, _root_.Quantum.SubInstrument.pure_bind]

/-- **Sequencing is the cascade.** The system of `seq c₁ c₂` is step-equivalent to the cascade
of the systems of `c₁` and `c₂`. -/
theorem toQRSys_seq (c₁ c₂ : DCircuit n m) :
    QRSys.StepEq (⟨Unit, toQRSys (.seq c₁ c₂)⟩ : QRSys.Obj _ (CReg m) (CReg m))
      ⟨Unit × Unit, (toQRSys c₁).seq (toQRSys c₂)⟩ :=
  Relation.EqvGen.symm _ _ (stepMap_seq c₁ c₂).stepEq

/-- Sequencing is composition in `QSysCat`. -/
theorem toHom_seq (c₁ c₂ : DCircuit n m) : toHom (.seq c₁ c₂) = toHom c₁ ≫ toHom c₂ :=
  (Quotient.sound (stepMap_seq c₁ c₂).stepEq).symm

/-! ## The conditional -/

/-- The case split on bit `b`: a register with bit `b` set goes to the left summand. -/
def splitBit (b : Fin m) (s : CReg m) : CReg m ⊕ CReg m :=
  if s b then .inl s else .inr s

/-- The copairing system of `c₁` and `c₂` along the case split on bit `b` maps to the system
of `ifBit b c₁ c₂`. -/
theorem stepMap_ifBit (b : Fin m) (c₁ c₂ : DCircuit n m) :
    QRSys.StepMap
      ((QRSys.ofFun (splitBit b)).seq (((toQRSys c₁).par (toQRSys c₂)).seq
        (QRSys.ofFun (Sum.elim id id))))
      (toQRSys (.ifBit b c₁ c₂)) fun _ => () where
  init_map := rfl
  step t s := by
    by_cases h : s b <;>
      simp [QRSys.seq_step, toQRSys_step, denoteCP, splitBit, h,
        _root_.Quantum.SubInstrument.bind_assoc]

/-- **The conditional is the copairing into `⊕`.** The morphism of `ifBit b c₁ c₂` is the case
split on bit `b`, the tensor of the morphisms of `c₁` and `c₂`, and the codiagonal. -/
theorem toHom_ifBit (b : Fin m) (c₁ c₂ : DCircuit n m) :
    toHom (.ifBit b c₁ c₂) =
      QSysCat.homOfFun (X := CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m) (splitBit b) ≫
        (toHom c₁ ⊗ₘ toHom c₂) ≫
        QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m) (Sum.elim id id) :=
  (Quotient.sound (stepMap_ifBit b c₁ c₂).stepEq).symm

/-! ## The classical assignment -/

/-- The system of `assign f` is the stateless system of `f`. -/
theorem toHom_assign (f : CReg m → CReg m) :
    toHom (.assign f : DCircuit n m) =
      QSysCat.homOfFun (X := CRegObj n m) (Y := CRegObj n m) f :=
  congrArg (fun S => (⟦⟨Unit, S⟩⟧ : CRegObj n m ⟶ CRegObj n m)) <|
    QRSys.ext_step rfl fun t s => by
      simp [toQRSys_step, denoteCP, CPComp.qpure]

/-! ## The loop -/

/-- The body-and-test system of the loop `whileBit b body` on the boundary
`CReg m ⊕ CReg m` (left: entry and exit, right: the loop wire). On a register with bit `b`
set it runs `body` and answers on the wire; otherwise it exits with the register. -/
def loopSys (b : Fin m) (body : DCircuit n m) :
    QRSys (Fin (2 ^ n)) Unit (CReg m ⊕ CReg m) (CReg m ⊕ CReg m) where
  init := ()
  step _ g :=
    if Sum.elim id id g b then
      (body.denoteCP (Sum.elim id id g)).bind fun s' =>
        _root_.Quantum.SubInstrument.pure ((), .inr s')
    else _root_.Quantum.SubInstrument.pure ((), .inl (Sum.elim id id g))

/-- Unfolding lemma of `loopSys`: a step. -/
theorem loopSys_step (b : Fin m) (body : DCircuit n m) (t : Unit) (g : CReg m ⊕ CReg m) :
    (loopSys b body).step t g =
      if Sum.elim id id g b then
        (body.denoteCP (Sum.elim id id g)).bind fun s' =>
          _root_.Quantum.SubInstrument.pure ((), .inr s')
      else _root_.Quantum.SubInstrument.pure ((), .inl (Sum.elim id id g)) :=
  rfl

/-- The activation of the loopback of `loopSys b body` with fuel `k` is the `(k + 1)`-st
Kleene iterate of the one-step unfolding of the loop. -/
theorem fbRunFail_loopSys (b : Fin m) (body : DCircuit n m) (k : ℕ) (g : CReg m ⊕ CReg m)
    (t : Unit) :
    (loopSys b body).fbRunFail k g t =
      ((loopStep b body.denoteCP)^[k + 1] (fun _ => CPComp.qfail) (Sum.elim id id g)).bind
        fun s' => _root_.Quantum.SubInstrument.pure ((), s') := by
  induction k generalizing g t with
  | zero =>
    rw [QRSys.fbRunFail]
    by_cases h : Sum.elim id id g b <;>
      simp [loopSys, loopStep, h, CPComp.qbind, CPComp.qpure, CPComp.qfail,
        _root_.Quantum.SubInstrument.bind_assoc]
  | succ k ih =>
    rw [QRSys.fbRunFail, Function.iterate_succ_apply', loopSys_step]
    by_cases h : Sum.elim id id g b
    · simp only [loopStep, h, ite_true, CPComp.qbind, ih, Sum.elim_inr, id,
        _root_.Quantum.SubInstrument.bind_assoc, _root_.Quantum.SubInstrument.pure_bind]
    · simp only [loopStep, h, Bool.false_eq_true, ite_false, CPComp.qpure, Sum.elim_inl,
        _root_.Quantum.SubInstrument.pure_bind]

/-- **The loop is the trace.** The unbounded loopback of the body-and-test system is the
system of `whileBit b body`. -/
theorem loopbackω_loopSys (b : Fin m) (body : DCircuit n m) :
    (loopSys b body).loopbackω = toQRSys (.whileBit b body) := by
  refine QRSys.ext_step rfl fun t s => ?_
  rw [QRSys.loopbackω_step, toQRSys_step]
  let c := fixedPoints.iterateChain (α := CReg m → CPComp (2 ^ n) (CReg m))
    (loopStepC b body.denoteCP).toOrderHom (fun _ => CPComp.qfail) (fail_le _)
  have hlfp : (DCircuit.whileBit b body).denoteCP s = ωSup (c.map (Pi.evalOrderHom s)) := rfl
  rw [hlfp]
  apply le_antisymm
  · refine ωSup_le _ _ fun k => ?_
    change (loopSys b body).fbRunFail k _ t ≤ _
    rw [fbRunFail_loopSys]
    exact _root_.Quantum.SubInstrument.bind_mono_left
      (le_ωSup (c.map (Pi.evalOrderHom s)) (k + 1)) _
  · rw [_root_.Quantum.SubInstrument.ωSup_bind]
    refine ωSup_le _ _ fun k => le_trans ?_ (le_ωSup ((loopSys b body).fbChain (.inl s) t) k)
    change _ ≤ (loopSys b body).fbRunFail k _ t
    rw [fbRunFail_loopSys]
    exact _root_.Quantum.SubInstrument.bind_mono_left (c.monotone (Nat.le_succ k) s) _

/-- The body-and-test system of `whileBit b body` is the composite of the case split on bit
`b`, the body beside the identity, and the exchange of the summands. -/
theorem stepMap_loopSys (b : Fin m) (body : DCircuit n m) :
    QRSys.StepMap
      ((QRSys.ofFun ((splitBit b) ∘ Sum.elim id id)).seq
        (((toQRSys body).par (QRSys.ofFun id)).seq (QRSys.ofFun Sum.swap)))
      (loopSys b body) fun _ => () where
  init_map := rfl
  step t g := by
    by_cases h : Sum.elim id id g b <;>
      simp [QRSys.seq_step, toQRSys_step, loopSys, splitBit, h,
        _root_.Quantum.SubInstrument.bind_assoc]

/-- **The loop is the `⊕`-trace.** The morphism of `whileBit b body` is the trace along
`CReg m` of the case split on bit `b`, followed by the body beside the identity, followed by the
exchange of the summands. -/
theorem toHom_whileBit (b : Fin m) (body : DCircuit n m) :
    toHom (.whileBit b body) =
      QSysCat.trace (CRegObj n m)
        (QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m)
            ((splitBit b) ∘ Sum.elim id id) ≫
          (toHom body ⊗ₘ 𝟙 (CRegObj n m)) ≫
          QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m)
            Sum.swap) := by
  change (⟦⟨Unit, toQRSys (.whileBit b body)⟩⟧ : CRegObj n m ⟶ CRegObj n m) = _
  rw [← loopbackω_loopSys]
  exact (Quotient.sound (QRSys.StepEq.loopbackω (stepMap_loopSys b body).stepEq)).symm

/-! ## Placement on a larger register -/

section Lift

variable {k : ℕ}

/-- A relabelled framed chain has as supremum the relabelled framed supremum. -/
theorem relabel_frame_ωSup {M N R α : Type} [Fintype M] [Fintype N] [Fintype R]
    (e : M × N ≃ R) (c : Chain (_root_.Quantum.SubInstrument M M α))
    (c' : Chain (_root_.Quantum.SubInstrument R R α))
    (hc : ∀ j, c' j = ReactiveUC.relabel e ((c j).frame N)) :
    ωSup c' = ReactiveUC.relabel e ((ωSup c).frame N) := by
  refine _root_.Quantum.SubInstrument.ωSup_eq_of_tendsto _ _ fun a ρ => ?_
  have hf : (fun j => (c' j).branch a ρ) =
      fun j => (ReactiveUC.relabel e ((c j).frame N)).branch a ρ :=
    funext fun j => by rw [hc]
  rw [hf]
  exact tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y =>
    ((_root_.Quantum.SubInstrument.tendsto_branch_ωSup c a _).apply_nhds
      (e.symm x).1).apply_nhds (e.symm y).1

/-- An instrument on `n` qubits placed on the first `n` of `n + k` qubits: framed by the
identity on the last `k` qubits and relabelled along the index equivalence of `tensorMatrix`. -/
def liftCP (k : ℕ) {α : Type} (q : CPComp (2 ^ n) α) : CPComp (2 ^ (n + k)) α :=
  ReactiveUC.relabel (ZXCalculus.ZXDiagram.finPow2Equiv n k).symm (q.frame (Fin (2 ^ k)))

/-- Placement preserves `qpure`. -/
theorem liftCP_qpure {α : Type} (a : α) :
    liftCP (n := n) k (CPComp.qpure a) = CPComp.qpure a := by
  simp only [liftCP, CPComp.qpure, _root_.Quantum.SubInstrument.frame_pure,
    ReactiveUC.relabel_pure]

/-- Placement preserves `qbind`. -/
theorem liftCP_qbind {α β : Type} (p : CPComp (2 ^ n) α) (f : α → CPComp (2 ^ n) β) :
    liftCP k (p.qbind f) = (liftCP k p).qbind fun a => liftCP k (f a) := by
  simp only [liftCP, CPComp.qbind, _root_.Quantum.SubInstrument.frame_bind,
    ReactiveUC.relabel_bind]

/-- Placement preserves `qfail`. -/
theorem liftCP_qfail {α : Type} :
    liftCP (n := n) k (CPComp.qfail : CPComp _ α) = CPComp.qfail :=
  rfl

/-- An instrument whose branches are conjugations by `K a`, placed on the first `n` of `n + k`
qubits, is the instrument whose branches are conjugations by `K a ⊗ 1`. -/
theorem liftCP_of_conj {α : Type} (q : CPComp (2 ^ n) α) (q' : CPComp (2 ^ (n + k)) α)
    (K : α → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hq : ∀ a ρ, q.branch a ρ = K a * ρ * (K a)ᴴ)
    (hq' : ∀ a ρ, q'.branch a ρ =
      ZXCalculus.ZXDiagram.tensorMatrix (K a) 1 * ρ *
        (ZXCalculus.ZXDiagram.tensorMatrix (K a) 1)ᴴ) :
    liftCP k q = q' := by
  refine _root_.Quantum.DSubInstrument.ext (funext fun a => LinearMap.ext fun ρ => ?_)
  have hK : q.branch a = _root_.Quantum.MatrixMap.conj (K a) := LinearMap.ext fun σ => hq a σ
  rw [hq']
  change ReactiveUC.reindexMap _ ((q.branch a).amplify (Fin (2 ^ k))) ρ = _
  rw [hK, _root_.Quantum.MatrixMap.amplify_conj, ReactiveUC.reindexMap_conj, Equiv.symm_symm,
    ← ZXCalculus.ZXDiagram.tensorMatrix_eq_kronecker_submatrix,
    _root_.Quantum.MatrixMap.conj_apply]

/-- A placed gate is the lifted gate. -/
theorem liftCP_cpGate (g : QCircuit.Gate n) :
    liftCP k (cpGate g) = cpGate (QPL.liftGate k g) :=
  liftCP_of_conj (cpGate g) _ (fun _ => QCircuit.gateEmbedding g) (fun _ _ => rfl) fun _ ρ => by
    rw [← QPL.gateEmbedding_liftGate]
    rfl

/-- A placed measurement of qubit `i` is the measurement of the lifted qubit. -/
theorem liftCP_cpMeasQubit (i : Fin n) :
    liftCP k (cpMeasQubit i) = cpMeasQubit (QPL.liftFin k i) :=
  liftCP_of_conj (cpMeasQubit i) _ (fun b => (QPL.QPL.measQubitPM i).op b) (fun _ _ => rfl)
    fun b ρ => by
    change (QPL.QPL.measQubitPM (QPL.liftFin k i)).op b * ρ * _ = _
    simp only [QPL.QPL.measQubitPM, QPL.liftFin_eq_shiftReg, QFT.embedGate1_shiftReg,
      QCircuit.padMatrix_low]

/-- A placed reset of qubit `i` is the reset of the lifted qubit. -/
theorem liftCP_cpReset (i : Fin n) :
    liftCP k (cpReset i) = cpReset (QPL.liftFin k i) := by
  rw [cpReset, cpReset, liftCP_qbind, liftCP_cpMeasQubit]
  congr 1
  funext r
  cases r
  · exact liftCP_qpure _
  · exact liftCP_cpGate (.X i)

/-- A dynamic circuit on `n` qubits placed on the first `n` of `n + k` qubits. -/
def lift (k : ℕ) : DCircuit n m → DCircuit (n + k) m
  | .skip => .skip
  | .gate g => .gate (QPL.liftGate k g)
  | .seq c₁ c₂ => .seq (lift k c₁) (lift k c₂)
  | .measure i b => .measure (QPL.liftFin k i) b
  | .reset i => .reset (QPL.liftFin k i)
  | .ifBit b c₁ c₂ => .ifBit b (lift k c₁) (lift k c₂)
  | .whileBit b body => .whileBit b (lift k body)
  | .assign f => .assign f

/-- The iterates of the one-step unfolding of a placed loop are the placed iterates. -/
theorem iterate_loopStep_liftCP (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m))
    (j : ℕ) :
    (loopStep b fun s => liftCP k (B s))^[j] (fun _ => CPComp.qfail) =
      fun s => liftCP k ((loopStep b B)^[j] (fun _ => CPComp.qfail) s) := by
  induction j with
  | zero =>
    funext _
    exact liftCP_qfail.symm
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext s
    unfold loopStep
    split
    · exact (liftCP_qbind _ _).symm
    · exact (liftCP_qpure _).symm

/-- The denotation of a placed circuit is the placed denotation. -/
theorem denoteCP_lift (c : DCircuit n m) (s : CReg m) :
    (c.lift k).denoteCP s = liftCP k (c.denoteCP s) := by
  induction c generalizing s with
  | skip => exact (liftCP_qpure _).symm
  | gate g =>
    simp only [lift, denoteCP, liftCP_qbind, liftCP_cpGate, liftCP_qpure]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [lift, denoteCP]
    rw [ih₁, liftCP_qbind]
    congr 1
    funext s'
    exact ih₂ s'
  | measure i b =>
    simp only [lift, denoteCP, liftCP_qbind, liftCP_cpMeasQubit, liftCP_qpure]
  | reset i =>
    simp only [lift, denoteCP, liftCP_qbind, liftCP_cpReset, liftCP_qpure]
  | ifBit b c₁ c₂ ih₁ ih₂ =>
    by_cases h : s b
    · simp only [lift, denoteCP, h, ite_true, ih₁]
    · simp only [lift, denoteCP, h, Bool.false_eq_true, ite_false, ih₂]
  | whileBit b body ih =>
    have hB : (body.lift k).denoteCP = fun s => liftCP k (body.denoteCP s) := funext ih
    let c := fixedPoints.iterateChain (α := CReg m → CPComp (2 ^ n) (CReg m))
      (loopStepC b body.denoteCP).toOrderHom (fun _ => CPComp.qfail) (fail_le _)
    let c' := fixedPoints.iterateChain (α := CReg m → CPComp (2 ^ (n + k)) (CReg m))
      (loopStepC b (body.lift k).denoteCP).toOrderHom (fun _ => CPComp.qfail) (fail_le _)
    change ωSup (c'.map (Pi.evalOrderHom s)) = liftCP k (ωSup (c.map (Pi.evalOrderHom s)))
    refine relabel_frame_ωSup _ _ _ fun j => ?_
    change (loopStep b (body.lift k).denoteCP)^[j] (fun _ => CPComp.qfail) s =
      liftCP k ((loopStep b body.denoteCP)^[j] (fun _ => CPComp.qfail) s)
    rw [hB, iterate_loopStep_liftCP]
  | assign f => exact (liftCP_qpure _).symm

/-- **Placement is the framing tensor.** The system of a circuit placed on the first `n` of
`n + k` qubits is the system of the circuit framed by the identity on the last `k` qubits and
relabelled along the index equivalence of `tensorMatrix`. -/
theorem toQRSys_frame (c : DCircuit n m) :
    toQRSys (c.lift k) =
      ((toQRSys c).frameR (Fin (2 ^ k))).relabel
        (ZXCalculus.ZXDiagram.finPow2Equiv n k).symm := by
  refine QRSys.ext_step rfl fun t s => ?_
  rw [toQRSys_step, denoteCP_lift, QRSys.relabel_step]
  simp only [liftCP, QRSys.frameR, toQRSys_step, _root_.Quantum.SubInstrument.frame_bind,
    _root_.Quantum.SubInstrument.frame_pure, ReactiveUC.relabel_bind, ReactiveUC.relabel_pure]

/-- Placement on morphisms: the morphism of a placed circuit is the image of its morphism
under the framing functor `QSysCat.frameR` and the relabelling functor `QSysCat.relabel`. -/
theorem toHom_lift (c : DCircuit n m) :
    toHom (c.lift k) =
      (QSysCat.relabel (ZXCalculus.ZXDiagram.finPow2Equiv n k).symm).map
        ((QSysCat.frameR (Fin (2 ^ n)) (Fin (2 ^ k))).map (toHom c)) := by
  change (⟦⟨Unit, toQRSys (c.lift k)⟩⟧ : CRegObj (n + k) m ⟶ CRegObj (n + k) m) = _
  rw [toQRSys_frame]
  rfl

end Lift

/-! ## The compiler -/

section Compiler

variable {α : Type}

/-- The compiled sequence is the composite of the compiled parts. -/
theorem toHom_ofQPLW_seq (b : Fin m) (p : QPLLoop.QPLW n Unit) (q : QPLLoop.QPLW n α) :
    toHom (ofQPLW b (.seq p q)) = toHom (ofQPLW b p) ≫ toHom (ofQPLW b q) :=
  toHom_seq _ _

/-- The compiled gate is the gate followed by the compiled continuation. -/
theorem toHom_ofQPLW_gate (b : Fin m) (g : QCircuit.Gate n) (q : QPLLoop.QPLW n α) :
    toHom (ofQPLW b (.gate g q)) = toHom (.gate g) ≫ toHom (ofQPLW b q) :=
  toHom_seq _ _

/-- The compiled measurement node is the measurement into bit `b` followed by the copairing of
the compiled branches along bit `b`. -/
theorem toHom_ofQPLW_meas (b : Fin m) (i : Fin n) (kt kf : QPLLoop.QPLW n α) :
    toHom (ofQPLW b (.meas i kt kf)) =
      toHom (.measure i b) ≫
        QSysCat.homOfFun (X := CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m) (splitBit b) ≫
          (toHom (ofQPLW b kt) ⊗ₘ toHom (ofQPLW b kf)) ≫
          QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m)
            (Sum.elim id id) := by
  rw [← toHom_ifBit]
  exact toHom_seq _ _

/-- The compiled loop is the measurement into bit `b` followed by the `⊕`-trace of the case
split on bit `b`, the compiled body and the measurement beside the identity, and the exchange
of the summands. -/
theorem toHom_ofQPLW_whileMeas (b : Fin m) (i : Fin n) (body : QPLLoop.QPLW n Unit) :
    toHom (ofQPLW b (.whileMeas i body)) =
      toHom (.measure i b) ≫
        QSysCat.trace (CRegObj n m)
          (QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m)
              ((splitBit b) ∘ Sum.elim id id) ≫
            ((toHom (ofQPLW b body) ≫ toHom (.measure i b)) ⊗ₘ 𝟙 (CRegObj n m)) ≫
            QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m)
              Sum.swap) := by
  change toHom (.seq (.measure i b) (.whileBit b (.seq (ofQPLW b body) (.measure i b)))) = _
  rw [toHom_seq, toHom_whileBit, toHom_seq]

end Compiler

end DCircuit

end CatCrypt.Quantum
