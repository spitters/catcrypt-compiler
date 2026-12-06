/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLLoop
public import CatCrypt.Quantum.QPL
public import CatCryptCore.Quantum.CPInstrument
public import CatCrypt.Quantum.Loop.While

/-!
# QPL programs denote completely positive instruments

`XQPL.denote` and `QPLW.denote` interpret programs as `QComp (2 ^ n) α`, whose
branches are only required to be positive. This module gives both languages a
denotation `denoteCP` into `CPComp (2 ^ n) α`, built from the monad operations
of `CPComp`, the completely positive gate and qubit-measurement instruments and
the quantum while loop, and proves that its underlying instrument is the
denotation.

## Main definitions

* `cpGate`, `cpMeasQubit`: a gate and a qubit measurement as `CPComp`s
* `CPComp.qwhile`: the quantum while loop of completely positive instruments
* `QPL.denoteCP`, `QPLW.denoteCP`: the completely positive denotations

## Main results

* `Loop.qwhile_isCP`: the while loop of a guard and a body with completely
  positive branches has completely positive branches
* `QPL.denoteCP_toQComp`, `QPLW.denoteCP_toQComp`: `(denoteCP p).toQComp = p.denote`
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace CatCrypt.Quantum

open CatCrypt.Crypto.UCMonad.DiamondDominates (tsum_posSemidef_prod)

/-! ## Complete positivity of the while loop -/

namespace Loop

variable {d : ℕ}

/-- The continuation map `C ∘ M_true` of a loop with completely positive guard
and body is completely positive. -/
theorem contMap_isCP {M : QComp d Bool} {C : QComp d Unit}
    (hM : ∀ b, IsCPMap (M.branch b)) (hC : ∀ u, IsCPMap (C.branch u)) :
    IsCPMap (contMap M C) :=
  isCPMap_comp (hC ()) (hM true)

/-- Every term `M_false ∘ (C ∘ M_true)ᵏ` of the loop series of a loop with
completely positive guard and body is completely positive. -/
theorem term_isCP {M : QComp d Bool} {C : QComp d Unit}
    (hM : ∀ b, IsCPMap (M.branch b)) (hC : ∀ u, IsCPMap (C.branch u)) (k : ℕ) :
    IsCPMap (term M C k) := by
  have hpow : ∀ j : ℕ, IsCPMap (contMap M C ^ j) := by
    intro j
    induction j with
    | zero => simpa [Module.End.one_eq_id] using isCPMap_id
    | succ j ih =>
      rw [pow_succ, Module.End.mul_eq_comp]
      exact isCPMap_comp ih (contMap_isCP hM hC)
  exact isCPMap_comp (hM false) (hpow k)

/-- The quantum while loop of a guard and a body with completely positive
branches has completely positive branches: `id_k ⊗ ⟦while⟧` is the sum of the
series `∑ⱼ id_k ⊗ termⱼ` of positive semidefinite matrices. -/
theorem qwhile_isCP {M : QComp d Bool} {C : QComp d Unit}
    (hM : ∀ b, IsCPMap (M.branch b)) (hC : ∀ u, IsCPMap (C.branch u)) (u : Unit) :
    IsCPMap ((qwhile M C).branch u) := by
  intro k X hX
  have hsum : HasSum (fun j => tensorIdMap (term M C j) k X)
      (tensorIdMap ((qwhile M C).branch u) k X) := by
    refine Pi.hasSum.mpr fun p => Pi.hasSum.mpr fun q => ?_
    have h := (summable_term M C (blockMatrix X p.1 q.1)).hasSum
    exact Pi.hasSum.mp (Pi.hasSum.mp h p.2) q.2
  rw [← hsum.tsum_eq]
  exact tsum_posSemidef_prod (fun j => term_isCP hM hC j k X hX) hsum.summable

end Loop

/-! ## The completely positive building blocks -/

namespace CPComp

variable {d : ℕ}

/-- The quantum while loop of completely positive instruments. -/
def qwhile (M : CPComp d Bool) (C : CPComp d Unit) : CPComp d Unit :=
  mk' (Loop.qwhile M.toQComp C.toQComp) (Loop.qwhile_isCP M.branch_cp C.branch_cp)

@[simp]
theorem toQComp_qwhile (M : CPComp d Bool) (C : CPComp d Unit) :
    (qwhile M C).toQComp = Loop.qwhile M.toQComp C.toQComp :=
  toQComp_mk' _ _

end CPComp

variable {n : ℕ}

/-- The unitary denotation of a gate as a completely positive instrument: its
branch is conjugation by the gate's unitary embedding. -/
def cpGate (g : QCircuit.Gate n) : CPComp (2 ^ n) Unit :=
  CPComp.mk' (GateUnitarity.denoteGateU g)
    fun _ => isCPMap_conj (QCircuit.gateEmbedding g) _ fun _ => rfl

@[simp]
theorem cpGate_toQComp (g : QCircuit.Gate n) :
    (cpGate g).toQComp = GateUnitarity.denoteGateU g :=
  CPComp.toQComp_mk' _ _

/-- The computational-basis measurement of qubit `i` as a completely positive
instrument: its branch `b` is conjugation by the projector of outcome `b`. -/
def cpMeasQubit (i : Fin n) : CPComp (2 ^ n) Bool :=
  CPComp.mk' (QPL.QPL.measQubit i)
    fun b => isCPMap_conj ((QPL.QPL.measQubitPM i).op b) _ fun _ => rfl

@[simp]
theorem cpMeasQubit_toQComp (i : Fin n) :
    (cpMeasQubit i).toQComp = QPL.QPL.measQubit i :=
  CPComp.toQComp_mk' _ _

/-! ## The completely positive denotation of QPL -/

namespace QPL.QPL

set_option linter.dupNamespace false in
/-- The denotation of a QPL program as a completely positive instrument: the
clauses of `XQPL.denote` with the monad operations of `CPComp`. -/
def denoteCP {α : Type} : QPL n α → CPComp (2 ^ n) α
  | .ret a => CPComp.qpure a
  | .gate g k => CPComp.qbind (cpGate g) fun _ => (denoteCP k)
  | .meas i kt kf =>
    CPComp.qbind (cpMeasQubit i) fun b => if b then (denoteCP kt) else (denoteCP kf)
  | .fail => CPComp.qfail

set_option linter.dupNamespace false in
/-- The underlying instrument of `denoteCP p` is the denotation of `p`. -/
theorem denoteCP_toQComp {α : Type} (p : QPL n α) : (denoteCP p).toQComp = p.denote := by
  induction p with
  | custom e => exact e.elim
  | ret a => simp [denoteCP, XQPL.denote]
  | gate g k ih => simp [denoteCP, XQPL.denote, ih]
  | meas i kt kf iht ihf =>
    simp only [denoteCP, XQPL.denote, CPComp.toQComp_qbind, cpMeasQubit_toQComp]
    congr 1
    funext b
    cases b <;> simp [iht, ihf]
  | fail => simp [denoteCP, XQPL.denote]

end QPL.QPL

/-! ## The completely positive denotation of QPLW -/

namespace QPLLoop.QPLW

/-- The denotation of a `QPLW` program as a completely positive instrument: the
clauses of `QPLW.denote` with the monad operations of `CPComp` and
`CPComp.qwhile` at `whileMeas`. -/
def denoteCP : {α : Type} → QPLW n α → CPComp (2 ^ n) α
  | _, .ret a => CPComp.qpure a
  | _, .gate g k => CPComp.qbind (cpGate g) fun _ => k.denoteCP
  | _, .meas i kt kf =>
    CPComp.qbind (cpMeasQubit i) fun b => if b then kt.denoteCP else kf.denoteCP
  | _, .fail => CPComp.qfail
  | _, .seq p k => CPComp.qbind p.denoteCP fun _ => k.denoteCP
  | _, .whileMeas i body => CPComp.qwhile (cpMeasQubit i) body.denoteCP

/-- The underlying instrument of `denoteCP p` is the denotation of `p`. -/
theorem denoteCP_toQComp : {α : Type} → (p : QPLW n α) → (denoteCP p).toQComp = p.denote
  | _, .ret a => by simp [denoteCP, denote]
  | _, .gate g k => by simp [denoteCP, denote, denoteCP_toQComp k]
  | _, .meas i kt kf => by
    simp only [denoteCP, denote, CPComp.toQComp_qbind, cpMeasQubit_toQComp]
    congr 1
    funext b
    cases b <;> simp [denoteCP_toQComp kt, denoteCP_toQComp kf]
  | _, .fail => by simp [denoteCP, denote]
  | _, .seq p k => by simp [denoteCP, denote, denoteCP_toQComp p, denoteCP_toQComp k]
  | _, .whileMeas i body => by simp [denoteCP, denote, denoteCP_toQComp body]

end QPLLoop.QPLW

end CatCrypt.Quantum
