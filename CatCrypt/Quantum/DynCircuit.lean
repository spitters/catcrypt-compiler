/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLCP
public import CatCrypt.Quantum.Loop.WhileOmega
public import CatCrypt.Quantum.QPLLoop
public import CatCrypt.Quantum.GateUnitarity
public import CatCryptCore.Quantum.SubInstrumentOrder

/-!
# Dynamic circuits and their completely positive semantics

A dynamic circuit `DCircuit n m` acts on `n` qubits and a classical register of `m` bits. Its
constructors are a unitary gate, sequencing, mid-circuit measurement of a qubit into a classical
bit, reset of a qubit, the conditional `ifBit b c₁ c₂` on a classical bit, the loop
`whileBit b body`, which runs `body` while bit `b` is set (the OpenQASM 3 `while`, Cross et al.,
ACM TQC 2022), and the classical assignment `assign f`, which replaces the register `s` by `f s`.

The classical register is carried as the outcome of the instrument: a circuit denotes a Kleisli
arrow `CReg m → CPComp (2 ^ n) (CReg m)` from the register before the circuit to a completely
positive instrument on the qubits whose outcome is the register after it. Sequencing is `qbind`,
the conditional is a case split on the input register, and measurement writes its outcome into
the register. This keeps the quantum dimension `2 ^ n` and uses only the monad operations of
`CPComp`; a register `2 ^ n * 2 ^ m` of classical-quantum states would need block-diagonal
invariants that the outcome index gives for free.

The loop is the least fixed point, in Selinger's order lifted pointwise to Kleisli arrows, of its
one-step unfolding `loopStep b B W s = if s b then B s >>= W else return s`: the ω-supremum of
the iterates of `loopStep` from the zero arrow (Kleene), which exists because `qbind` is
Scott-continuous in its continuation (`CPComp.qbind_ωSup`).

## Main definitions

* `DCircuit n m`: dynamic circuits on `n` qubits and `m` classical bits
* `DCircuit.loopStep`, `DCircuit.whileLfp`: the one-step unfolding of a loop and its least fixed
  point
* `DCircuit.denoteCP`: the completely positive denotation
* `DCircuit.whileMeas`: the dynamic-circuit loop `measure i → b; while b { body; measure i → b }`

## Main results

* `DCircuit.denoteCP_whileBit_unfold`: the loop is a fixed point of its one-step unfolding
* `DCircuit.denoteCP_whileBit_le_of_prefixed`: the loop is below every prefixed point
* `DCircuit.denoteCP_whileMeas_of_writesOnly`: a loop `whileMeas i b c` whose body acts as the
  instrument `C` and writes at most bit `b` (`DCircuit.WritesOnly`) denotes
  `CPComp.qwhile (cpMeasQubit i) C` followed by clearing bit `b`
* `DCircuit.denoteCP_whileMeas`: a loop `whileMeas i b c` whose body `c` acts as the instrument
  `C` and leaves the register unchanged denotes `CPComp.qwhile (cpMeasQubit i) C` followed by
  clearing bit `b`
* `DCircuit.denoteCP_whileMeas_forget`: the same loop with the register discarded denotes the
  `QPLW` loop `whileMeas i body` when `C = body.denoteCP`
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder
open OmegaCompletePartialOrder

noncomputable section

namespace CatCrypt.Quantum

/-- A classical register of `m` bits. -/
abbrev CReg (m : ℕ) := Fin m → Bool

/-- Dynamic circuits on `n` qubits and a classical register of `m` bits. -/
inductive DCircuit (n m : ℕ) : Type where
  /-- The empty circuit. -/
  | skip
  /-- A unitary gate. -/
  | gate (g : QCircuit.Gate n)
  /-- Sequential composition. -/
  | seq (c₁ c₂ : DCircuit n m)
  /-- Measure qubit `i` in the computational basis and store the outcome in bit `b`. -/
  | measure (i : Fin n) (b : Fin m)
  /-- Reset qubit `i` to `|0⟩`. -/
  | reset (i : Fin n)
  /-- Run `c₁` if bit `b` is set and `c₂` otherwise. -/
  | ifBit (b : Fin m) (c₁ c₂ : DCircuit n m)
  /-- Run `body` while bit `b` is set. -/
  | whileBit (b : Fin m) (body : DCircuit n m)
  /-- Replace the classical register by `f` of it. -/
  | assign (f : CReg m → CReg m)

namespace CPComp

variable {d : ℕ} {α β : Type}

/-- The zero instrument is the least element of Selinger's order. -/
theorem qfail_le (X : CPComp d α) : qfail ≤ X := by
  intro a
  have h := (X.branch_cp a).isCP
  simpa [qfail] using h

/-- Sequencing after the zero instrument gives the zero instrument. -/
theorem qfail_qbind (f : α → CPComp d β) : (qfail : CPComp d α).qbind f = qfail := by
  apply ext
  simp [QComp.qfail_qbind]

/-- The zeroth unfolding of the loop is the zero instrument. -/
theorem unfold_zero (M : CPComp d Bool) (C : CPComp d Unit) : unfold M C 0 = qfail := by
  apply ext
  simp [Loop.unfold_zero]

/-- The successor unfolding of the loop is one guarded pass in front of the previous one. -/
theorem unfold_succ (M : CPComp d Bool) (C : CPComp d Unit) (k : ℕ) :
    unfold M C (k + 1) =
      M.qbind fun r => if r then C.qbind fun _ => unfold M C k else qpure () := by
  apply ext
  rw [toQComp_unfold, Loop.unfold_succ, Loop.loopStep, toQComp_qbind]
  congr 1
  funext r
  cases r <;> simp

/-- The completely positive while loop is a fixed point of its one-step unfolding. -/
theorem qwhile_unfold (M : CPComp d Bool) (C : CPComp d Unit) :
    qwhile M C = M.qbind fun r => if r then C.qbind fun _ => qwhile M C else qpure () := by
  apply ext
  rw [toQComp_qwhile, ← Loop.loopStep_qwhile, Loop.loopStep, toQComp_qbind]
  congr 1
  funext r
  cases r <;> simp

end CPComp

namespace DCircuit

variable {n m : ℕ}

/-- Reset of qubit `i`: measure it and flip it on outcome `1`. -/
def cpReset (i : Fin n) : CPComp (2 ^ n) Unit :=
  (cpMeasQubit i).qbind fun r => if r then cpGate (.X i) else CPComp.qpure ()

/-- The one-step unfolding of `while b { B }` around a continuation `W`: on a register with bit
`b` set run `B` then `W`, otherwise stop. -/
def loopStep (b : Fin m) (B W : CReg m → CPComp (2 ^ n) (CReg m)) :
    CReg m → CPComp (2 ^ n) (CReg m) :=
  fun s => if s b then (B s).qbind W else CPComp.qpure s

/-- The one-step unfolding is monotone in the continuation. -/
theorem loopStep_mono (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m)) :
    Monotone (loopStep b B) := by
  intro W W' h s
  unfold loopStep
  split
  · exact CPComp.qbind_mono_right _ h
  · exact le_rfl

/-- The one-step unfolding preserves suprema of chains. -/
theorem loopStep_ωSup (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m))
    (c : Chain (CReg m → CPComp (2 ^ n) (CReg m))) :
    loopStep b B (ωSup c) = ωSup (c.map ⟨loopStep b B, loopStep_mono b B⟩) := by
  funext s
  by_cases h : s b
  · simp only [loopStep, h, ite_true]
    rw [CPComp.qbind_ωSup]
    apply congrArg ωSup
    ext1
    funext k
    change (B s).qbind (c k) = loopStep b B (c k) s
    simp only [loopStep, h, ite_true]
  · simp only [loopStep, h]
    refine le_antisymm ?_ (ωSup_le _ _ fun k => ?_)
    · exact le_trans (le_of_eq (by simp [loopStep, h])) (le_ωSup _ 0)
    · exact le_of_eq (by simp [loopStep, h])

/-- The one-step unfolding as a Scott-continuous map. -/
def loopStepC (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m)) :
    (CReg m → CPComp (2 ^ n) (CReg m)) →𝒄 (CReg m → CPComp (2 ^ n) (CReg m)) :=
  ⟨⟨loopStep b B, loopStep_mono b B⟩, loopStep_ωSup b B⟩

/-- The zero Kleisli arrow is below every arrow. -/
theorem fail_le (X : CReg m → CPComp (2 ^ n) (CReg m)) : (fun _ => CPComp.qfail) ≤ X :=
  fun s => CPComp.qfail_le (X s)

/-- The loop `while b { B }`: the supremum of the iterates of its one-step unfolding from the
zero arrow. -/
def whileLfp (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m)) :
    CReg m → CPComp (2 ^ n) (CReg m) :=
  ωSup (fixedPoints.iterateChain (loopStepC b B).toOrderHom (fun _ => CPComp.qfail)
    (fail_le _))

/-- The loop is a fixed point of its one-step unfolding. -/
theorem loopStep_whileLfp (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m)) :
    loopStep b B (whileLfp b B) = whileLfp b B :=
  fixedPoints.ωSup_iterate_mem_fixedPoint (loopStepC b B) _ (fail_le _)

/-- The loop is below every prefixed point of its one-step unfolding. -/
theorem whileLfp_le_of_prefixed (b : Fin m) (B : CReg m → CPComp (2 ^ n) (CReg m))
    {X : CReg m → CPComp (2 ^ n) (CReg m)} (hX : loopStep b B X ≤ X) :
    whileLfp b B ≤ X :=
  fixedPoints.ωSup_iterate_le_prefixedPoint (loopStepC b B) _ (fail_le _) hX (fail_le X)

/-- The completely positive denotation of a dynamic circuit: a Kleisli arrow from the classical
register before the circuit to an instrument whose outcome is the register after it. -/
def denoteCP : DCircuit n m → CReg m → CPComp (2 ^ n) (CReg m)
  | .skip => fun s => CPComp.qpure s
  | .gate g => fun s => (cpGate g).qbind fun _ => CPComp.qpure s
  | .seq c₁ c₂ => fun s => (c₁.denoteCP s).qbind c₂.denoteCP
  | .measure i b => fun s => (cpMeasQubit i).qbind fun r => CPComp.qpure (Function.update s b r)
  | .reset i => fun s => (cpReset i).qbind fun _ => CPComp.qpure s
  | .ifBit b c₁ c₂ => fun s => if s b then c₁.denoteCP s else c₂.denoteCP s
  | .whileBit b body => whileLfp b body.denoteCP
  | .assign f => fun s => CPComp.qpure (f s)

/-- The loop is a fixed point of its one-step unfolding. -/
theorem denoteCP_whileBit_unfold (b : Fin m) (body : DCircuit n m) :
    denoteCP (.whileBit b body) = loopStep b body.denoteCP (denoteCP (.whileBit b body)) :=
  (loopStep_whileLfp b body.denoteCP).symm

/-- The loop denotes the same arrow as `if b { body; while b { body } }`. -/
theorem denoteCP_whileBit_eq_ifBit (b : Fin m) (body : DCircuit n m) :
    denoteCP (.whileBit b body) = denoteCP (.ifBit b (.seq body (.whileBit b body)) .skip) := by
  rw [denoteCP_whileBit_unfold]
  rfl

/-- The loop is the least prefixed point of its one-step unfolding. -/
theorem denoteCP_whileBit_le_of_prefixed (b : Fin m) (body : DCircuit n m)
    {X : CReg m → CPComp (2 ^ n) (CReg m)} (hX : loopStep b body.denoteCP X ≤ X) :
    denoteCP (.whileBit b body) ≤ X :=
  whileLfp_le_of_prefixed b body.denoteCP hX

/-- The dynamic-circuit form of a measurement-guarded loop:
`measure i → b; while b { c; measure i → b }`. -/
def whileMeas (i : Fin n) (b : Fin m) (c : DCircuit n m) : DCircuit n m :=
  .seq (.measure i b) (.whileBit b (.seq c (.measure i b)))

/-- The circuit `c` acts on the qubits as the instrument `C` and writes at most bit `b`: after
overwriting bit `b`, its denotation from register `s` is `C` followed by the register `s`. -/
def WritesOnly (b : Fin m) (c : DCircuit n m) (C : CPComp (2 ^ n) Unit) : Prop :=
  ∀ s r, (c.denoteCP s).qbind (fun t => CPComp.qpure (Function.update t b r)) =
    C.qbind fun _ => CPComp.qpure (Function.update s b r)

/-- A continuation that reads the register only after overwriting bit `b` sees `C` followed by
the initial register. -/
theorem WritesOnly.qbind {b : Fin m} {c : DCircuit n m} {C : CPComp (2 ^ n) Unit}
    (h : WritesOnly b c C) {β : Type} (K : CReg m → CPComp (2 ^ n) β) (s : CReg m) (r : Bool) :
    (c.denoteCP s).qbind (fun t => K (Function.update t b r)) =
      C.qbind fun _ => K (Function.update s b r) := by
  have h1 := congrArg (fun X => CPComp.qbind X K) (h s r)
  simpa only [CPComp.qbind_assoc, CPComp.qpure_qbind] using h1

/-- A circuit that acts as `C` and leaves the register unchanged writes at most bit `b`. -/
theorem writesOnly_of_eq (b : Fin m) {c : DCircuit n m} {C : CPComp (2 ^ n) Unit}
    (hc : ∀ s, c.denoteCP s = C.qbind fun _ => CPComp.qpure s) : WritesOnly b c C := by
  intro s r
  simp only [hc, CPComp.qbind_assoc, CPComp.qpure_qbind]

/-- A loop `whileMeas i b c` whose body acts as the instrument `C` and writes at most bit `b`
denotes the completely positive while loop of the measurement of qubit `i` and `C`, after which
bit `b` is clear. -/
theorem denoteCP_whileMeas_of_writesOnly (i : Fin n) (b : Fin m) (c : DCircuit n m)
    (C : CPComp (2 ^ n) Unit) (hc : WritesOnly b c C) (s : CReg m) :
    (whileMeas i b c).denoteCP s =
      (CPComp.qwhile (cpMeasQubit i) C).qbind
        fun _ => CPComp.qpure (Function.update s b false) := by
  set M := cpMeasQubit i
  set Q := CPComp.qwhile M C
  set W := denoteCP (.whileBit b (.seq c (.measure i b)))
  -- the value of the loop after the measurement, from register `s`
  let G : CReg m → CPComp (2 ^ n) (CReg m) :=
    fun t => Q.qbind fun _ => CPComp.qpure (Function.update t b false)
  -- the loop body denotes `C` followed by the measurement
  have hbody : ∀ t (k : CReg m → CPComp (2 ^ n) (CReg m)),
      ((DCircuit.seq c (.measure i b)).denoteCP t).qbind k =
        C.qbind fun _ => M.qbind fun r => k (Function.update t b r) := by
    intro t k
    have h := hc.qbind (fun u => M.qbind fun r => k (Function.update u b r)) t false
    simp only [Function.update_idem] at h
    simp only [denoteCP, CPComp.qbind_assoc, CPComp.qpure_qbind]
    exact h
  -- `G` unfolds once through the fixed-point equation of `Q`
  have hG : ∀ t, G t = M.qbind fun r =>
      if r then C.qbind (fun _ => G t) else CPComp.qpure (Function.update t b false) := by
    grind only [CPComp.qwhile_unfold, CPComp.qbind_assoc, CPComp.qpure_qbind]
  have hGupd : ∀ t r, G (Function.update t b r) = G t := by
    intro t r
    simp [G]
  let X : CReg m → CPComp (2 ^ n) (CReg m) :=
    fun t => if t b then C.qbind (fun _ => G t) else CPComp.qpure t
  have hX : ∀ t, M.qbind (fun r => X (Function.update t b r)) = G t := by
    grind only [CPComp.qwhile_unfold, CPComp.qbind_assoc, Function.update_apply,
      CPComp.qpure_qbind]
  have hXfix : loopStep b (DCircuit.seq c (.measure i b)).denoteCP X = X := by
    funext t
    by_cases h : t b
    · simp only [loopStep, h, ite_true, hbody, hX]
      simp [X, h]
    · simp [loopStep, h, X]
  have hW : W ≤ X := denoteCP_whileBit_le_of_prefixed _ _ hXfix.le
  have hWfix : ∀ t, W t = if t b then C.qbind (fun _ => M.qbind fun r =>
      W (Function.update t b r)) else CPComp.qpure t := by
    intro t
    conv_lhs => rw [show W = _ from denoteCP_whileBit_unfold b _]
    simp only [loopStep, hbody]
    rfl
  -- the bounded unfoldings of `Q`, followed by clearing bit `b`, are below the loop
  have key : ∀ k t, (CPComp.unfold M C k).qbind
      (fun _ => CPComp.qpure (Function.update t b false)) ≤
        M.qbind (fun r => W (Function.update t b r)) := by
    intro k
    induction k with
    | zero =>
      intro t
      rw [CPComp.unfold_zero, CPComp.qfail_qbind]
      exact CPComp.qfail_le _
    | succ k ih =>
      intro t
      rw [CPComp.unfold_succ, CPComp.qbind_assoc]
      apply CPComp.qbind_mono_right
      intro r
      cases r
      · simp [CPComp.qpure_qbind, hWfix (Function.update t b false)]
      · dsimp only
        rw [hWfix (Function.update t b true)]
        simp only [Function.update_self, ite_true, Function.update_idem, CPComp.qbind_assoc]
        exact CPComp.qbind_mono_right C fun _ => ih t
  have hL : (whileMeas i b c).denoteCP s = M.qbind (fun r => W (Function.update s b r)) := by
    simp only [whileMeas, denoteCP, CPComp.qbind_assoc, CPComp.qpure_qbind]
    rfl
  change _ = G s
  rw [hL]
  refine le_antisymm ?_ ?_
  · exact (CPComp.qbind_mono_right M fun r => hW _).trans (hX s).le
  · change Q.qbind _ ≤ _
    rw [show Q = _ from CPComp.qwhile_eq_ωSup M C, CPComp.ωSup_qbind]
    exact ωSup_le _ _ fun k => key k s

/-- A loop `whileMeas i b c` whose body acts as the instrument `C` and leaves the register
unchanged denotes the completely positive while loop of the measurement of qubit `i` and `C`,
after which bit `b` is clear. -/
theorem denoteCP_whileMeas (i : Fin n) (b : Fin m) (c : DCircuit n m) (C : CPComp (2 ^ n) Unit)
    (hc : ∀ s, c.denoteCP s = C.qbind fun _ => CPComp.qpure s) (s : CReg m) :
    (whileMeas i b c).denoteCP s =
      (CPComp.qwhile (cpMeasQubit i) C).qbind
        fun _ => CPComp.qpure (Function.update s b false) :=
  denoteCP_whileMeas_of_writesOnly i b c C (writesOnly_of_eq b hc) s

/-- With the classical register discarded, `whileMeas i b c` denotes the `QPLW` loop
`whileMeas i body` when its body acts as `body.denoteCP`. -/
theorem denoteCP_whileMeas_forget (i : Fin n) (b : Fin m) (c : DCircuit n m)
    (body : QPLLoop.QPLW n Unit)
    (hc : ∀ s, c.denoteCP s = body.denoteCP.qbind fun _ => CPComp.qpure s) (s : CReg m) :
    ((whileMeas i b c).denoteCP s).qbind (fun _ => CPComp.qpure ()) =
      (QPLLoop.QPLW.whileMeas i body).denoteCP := by
  rw [denoteCP_whileMeas i b c _ hc, CPComp.qbind_assoc]
  simp only [CPComp.qpure_qbind]
  exact CPComp.qbind_qpure _

end DCircuit

end CatCrypt.Quantum
