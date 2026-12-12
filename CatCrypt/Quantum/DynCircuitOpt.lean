/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuit
public import CatCrypt.Quantum.QPLWToDyn
public import CatCrypt.Quantum.Compiler
public import CatCrypt.Quantum.CompilerBlocks
public import CatCrypt.Quantum.QPLCP
public import CatCrypt.Quantum.CPInstrument

/-!
# Optimising the gate segments of dynamic circuits

A dynamic circuit interleaves unitary gates with measurements, resets, conditionals and loops.
`DCircuit.optimizeGates` collects each maximal run of unitary gates, across nested sequencing,
into a `QCircuit.Circuit n`, optimises it with the unitary circuit compiler with the block route
`CompilerBlocks.compileB` at a cost function, and puts the result back as a gate segment.
Measurements, resets, conditionals, loops and classical assignments end a run; the bodies of
conditionals and loops are optimised in turn. The cost function is an argument of the pass, the
gate count by default.

A gate segment `DCircuit.ofCircuit c` denotes the completely positive form `cpUnitaryDenote c`
of the circuit's unitary denotation, followed by the unchanged register. Since
`CompilerBlocks.compileB` preserves `unitaryDenote` at every cost function
(`CompilerBlocks.compileB_denote_eq`), it preserves the completely positive denotation of every
segment, and hence of the whole dynamic circuit.

## Main definitions

* `DCircuit.ofCircuit`: a unitary circuit as a gate segment of a dynamic circuit
* `DCircuit.optAux`: the pass with an accumulator of pending gates
* `DCircuit.optimizeGates`: the gate-segment optimisation of a dynamic circuit

## Main results

* `DCircuit.denoteCP_ofCircuit`: a gate segment denotes `cpUnitaryDenote c`, then the register
* `cpUnitaryDenote_compileB`: the compiler with the block route preserves the completely
  positive denotation
* `DCircuit.denoteCP_optimizeGates`: the optimisation preserves the denotation, at every cost
  function
* `DCircuit.denoteCP_ofQPLW_optimized`: compiling a `QPLW` program to a dynamic circuit and
  optimising its gate segments preserves the program's completely positive denotation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum

open QCircuit (Circuit Gate)
open GateUnitarity (unitaryDenote)

variable {n : ℕ}

/-- The empty circuit denotes the pure instrument. -/
theorem cpUnitaryDenote_empty :
    cpUnitaryDenote (Circuit.empty : Circuit n) = CPComp.qpure () :=
  CPComp.ext (by simp [unitaryDenote])

/-- A gate followed by a circuit denotes the gate's instrument followed by the circuit's. -/
theorem cpUnitaryDenote_gate (g : Gate n) (c : Circuit n) :
    cpUnitaryDenote (Circuit.gate g c) = (cpGate g).qbind fun _ => cpUnitaryDenote c :=
  CPComp.ext (by simp [unitaryDenote])

/-- Sequential composition denotes the sequenced instruments. -/
theorem cpUnitaryDenote_seq (c₁ c₂ : Circuit n) :
    cpUnitaryDenote (Circuit.seq c₁ c₂) =
      (cpUnitaryDenote c₁).qbind fun _ => cpUnitaryDenote c₂ :=
  CPComp.ext (by simp [unitaryDenote])

/-- The gate-count compiler preserves the completely positive denotation. -/
theorem cpUnitaryDenote_compileGates (c : Circuit n) :
    cpUnitaryDenote (Compiler.compileGates c) = cpUnitaryDenote c :=
  CPComp.ext (by simp [Compiler.compileGates, Compiler.compile_denote_eq])

/-- The compiler with the block route preserves the completely positive denotation at every cost
function. -/
theorem cpUnitaryDenote_compileB (cost : Circuit n → ℕ) (c : Circuit n) :
    cpUnitaryDenote (CompilerBlocks.compileB cost c) = cpUnitaryDenote c :=
  CPComp.ext (by simp)

namespace DCircuit

variable {m : ℕ}

/-- A unitary circuit as a gate segment of a dynamic circuit. -/
def ofCircuit : Circuit n → DCircuit n m
  | .empty => .skip
  | .gate g c => .seq (.gate g) (ofCircuit c)
  | .seq c₁ c₂ => .seq (ofCircuit c₁) (ofCircuit c₂)

/-- A gate segment denotes the completely positive form of the circuit's unitary denotation,
followed by the unchanged register. -/
theorem denoteCP_ofCircuit (c : Circuit n) (s : CReg m) :
    (ofCircuit c : DCircuit n m).denoteCP s =
      (cpUnitaryDenote c).qbind fun _ => CPComp.qpure s := by
  induction c generalizing s with
  | empty => simp [ofCircuit, denoteCP, cpUnitaryDenote_empty, CPComp.qpure_qbind]
  | gate g c ih =>
    simp only [ofCircuit, denoteCP, cpUnitaryDenote_gate, CPComp.qbind_assoc,
      CPComp.qpure_qbind, ih]
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [ofCircuit, denoteCP, cpUnitaryDenote_seq, CPComp.qbind_assoc,
      CPComp.qpure_qbind, ih₁, ih₂]

/-- The optimised gate segment of the pending gates `acc`: the circuit `CompilerBlocks.compileB`
gives at the cost function `cost`, the gate count by default. -/
def flush (acc : Circuit n) (cost : Circuit n → ℕ := Circuit.gateCount) : DCircuit n m :=
  ofCircuit (CompilerBlocks.compileB cost acc)

/-- The optimised gate segment denotes the pending gates, at every cost function. -/
@[simp]
theorem denoteCP_flush (acc : Circuit n) (cost : Circuit n → ℕ) (s : CReg m) :
    (flush acc cost : DCircuit n m).denoteCP s =
      (cpUnitaryDenote acc).qbind fun _ => CPComp.qpure s := by
  rw [flush, denoteCP_ofCircuit, cpUnitaryDenote_compileB]

/-- An emitted circuit followed by the optimised segment of the gates still pending. -/
def close (r : DCircuit n m × Circuit n) (cost : Circuit n → ℕ := Circuit.gateCount) :
    DCircuit n m :=
  .seq r.1 (flush r.2 cost)

/-- The denotation of `close r cost`. -/
@[simp]
theorem denoteCP_close (r : DCircuit n m × Circuit n) (cost : Circuit n → ℕ) (s : CReg m) :
    (close r cost).denoteCP s =
      (r.1.denoteCP s).qbind fun t => (cpUnitaryDenote r.2).qbind fun _ => CPComp.qpure t := by
  simp only [close, denoteCP]
  exact congrArg (CPComp.qbind _) (funext (denoteCP_flush r.2 cost))

/-- The gate-segment optimisation with the accumulator `acc` of pending gates: the result is an
emitted circuit and the gates pending after it. A gate joins the accumulator; a measurement, a
reset, a conditional, a loop or a classical assignment flushes it, and the bodies of
conditionals and loops are optimised from an empty accumulator. Every segment is optimised at
the cost function `cost`, the gate count by default. -/
def optAux : DCircuit n m → Circuit n → (cost : Circuit n → ℕ := Circuit.gateCount) →
    DCircuit n m × Circuit n
  | .skip, acc, _ => (.skip, acc)
  | .gate g, acc, _ => (.skip, .seq acc (.single g))
  | .seq c₁ c₂, acc, cost =>
    let r₁ := optAux c₁ acc cost
    let r₂ := optAux c₂ r₁.2 cost
    (.seq r₁.1 r₂.1, r₂.2)
  | .measure i b, acc, cost => (.seq (flush acc cost) (.measure i b), .empty)
  | .reset i, acc, cost => (.seq (flush acc cost) (.reset i), .empty)
  | .ifBit b c₁ c₂, acc, cost =>
    (.seq (flush acc cost)
      (.ifBit b (close (optAux c₁ .empty cost) cost) (close (optAux c₂ .empty cost) cost)),
      .empty)
  | .whileBit b body, acc, cost =>
    (.seq (flush acc cost) (.whileBit b (close (optAux body .empty cost) cost)), .empty)
  | .assign f, acc, cost => (.seq (flush acc cost) (.assign f), .empty)

/-- The gate-segment optimisation of a dynamic circuit: each maximal run of unitary gates is
optimised by `CompilerBlocks.compileB` at the cost function `cost`, the gate count by
default. -/
def optimizeGates (c : DCircuit n m) (cost : Circuit n → ℕ := Circuit.gateCount) :
    DCircuit n m :=
  close (optAux c .empty cost) cost

/-- The invariant of the pass at a cost function: the pending gates `acc` followed by `c`
denote the emitted circuit followed by the gates pending after it. -/
theorem denoteCP_optAux (c : DCircuit n m) (acc : Circuit n) (cost : Circuit n → ℕ)
    (s : CReg m) :
    (cpUnitaryDenote acc).qbind (fun _ => c.denoteCP s) =
      (close (optAux c acc cost) cost).denoteCP s := by
  induction c generalizing acc s with
  | skip => simp [optAux, denoteCP, CPComp.qpure_qbind]
  | gate g =>
    simp [optAux, denoteCP, cpUnitaryDenote_seq, Circuit.single, cpUnitaryDenote_gate,
      cpUnitaryDenote_empty, CPComp.qbind_assoc, CPComp.qpure_qbind]
  | seq c₁ c₂ ih₁ ih₂ =>
    have e : (cpUnitaryDenote acc).qbind (fun _ => (c₁.denoteCP s).qbind c₂.denoteCP) =
        ((cpUnitaryDenote acc).qbind fun _ => c₁.denoteCP s).qbind c₂.denoteCP := by
      rw [CPComp.qbind_assoc]
    simp only [denoteCP]
    rw [e, ih₁ acc s]
    simp only [optAux, denoteCP_close, denoteCP, CPComp.qbind_assoc, CPComp.qpure_qbind]
    simp only [ih₂, denoteCP_close]
  | measure i b => simp [optAux, denoteCP, cpUnitaryDenote_empty, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
  | reset i => simp [optAux, denoteCP, cpUnitaryDenote_empty, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
  | ifBit b c₁ c₂ ih₁ ih₂ =>
    have h₁ : (close (optAux c₁ .empty cost) cost).denoteCP = c₁.denoteCP := by
      funext t
      rw [← ih₁]
      simp [cpUnitaryDenote_empty, CPComp.qpure_qbind]
    have h₂ : (close (optAux c₂ .empty cost) cost).denoteCP = c₂.denoteCP := by
      funext t
      rw [← ih₂]
      simp [cpUnitaryDenote_empty, CPComp.qpure_qbind]
    simp only [optAux]
    rw [denoteCP_close]
    simp only [denoteCP, h₁, h₂, denoteCP_flush, cpUnitaryDenote_empty, CPComp.qbind_assoc,
      CPComp.qpure_qbind, CPComp.qbind_qpure]
  | whileBit b body ih =>
    have h : (close (optAux body .empty cost) cost).denoteCP = body.denoteCP := by
      funext t
      rw [← ih]
      simp [cpUnitaryDenote_empty, CPComp.qpure_qbind]
    simp only [optAux]
    rw [denoteCP_close]
    simp only [denoteCP, h, denoteCP_flush, cpUnitaryDenote_empty, CPComp.qbind_assoc,
      CPComp.qpure_qbind, CPComp.qbind_qpure]
  | assign f => simp [optAux, denoteCP, cpUnitaryDenote_empty, CPComp.qbind_assoc,
      CPComp.qpure_qbind]

/-- The gate-segment optimisation preserves the completely positive denotation, at every cost
function, the gate count by default. -/
theorem denoteCP_optimizeGates (c : DCircuit n m) (cost : Circuit n → ℕ := Circuit.gateCount) :
    (optimizeGates c cost).denoteCP = c.denoteCP := by
  funext s
  rw [optimizeGates, ← denoteCP_optAux]
  simp [cpUnitaryDenote_empty, CPComp.qpure_qbind]

/-- Compiling a `Unit`-valued `QPLW` program without `fail` to a dynamic circuit and optimising
its gate segments gives, with the classical register discarded, the program's completely
positive denotation, from every initial register and at every cost function. -/
theorem denoteCP_ofQPLW_optimized (b : Fin m) (p : QPLLoop.QPLW n Unit) (hp : p.noFail)
    (s : CReg m) (cost : Circuit n → ℕ := Circuit.gateCount) :
    ((optimizeGates (ofQPLW b p) cost).denoteCP s).qbind (fun _ => CPComp.qpure ()) =
      p.denoteCP := by
  rw [denoteCP_optimizeGates _ cost]
  exact denoteCP_ofQPLW b p hp s

end DCircuit

end CatCrypt.Quantum
