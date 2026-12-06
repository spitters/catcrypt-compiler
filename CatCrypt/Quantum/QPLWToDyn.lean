/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuit
public import CatCrypt.Quantum.QPLLoop
public import CatCrypt.Quantum.QPLCP

/-!
# Compiling QPL with loops to dynamic circuits

`DCircuit.ofQPLW b p` compiles a `QPLW` program `p` on `n` qubits to a dynamic circuit on
`n` qubits and `m` classical bits. Every measurement writes the single scratch bit `b`: a
measurement node `meas i kt kf` becomes `measure i → b; if b { kt } else { kf }`, and a loop
`whileMeas i body` becomes `DCircuit.whileMeas i b body`, the loop
`measure i → b; while b { body; measure i → b }`. A gate is a gate, `seq` is `seq`, and `ret`
is the empty circuit. The conditional reads bit `b` immediately after the measurement that
writes it, so reusing one bit across nested measurements is sound.

The compiled circuit writes no bit other than `b` (`DCircuit.WritesOnly`), which is the
invariant of the correctness proof; at a loop it is the hypothesis of
`DCircuit.denoteCP_whileMeas_of_writesOnly`. A program containing `fail` has no compilation:
from a register with bit `b` clear, a dynamic circuit on no qubits is trace-preserving, so the zero
instrument is not the denotation of any circuit for every register. Correctness is stated for
programs without `fail` (`QPLW.noFail`).

## Main definitions

* `QPLLoop.QPLW.noFail`: the program contains no `fail`
* `DCircuit.ofQPLW`: the compilation of `QPLW` programs to dynamic circuits

## Main results

* `DCircuit.writesOnly_ofQPLW`: the compiled circuit of a program without `fail` acts as its
  completely positive denotation and writes at most bit `b`
* `DCircuit.denoteCP_ofQPLW`: with the register discarded, the compiled circuit denotes
  `QPLW.denoteCP p`
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder
open OmegaCompletePartialOrder

noncomputable section

namespace CatCrypt.Quantum

namespace QPLLoop.QPLW

variable {n : ℕ}

/-- The program contains no `fail`. -/
def noFail : {α : Type} → QPLW n α → Prop
  | _, .ret _ => True
  | _, .gate _ k => noFail k
  | _, .meas _ kt kf => noFail kt ∧ noFail kf
  | _, .fail => False
  | _, .seq p k => noFail p ∧ noFail k
  | _, .whileMeas _ body => noFail body

end QPLLoop.QPLW

namespace DCircuit

variable {n m : ℕ}

/-- Discarding a `Unit` outcome is the identity. -/
theorem qbind_const_unit {d : ℕ} (X : CPComp d Unit) :
    X.qbind (fun _ => CPComp.qpure ()) = X :=
  CPComp.qbind_qpure X

/-- The compilation of a `QPLW` program to a dynamic circuit whose measurements all write the
scratch bit `b`. The outcome of the program is discarded; `fail` compiles to the empty
circuit and is excluded by the correctness theorem. -/
def ofQPLW (b : Fin m) : {α : Type} → QPLLoop.QPLW n α → DCircuit n m
  | _, .ret _ => .skip
  | _, .gate g k => .seq (.gate g) (ofQPLW b k)
  | _, .meas i kt kf => .seq (.measure i b) (.ifBit b (ofQPLW b kt) (ofQPLW b kf))
  | _, .fail => .skip
  | _, .seq p k => .seq (ofQPLW b p) (ofQPLW b k)
  | _, .whileMeas i body => whileMeas i b (ofQPLW b body)

/-- The compiled circuit of a program without `fail` acts on the qubits as the program's
completely positive denotation, with its outcome discarded, and writes at most bit `b`. -/
theorem writesOnly_ofQPLW (b : Fin m) : {α : Type} → (p : QPLLoop.QPLW n α) → p.noFail →
    WritesOnly b (ofQPLW b p) (p.denoteCP.qbind fun _ => CPComp.qpure ())
  | _, .ret _, _ => by
    intro s r
    simp [ofQPLW, denoteCP, QPLLoop.QPLW.denoteCP, CPComp.qpure_qbind]
  | _, .gate g k, hp => by
    intro s r
    have ih := writesOnly_ofQPLW b k hp
    simp only [ofQPLW, denoteCP, QPLLoop.QPLW.denoteCP, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
    congr 1
    funext _
    simpa only [CPComp.qbind_assoc, CPComp.qpure_qbind] using ih s r
  | _, .meas i kt kf, hp => by
    intro s r
    have iht := writesOnly_ofQPLW b kt hp.1
    have ihf := writesOnly_ofQPLW b kf hp.2
    simp only [ofQPLW, denoteCP, QPLLoop.QPLW.denoteCP, CPComp.qbind_assoc,
      CPComp.qpure_qbind]
    congr 1
    funext v
    cases v
    · simpa [Function.update_idem, CPComp.qbind_assoc, CPComp.qpure_qbind] using
        ihf (Function.update s b false) r
    · simpa [Function.update_idem, CPComp.qbind_assoc, CPComp.qpure_qbind] using
        iht (Function.update s b true) r
  | _, .fail, hp => absurd hp id
  | _, .seq p k, hp => by
    intro s r
    have ihp := writesOnly_ofQPLW b p hp.1
    have ihk := writesOnly_ofQPLW b k hp.2
    rw [qbind_const_unit] at ihp
    have hk : ∀ t, ((ofQPLW b k).denoteCP t).qbind
        (fun t => CPComp.qpure (Function.update t b r)) =
          k.denoteCP.qbind fun _ => CPComp.qpure (Function.update t b r) := by
      intro t
      simpa only [CPComp.qbind_assoc, CPComp.qpure_qbind] using ihk t r
    simp only [ofQPLW, denoteCP, QPLLoop.QPLW.denoteCP, CPComp.qbind_assoc, hk,
      CPComp.qpure_qbind]
    exact ihp.qbind (fun u => k.denoteCP.qbind fun _ => CPComp.qpure u) s r
  | _, .whileMeas i body, hp => by
    intro s r
    have ih := writesOnly_ofQPLW b body hp
    rw [qbind_const_unit] at ih
    simp only [ofQPLW, QPLLoop.QPLW.denoteCP,
      denoteCP_whileMeas_of_writesOnly i b _ _ ih s, CPComp.qbind_assoc, CPComp.qpure_qbind,
      Function.update_idem, qbind_const_unit]

/-- **Correctness of `ofQPLW`**: with the classical register discarded, the compiled
circuit of a `Unit`-valued program without `fail` denotes the program's completely positive
denotation, from every initial register. -/
theorem denoteCP_ofQPLW (b : Fin m) (p : QPLLoop.QPLW n Unit) (hp : p.noFail)
    (s : CReg m) :
    ((ofQPLW b p).denoteCP s).qbind (fun _ => CPComp.qpure ()) = p.denoteCP := by
  have h := (writesOnly_ofQPLW b p hp).qbind (fun _ => CPComp.qpure ()) s false
  rw [h, qbind_const_unit, qbind_const_unit]

end DCircuit

end CatCrypt.Quantum
