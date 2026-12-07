/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Loop.WhileTrace
public import CatCrypt.Quantum.DynCircuitWP

/-!
# The readings of the quantum while loop

The loop `Loop.qwhile M C : QComp d Unit` is the kernel of three loop constructs, and each
construct reaches it by one bridge equation.

1. QPLW: `QPLLoop.QPLW.denote_whileMeas` gives
   `(QPLW.whileMeas i body).denote = Loop.qwhile (measQubit i) body.denote` by definition.
2. Dynamic circuits, on the pattern `DCircuit.whileMeas i b c` (measure qubit `i` into bit
   `b`, loop on `b`) with a body that acts as a QPLW body and leaves the register unchanged:
   with the classical register discarded the circuit loop is the kernel loop, and its weakest
   precondition at a postcondition that ignores the register is the weakest precondition of the
   kernel loop.
3. Party loops: the step of the unbounded loopback of the one-step system `CPComp.whileSys` of a
   `whileMeas` loop (the trace of the quantum system category) is the kernel loop with its
   outcome paired with the unit state.

## Main results

* `CPComp.toQComp_qwhile_denoteCP`: the completely positive loop of a QPLW body is the kernel
  loop;
* `DCircuit.toQComp_denoteCP_whileMeas_forget`: reading 2, at the denotation;
* `DCircuit.wp_whileMeas`: reading 2, at the weakest precondition (total correctness);
* `QPLLoop.QPLW.loopbackω_whileSys_whileMeas_kernel`: reading 3.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum

open QHL (Effect)
open EffectWP

variable {n m : ℕ}

/-- The completely positive loop of a QPLW body is the kernel loop. -/
theorem CPComp.toQComp_qwhile_denoteCP (i : Fin n) (body : QPLLoop.QPLW n Unit) :
    (CPComp.qwhile (cpMeasQubit i) body.denoteCP).toQComp =
      Loop.qwhile (QPL.QPL.measQubit i) body.denote := by
  rw [CPComp.toQComp_qwhile, cpMeasQubit_toQComp, QPLLoop.QPLW.denoteCP_toQComp]

/-- Reading 2, dynamic circuits, on the pattern `whileMeas`: with the classical register
discarded, the circuit loop is the kernel loop. -/
theorem DCircuit.toQComp_denoteCP_whileMeas_forget (i : Fin n) (b : Fin m) (c : DCircuit n m)
    (body : QPLLoop.QPLW n Unit)
    (hc : ∀ s, c.denoteCP s = body.denoteCP.qbind fun _ => CPComp.qpure s) (s : CReg m) :
    (((DCircuit.whileMeas i b c).denoteCP s).qbind fun _ => CPComp.qpure ()).toQComp =
      Loop.qwhile (QPL.QPL.measQubit i) body.denote := by
  rw [DCircuit.denoteCP_whileMeas_forget i b c body hc s, QPLLoop.QPLW.denoteCP_toQComp,
    QPLLoop.QPLW.denote_whileMeas]

/-- Reading 2 at the weakest precondition (total correctness), for a postcondition that ignores
the register. -/
theorem DCircuit.wp_whileMeas (i : Fin n) (b : Fin m) (c : DCircuit n m)
    (body : QPLLoop.QPLW n Unit)
    (hc : ∀ s, c.denoteCP s = body.denoteCP.qbind fun _ => CPComp.qpure s)
    (E : Effect (2 ^ n)) (s : CReg m) :
    DCircuit.wp (DCircuit.whileMeas i b c) (fun _ => E) s =
      wpQComp (Loop.qwhile (QPL.QPL.measQubit i) body.denote) (fun _ => E) := by
  rw [DCircuit.wp_eq_wpQComp_denoteCP, ← DCircuit.wpQComp_qbind_const,
    DCircuit.toQComp_denoteCP_whileMeas_forget i b c body hc s]

/-- Reading 3, party loops: the step of the unbounded loopback of the one-step system of
`whileMeas i body` is the completely positive loop with its outcome paired with the unit state,
and the underlying instrument of that loop is the kernel loop. -/
theorem QPLLoop.QPLW.loopbackω_whileSys_whileMeas_kernel (i : Fin n)
    (body : QPLLoop.QPLW n Unit) (t e : Unit) :
    (CPComp.whileSys (cpMeasQubit i) body.denoteCP).loopbackω.step t e =
        (CPComp.qwhile (cpMeasQubit i) body.denoteCP).map (fun u => ((), u)) ∧
      (CPComp.qwhile (cpMeasQubit i) body.denoteCP).toQComp =
        Loop.qwhile (QPL.QPL.measQubit i) body.denote :=
  ⟨CPComp.loopbackω_whileSys_step _ _ t e, CPComp.toQComp_qwhile_denoteCP i body⟩

end CatCrypt.Quantum
