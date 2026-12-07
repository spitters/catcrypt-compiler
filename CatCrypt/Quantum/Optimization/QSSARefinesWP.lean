/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.QPLRefinesWP
public import CatCrypt.Quantum.QPLToQSSASound

/-!
# Refinement squares of the QSSA lowering

The lowering of a measurement-free QPL program to QuantumSSA, and the circuit read back from the
lowered program, are squares of the channel level `channelFamily (2 ^ n)` along identity arrows,
with the program on top.

## Main results

* `lowerQPL_sq`: a program and the unitary channel of its QSSA lowering.
* `lowerQPL_lowerToCircuit_sq`: a program and the circuit of its QSSA lowering.
* `lowerToCircuit_circuitRefines`: the circuit of the lowering refines the circuit of the program.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QPL (QPL)
open CatCrypt.Quantum.Optimization.PassRefinesWP CatCrypt.Quantum.Optimization.QPLRefinesWP
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum

noncomputable section

namespace CatCrypt.Quantum.Optimization.QSSARefinesWP

variable {n : ℕ}

/-- The square with top a measurement-free program, bottom the unitary channel of its QSSA
lowering, and identity vertical arrows. -/
theorem lowerQPL_sq (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH p) (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (.mk ((QPLToQSSA.lowerQPL hn p).unitaryDenote n hn (QuantumSSA.RegAlloc.identity n hn)
        (QPLToQSSA.lowerQPL_isMeasFree hn p hp))) :=
  (sq_id_iff _ _).2
    (((toCircuit_denote p hp).symm.trans (QPL.QPL.toCircuit_unitaryDenote p hp)).trans
    (QPLToQSSA.lowerQPL_unitaryDenote hn p hp).symm)

/-- The square with top a measurement-free program, bottom the circuit read back from its QSSA
lowering, and identity vertical arrows. -/
theorem lowerQPL_lowerToCircuit_sq (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH p) (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (circuitH (QSSAToCircuit.lowerToCircuit n hn (QPLToQSSA.lowerQPL hn p)
        (QPLToQSSA.lowerQPL_isMeasFree hn p hp))) :=
  (sq_id_iff _ _).2
    (((toCircuit_denote p hp).symm.trans (QPL.QPL.toCircuit_unitaryDenote p hp)).trans
    (QPLToQSSA.lowerQPL_lowerToCircuit_unitaryDenote hn p hp).symm)

/-- The circuit read back from the QSSA lowering of a measurement-free program refines the
circuit of the program. -/
theorem lowerToCircuit_circuitRefines (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    CircuitRefines (QSSAToCircuit.lowerToCircuit n hn (QPLToQSSA.lowerQPL hn p)
      (QPLToQSSA.lowerQPL_isMeasFree hn p hp)) (p.toCircuit hp) :=
  sq_trans_id (qplRefines_toCircuit_symm p hp) (lowerQPL_lowerToCircuit_sq hn p hp)

end CatCrypt.Quantum.Optimization.QSSARefinesWP

end
