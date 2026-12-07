/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrispLangRefinesWP

/-!
# Refinement squares of the OpenQASM round trip

A gate list without real-angle rotations, exported to OpenQASM 2 and imported back, gives a list
of `qelib1` statements whose unitary channel is the channel of the circuit of the gate list. The
two are squares of the channel level `channelFamily (2 ^ n)` along identity arrows.

## Main results

* `importQ_exportQASM_sq`: the circuit on top, the channel of the imported statements below.
* `importQ_exportQASM_sq_symm`: the square in the other direction.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Qelib (qelibListMatrix)
open CatCrypt.Quantum.QrunchBasis (NoRz)
open CatCrypt.Quantum.QrunchExport
open CatCrypt.Quantum.OpenQASMImport (importQ)
open CatCrypt.Quantum.UnitaryChannel (unitaryChannel)
open CatCrypt.Quantum.Optimization.PassRefinesWP
open CatCrypt.Quantum.QrispLangRefinesWP
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum

noncomputable section

namespace CatCrypt.Quantum.Optimization.QASMRefinesWP

variable {n : ℕ}

/-- The square of the channel level with top the circuit of a gate list, bottom the unitary
channel of the statements imported from its OpenQASM 2 export, and identity vertical arrows. -/
theorem importQ_exportQASM_sq (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g)
    (qs : List (OpenQASMImport.QGate n)) (hq : importQ n (exportQASM l) = some qs)
    (hU : qelibListMatrix qs ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (circuitH (Circuit.ofList l)) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (.mk (unitaryChannel ⟨qelibListMatrix qs, hU⟩)) :=
  (sq_id_iff _ _).2 (unitaryChannel_importQ_exportQASM l hr qs hq hU).symm

/-- The square in the other direction. -/
theorem importQ_exportQASM_sq_symm (l : List (Gate n)) (hr : ∀ g ∈ l, NoRz g)
    (qs : List (OpenQASMImport.QGate n)) (hq : importQ n (exportQASM l) = some qs)
    (hU : qelibListMatrix qs ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (.mk (unitaryChannel ⟨qelibListMatrix qs, hU⟩))
      (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n))) (circuitH (Circuit.ofList l)) :=
  (sq_id_iff _ _).2 (unitaryChannel_importQ_exportQASM l hr qs hq hU)

end CatCrypt.Quantum.Optimization.QASMRefinesWP

end
