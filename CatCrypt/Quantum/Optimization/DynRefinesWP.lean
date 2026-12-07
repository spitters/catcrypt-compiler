/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLWToDyn
public import CatCrypt.Quantum.DynCircuitOpt
public import CatCrypt.Quantum.Optimization.PassRefinesWP
public import CatCrypt.Quantum.DynCircuitWP

/-!
# Refinement squares of dynamic circuits at the channel level

A dynamic circuit run from a classical register `s`, with its final register discarded, is a
channel of dimension `2 ^ n`, hence a horizontal arrow of the channel level
`channelFamily (2 ^ n)`. The compilation of loop programs to dynamic circuits and the gate-segment
optimisation of dynamic circuits are squares of that level along identity arrows.

## Main results

* `ofQPLW_sq`: a loop program without `fail` and its compiled dynamic circuit.
* `optimizeGates_sq`: a dynamic circuit and its gate-optimised form.
* `ofQPLW_optimized_sq`: a loop program and its compiled, optimised dynamic circuit.
* `DRefines.seq`, `DRefines.ifBit`, `DRefines.whileBit`: refinement over effect observations is a
  congruence for sequencing, branching and loops (the loop case by the least fixed point of
  `DCircuit.wp`).
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open CatCrypt.Quantum
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum

noncomputable section

namespace CatCrypt.Quantum.Optimization.DynRefinesWP

variable {n m : ℕ}

/-- The channel of a dynamic circuit from a register, with the final register discarded. -/
abbrev dynH (c : DCircuit n m) (s : CReg m) :
    WRPLevels.HHom (channelFamily (2 ^ n)) (chanObj (2 ^ n)) (chanObj (2 ^ n)) :=
  .mk ((c.denoteCP s).qbind fun _ => CPComp.qpure ()).toQComp

/-- The channel of a loop program. -/
abbrev qplwH (p : QPLLoop.QPLW n Unit) :
    WRPLevels.HHom (channelFamily (2 ^ n)) (chanObj (2 ^ n)) (chanObj (2 ^ n)) :=
  .mk p.denote

/-- The square with top a loop program without `fail`, bottom its compiled dynamic circuit from
any register, and identity vertical arrows. -/
theorem ofQPLW_sq (b : Fin m) (p : QPLLoop.QPLW n Unit) (hp : p.noFail) (s : CReg m) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplwH p) (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (dynH (DCircuit.ofQPLW b p) s) :=
  (sq_id_iff _ _).2 (by rw [DCircuit.denoteCP_ofQPLW b p hp s, QPLLoop.QPLW.denoteCP_toQComp])

/-- The square with top a dynamic circuit, bottom its gate-optimised form, from the same
register, and identity vertical arrows. -/
theorem optimizeGates_sq (c : DCircuit n m) (s : CReg m) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (dynH c s) (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (dynH (DCircuit.optimizeGates c) s) :=
  (sq_id_iff _ _).2 (by rw [DCircuit.denoteCP_optimizeGates])

/-- The square with top a loop program without `fail`, bottom its compiled and gate-optimised
dynamic circuit from any register, and identity vertical arrows. -/
theorem ofQPLW_optimized_sq (b : Fin m) (p : QPLLoop.QPLW n Unit) (hp : p.noFail)
    (s : CReg m) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplwH p) (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n)))
      (dynH (DCircuit.optimizeGates (DCircuit.ofQPLW b p)) s) :=
  (sq_id_iff _ _).2
    (by rw [DCircuit.denoteCP_ofQPLW_optimized b p hp s, QPLLoop.QPLW.denoteCP_toQComp])

/-! ## Refinement over effect observations -/

open CatCrypt.Quantum.QHL (Effect)

/-- `c` refines `a` over effect observations, from every register. -/
def DRefines (c a : DCircuit n m) : Prop :=
  ∀ (Q : CReg m → Effect (2 ^ n)) (s : CReg m), DCircuit.wp a Q s ≤ DCircuit.wp c Q s

/-- The weakest precondition of a dynamic circuit is monotone in the postcondition. -/
theorem wp_mono (c : DCircuit n m) {Q Q' : CReg m → Effect (2 ^ n)} (h : ∀ t, Q t ≤ Q' t)
    (s : CReg m) : DCircuit.wp c Q s ≤ DCircuit.wp c Q' s := by
  rw [DCircuit.wp_eq_wpQComp_denoteCP, DCircuit.wp_eq_wpQComp_denoteCP]
  exact EffectAlgebra.wpQComp_mono _ h

/-- Refinement is a congruence for sequencing. -/
theorem DRefines.seq {c₁ a₁ c₂ a₂ : DCircuit n m} (h₁ : DRefines c₁ a₁) (h₂ : DRefines c₂ a₂) :
    DRefines (.seq c₁ c₂) (.seq a₁ a₂) := fun Q s =>
  (wp_mono a₁ (fun t => h₂ Q t) s).trans (h₁ _ s)

/-- Refinement is a congruence for branching. -/
theorem DRefines.ifBit (b : Fin m) {c₁ a₁ c₂ a₂ : DCircuit n m} (h₁ : DRefines c₁ a₁)
    (h₂ : DRefines c₂ a₂) : DRefines (.ifBit b c₁ c₂) (.ifBit b a₁ a₂) := fun Q s => by
  change (if s b then _ else _) ≤ (if s b then _ else _)
  split_ifs
  · exact h₁ Q s
  · exact h₂ Q s

/-- **Refinement is a congruence for loops**, by the least fixed point of the weakest
precondition of the abstract loop. -/
theorem DRefines.whileBit (b : Fin m) {c a : DCircuit n m} (h : DRefines c a) :
    DRefines (.whileBit b c) (.whileBit b a) := by
  intro Q s
  refine DCircuit.wp_whileBit_le_of_prefixed b a Q (DCircuit.wp (.whileBit b c) Q)
    (fun t => ?_) s
  rw [DCircuit.wp_whileBit_unfold b c Q t]
  split_ifs
  · exact h _ t
  · exact le_rfl

end CatCrypt.Quantum.Optimization.DynRefinesWP

end
