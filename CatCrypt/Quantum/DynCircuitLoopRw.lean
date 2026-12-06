/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Tactics.LoopRewrite
public import CatCrypt.Quantum.DynCircuitFunctor

/-!
# Loop rewriting for dynamic circuits

The equations of the dynamic-circuit loop `whileBit b body` as steps of the simp set
`loop_simps` of the tactic `loop_rw` (loop rewriting with the trace laws, feedback unrolling):
the loop unrolls once on a register (`DCircuit.denoteCP_whileBit_apply`), and its morphism in
the traced category `QSysCat (Fin (2 ^ n))` is the trace of its body-and-test system
(`DCircuit.toHom_whileBit`), on which the trace laws of the category apply. Sequencing is
composition (`DCircuit.toHom_seq`).

## Main results

* `DCircuit.denoteCP_whileBit_apply`: unrolling of the loop on a register.
* `DCircuit.denoteCP_whileBit_of_not`: a loop whose test fails exits with the register.
* `DCircuit.toHom_seq_whileBit`: a circuit followed by a loop is the circuit followed by the
  trace of the body-and-test system.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

noncomputable section

namespace CatCrypt.Quantum

open ReactiveUC

namespace DCircuit

variable {n m : ℕ}

/-- **Unrolling of the dynamic-circuit loop.** On a register with bit `b` set the loop runs
`body` and then the loop; otherwise it returns the register. -/
theorem denoteCP_whileBit_apply (b : Fin m) (body : DCircuit n m) (s : CReg m) :
    denoteCP (.whileBit b body) s =
      if s b then (body.denoteCP s).qbind (denoteCP (.whileBit b body))
      else CPComp.qpure s :=
  congrFun (denoteCP_whileBit_unfold b body) s

attribute [loop_simps] denoteCP_whileBit_apply toHom_whileBit toHom_seq

/-- **A test of `loop_rw`.** A loop whose test fails on the register exits with it:
unrolling, then the case split. -/
theorem denoteCP_whileBit_of_not (b : Fin m) (body : DCircuit n m) (s : CReg m)
    (hs : s b = false) :
    denoteCP (.whileBit b body) s = CPComp.qpure s := by
  loop_rw [hs, Bool.false_eq_true, ite_false]

/-- **A test of `loop_rw`.** A circuit followed by a loop is the morphism of the circuit
followed by the trace of the body-and-test system: sequencing, then the loop as a trace. -/
theorem toHom_seq_whileBit (c : DCircuit n m) (b : Fin m) (body : DCircuit n m) :
    toHom (.seq c (.whileBit b body)) =
      toHom c ≫ TracedCategory.trace (CRegObj n m)
        (QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m)
            ((splitBit b) ∘ Sum.elim id id) ≫
          (toHom body ⊗ₘ 𝟙 (CRegObj n m)) ≫
          QSysCat.homOfFun (X := CRegObj n m ⊗ CRegObj n m) (Y := CRegObj n m ⊗ CRegObj n m)
            Sum.swap) := by
  loop_rw

end DCircuit

end CatCrypt.Quantum
