/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLCP
public import CatCrypt.Quantum.Loop.While
public import CatCrypt.Quantum.Loop.Unfold
public import CatCryptCore.Quantum.SubInstrumentOrder

/-!
# The quantum while loop as a supremum in Selinger's order

The bounded unfoldings `Loop.unfold M C n` of a loop with completely positive guard and body
have completely positive branches, and they increase in Selinger's order on `CPComp d Unit`
(`CatCryptCore.Quantum.SubInstrumentOrder`): the difference of two unfoldings is a finite sum of
terms of the loop series, each completely positive. The completely positive while loop
`CPComp.qwhile M C` is the supremum of this chain (Selinger, *Towards a quantum programming
language*, MSCS 2004, §3.3): the branches of both are the limit of the branches of the
unfoldings.

## Main definitions

* `CPComp.unfold M C n`: the `n`-th bounded unfolding as a completely positive instrument
* `CPComp.unfoldChain M C`: the chain of the bounded unfoldings

## Main results

* `CPComp.unfold_mono`: the unfoldings increase in Selinger's order
* `CPComp.qwhile_eq_ωSup`: the loop is the supremum of the chain of its unfoldings
* `CPComp.loewnerLE_of_le`: Selinger's order on `CPComp d Unit` implies the Löwner order
  `Loop.LoewnerLE` of the underlying programs
-/

@[expose] public section

set_option autoImplicit false

open scoped ComplexOrder Topology
open Filter OmegaCompletePartialOrder

noncomputable section

namespace CatCrypt.Quantum

namespace Loop

variable {d : ℕ}

/-- The branch of the `n`-th unfolding is the `n`-th partial sum of the loop series, as linear
maps. -/
theorem unfold_branch_eq_sum (M : QComp d Bool) (C : QComp d Unit) (n : ℕ) (u : Unit) :
    (unfold M C n).branch u = ∑ k ∈ Finset.range n, term M C k := by
  ext1 ρ
  rw [unfold_branch, LinearMap.sum_apply]

end Loop

namespace CPComp

variable {d : ℕ}

/-- The `n`-th bounded unfolding of `while M do C` as a completely positive instrument. -/
def unfold (M : CPComp d Bool) (C : CPComp d Unit) (n : ℕ) : CPComp d Unit :=
  mk' (Loop.unfold M.toQComp C.toQComp n) fun u => by
    rw [Loop.unfold_branch_eq_sum]
    exact isCPMap_sum _ _ fun k _ => Loop.term_isCP M.branch_cp C.branch_cp k

@[simp]
theorem toQComp_unfold (M : CPComp d Bool) (C : CPComp d Unit) (n : ℕ) :
    (unfold M C n).toQComp = Loop.unfold M.toQComp C.toQComp n :=
  toQComp_mk' _ _

/-- The bounded unfoldings increase in Selinger's order. -/
theorem unfold_mono (M : CPComp d Bool) (C : CPComp d Unit) : Monotone (unfold M C) := by
  intro m n h u
  change _root_.Quantum.MatrixMap.IsCP ((Loop.unfold M.toQComp C.toQComp n).branch u
    - (Loop.unfold M.toQComp C.toQComp m).branch u)
  rw [Loop.unfold_branch_eq_sum, Loop.unfold_branch_eq_sum,
    ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  exact (isCPMap_sum _ _ fun k _ => Loop.term_isCP M.branch_cp C.branch_cp k).isCP

/-- The chain of the bounded unfoldings of `while M do C` in Selinger's order. -/
def unfoldChain (M : CPComp d Bool) (C : CPComp d Unit) : Chain (CPComp d Unit) :=
  ⟨unfold M C, unfold_mono M C⟩

/-- The completely positive while loop is the supremum, in Selinger's order, of the chain of
its bounded unfoldings. -/
theorem qwhile_eq_ωSup (M : CPComp d Bool) (C : CPComp d Unit) :
    qwhile M C = ωSup (unfoldChain M C) := by
  refine _root_.Quantum.DSubInstrument.ext (funext fun u => LinearMap.ext fun ρ => ?_)
  exact tendsto_nhds_unique (Loop.tendsto_unfold_branch M.toQComp C.toQComp u ρ)
    (_root_.Quantum.SubInstrument.tendsto_branch_ωSup (unfoldChain M C) u ρ)

/-- Selinger's order on `CPComp d Unit` implies the Löwner order of the underlying programs. -/
theorem loewnerLE_of_le {C D : CPComp d Unit} (h : C ≤ D) :
    Loop.LoewnerLE C.toQComp D.toQComp :=
  posSemidef_sub_toQComp_branch_of_le h

end CPComp

end CatCrypt.Quantum
