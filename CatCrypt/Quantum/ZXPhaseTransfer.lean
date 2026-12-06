/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXResGraph
public import Transfer.Statements.ParamTransferTac

/-!
# The phase representation change, as a transfer domain

Replacing a real phase by a residue is a change of representation of the kind
ParamTransfer's `TransferDom` consumes, and it has the same shape as the
`ℤ ↠ ZMod p` retraction: a decoder that is a section, with no inverse on the
other side.

The relation is not equality of reals. `graphDenote` reads a phase only through
`Complex.exp (I * α)`, so a real and a residue are related when their
exponentials agree. Under equality of reals `phaseOfResidue` would not be a
section at all, since `α` and `α + 2π` are different reals with one exponential.

Registering the domain makes `forallTransfer` carry a statement about every real
phase to one about every residue, where the residue side carries no
`IsCliffordPhase` side condition.

## Main definitions

* `PhaseResidueRel` — a real and a residue are related when their phase
  exponentials agree.
* `phaseResidueDom` — the retraction at the `(map0, map2a)` level the `∀`-rule
  consumes, and the `TransferDom` instance built from it.

## Main results

* `phaseForallTransfer` — a statement about every real phase transfers to one
  about every residue.
* `exp_phaseOfResidue_ne_zero` — a worked transfer.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open Transfer Transfer.Param

/-- A real phase and a residue are related when their phase exponentials agree,
    which is all `graphDenote` reads of a phase. -/
def PhaseResidueRel (α : ℝ) (k : Fin 8) : Prop :=
  Complex.exp (Complex.I * (α : ℂ)) = Complex.exp (Complex.I * (phaseOfResidue k : ℝ))

/-- The retraction `ℝ ⇀ Fin 8`, at the level `forallTransfer` and `TransferDom`
    consume. Forward is nothing: no total map sends a real to a residue, since
    only the multiples of `π/4` have one. Backward is `phaseOfResidue`, a section by
    `rfl`, which is the `map2a` the engine needs. -/
noncomputable def phaseResidueDom : Param .map0 .map2a ℝ (Fin 8) where
  R := PhaseResidueRel
  fwd := ⟨⟩
  bwd := ⟨phaseOfResidue, fun _ _ h => by subst h; rfl⟩

/-- The phase representation change resolves for `param_transfer` with no
    caller-named relation, like the `ℤ ↠ ZMod p` retraction it copies. -/
noncomputable instance instTransferDomPhaseResidue : TransferDom ℝ (Fin 8) where
  dom := phaseResidueDom

/-- A statement about every real phase transfers to one about every residue.
    The obligation is discharged on related pairs, so the residue side never
    mentions `IsCliffordPhase`. -/
theorem phaseForallTransfer {P : ℝ → Prop} {P' : Fin 8 → Prop}
    (PB : ∀ (α : ℝ) (k : Fin 8), PhaseResidueRel α k → (P α → P' k)) :
    (∀ α : ℝ, P α) → (∀ k : Fin 8, P' k) :=
  forallTransfer phaseResidueDom PB

/-- A worked transfer: that no phase exponential vanishes is a fact about the
    reals, and the residue form follows from it across the retraction rather
    than by a second proof. -/
theorem exp_phaseOfResidue_ne_zero :
    ∀ k : Fin 8, Complex.exp (Complex.I * (phaseOfResidue k : ℝ)) ≠ 0 :=
  phaseForallTransfer
    (P := fun α => Complex.exp (Complex.I * (α : ℂ)) ≠ 0)
    (fun _ _ hR hP => hR ▸ hP)
    (fun _ => Complex.exp_ne_zero _)

end CatCrypt.Quantum.ZXGraph
