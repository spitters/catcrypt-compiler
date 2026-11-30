/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.RelationalWRPCalls
public import CatCrypt.Crypto.SecureCompilation.RelationalFrontMachine

/-!
# The relational front and the machine backends as pasted refinement squares

The chain of `RelationalFrontMachine` (relational tie, IR seam, backend theorem) is the vertical
pasting `RefinementWP.Refines.vcomp_top` of three refinement squares of pure programs over a
`RelationalFront.RealizedKernel` `R`:

* the realization square: `pure (R.bop x y)` refines `pure (op a b)` at the encoding relation
  when `x` and `y` encode `a` and `b` (`realization_square`, from `R.relatedBinOp`);
* the IR seam: `pure (Com.denote R.com (y, x))` refines `pure (R.bop x y)` along the identity
  concretization at the equality relation (`seam_square`, from `R.com_denotes_bop`);
* the backend square: a machine state `m` whose result register `reg m` holds
  `Com.denote R.com V` gives the refinement of `pure (Com.denote R.com V)` by `pure m` at the
  relation `reg m = v` (`backend_square`).

The pasted square relates the machine program to `pure (op a b)` at the relation "the result
register holds the encoding of the result" (`realizedKernel_machine_square`). Over the exact
monad `MonoPT Unit` a refinement of pure programs at a relation `R` gives `R` itself
(`rel_of_refines_pure`), which yields the statement of
`RelationalFront.RealizedKernel.mres_computes_source` and of the worked kernel
`RelationalFront.addMod251_source_eq_arm` from the pasted square.

## Main definitions

* `regRel reg`: the relation of a machine state and a value held in its result register.

## Main results

* `realization_square`, `seam_square`, `backend_square`: the three squares.
* `realizedKernel_machine_square_gen`: the pasting along an arbitrary machine concretization.
* `realizedKernel_machine_square`: the pasting along the identity, at the encoding relation.
* `mres_computes_source_of_square`, `addMod251_source_eq_arm_of_square`: the worked statements
  from the pasted square.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.RelationalWRP

open RefinementWP Std.WP Lean.Order
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.RelationalFront
open CatCrypt.Refinement.WRPParam

/-! ## Composite relations through the identity -/

section RelComp

universe v w

variable {Pred : Type w} [Assertion Pred]

/-- The identity concretization preserves suprema. -/
theorem id_supPreserving : (Concretization.id (APred := Pred)).SupPreserving.{_, v} :=
  fun _ => PartialOrder.rel_refl

/-- Through the identity concretization, the graph of `f` composed with a relation `R₁` is
    `R₁` at `f`. -/
theorem id_relComp_ofProp_graph {CVal BVal AVal : Type v} (f : CVal → BVal)
    (R₁ : BVal → AVal → Prop) :
    (Concretization.id (APred := Pred)).relComp
        (fun c b => CompleteLattice.ofProp (f c = b))
        (fun b a => CompleteLattice.ofProp (R₁ b a)) =
      fun c a => CompleteLattice.ofProp (R₁ (f c) a) := by
  funext cv av
  apply PartialOrder.rel_antisymm
  · apply Lean.Order.iSup_le
    intro bv
    change meet (CompleteLattice.ofProp (f cv = bv)) (CompleteLattice.ofProp (R₁ bv av)) ⊑ _
    rw [CompleteLattice.ofProp_meet_le_eq_imp]
    rintro rfl
    exact PartialOrder.rel_refl
  · refine PartialOrder.rel_trans ?_ (Lean.Order.le_iSup _ (f cv))
    exact le_meet _ _ _
      (PartialOrder.rel_trans (le_top _) (CompleteLattice.top_le_ofProp _ rfl))
      PartialOrder.rel_refl

end RelComp

/-! ## The three squares -/

section Squares

universe u w w'

variable {A : Type} {op : A → A → A}
  {mc mb ma : Type → Type u} [Monad mc] [Monad mb] [Monad ma]
  {CPred BPred APred : Type w} {CE BE AE : Type w'}
  [Assertion CPred] [Assertion BPred] [Assertion APred]
  [Assertion CE] [Assertion BE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad mb BPred BE] [WPMonad ma APred AE]
  [Heyting CPred] [Heyting BPred] [WPMonadExact mb] [WPMonadExact ma]

/-- The relation of a machine state `m` and a value `v`: the result register `reg m` holds
    `v`. -/
abbrev regRel {M : Type} (reg : M → BitVec 64) : M → BitVec 64 → Prop :=
  fun m v => reg m = v

omit [WPMonadExact mb] in
/-- The realization square of a realized kernel: `pure (R.bop x y)` refines `pure (op a b)` at
    the encoding relation when `x` and `y` encode `a` and `b`. -/
theorem realization_square (R : RealizedKernel op) (γ : Concretization BPred APred)
    (eps : AE → BE) {x y : BitVec 64} {a b : A} (ha : R.realization.enc a = x)
    (hb : R.realization.enc b = y) :
    RefinementWP.Refines top γ eps (pure (R.bop x y) : mb (BitVec 64)) (pure (op a b) : ma A)
      (fun c v => CompleteLattice.ofProp (encRelC R.realization.enc c v)) := by
  have := R.relatedBinOp
  exact refines_pure_binOp R.realization.enc γ eps ha hb

/-- The IR seam of a realized kernel as a square along the identity concretization: the pure
    program of the denotation of the emitted `Com` at `(y, x)` refines `pure (R.bop x y)` at the
    equality relation. -/
theorem seam_square (R : RealizedKernel op) (x y : BitVec 64) :
    RefinementWP.Refines top (Concretization.id (APred := BPred)) (fun e : BE => e)
      (pure (Com.denote R.com (.cons y (.cons x .nil))) : mb (BitVec 64))
      (pure (R.bop x y) : mb (BitVec 64)) (eqRel (CPred := BPred)) :=
  CatCrypt.Refinement.WRPRelLift.refines_pure_pure _ _ (R := Eq) (R.com_denotes_bop y x)

omit [Heyting BPred] in
/-- The backend square of a realized kernel: a machine state `m` whose result register holds
    the denotation of the emitted `Com` at `V` gives the refinement of the pure program of that
    denotation by `pure m` at the relation `regRel reg`. -/
theorem backend_square (R : RealizedKernel op) {M : Type} (reg : M → BitVec 64) (m : M)
    (V : Ctxt.Valuation ([.reg 64, .reg 64] : Ctxt jasminDialect))
    (h : reg m = Com.denote R.com V) (γ : Concretization CPred BPred) (eps : BE → CE) :
    RefinementWP.Refines top γ eps (pure m : mc M) (pure (Com.denote R.com V) : mb (BitVec 64))
      (fun c v => CompleteLattice.ofProp (regRel reg c v)) :=
  CatCrypt.Refinement.WRPRelLift.refines_pure_pure _ _ h

/-- The pasting of the realization square, the IR seam and a backend square along an arbitrary
    machine concretization `γ₂` that preserves suprema: the machine program `c` refines
    `pure (op a b)` at the composite of the backend relation and the encoding relation. -/
theorem realizedKernel_machine_square_gen (R : RealizedKernel op)
    (γ₁ : Concretization BPred APred) (eps₁ : AE → BE) (γ₂ : Concretization CPred BPred)
    (eps₂ : BE → CE) (hsup : γ₂.SupPreserving.{_, 0}) {M : Type} {c : mc M}
    {Qm : M → BitVec 64 → CPred} (a b : A)
    (hback : RefinementWP.Refines top γ₂ eps₂ c
      (pure (Com.denote R.com
        (.cons (R.realization.enc b) (.cons (R.realization.enc a) .nil))) : mb (BitVec 64)) Qm) :
    RefinementWP.Refines top (γ₂.comp (Concretization.id.comp γ₁)) (fun e => eps₂ (eps₁ e))
      c (pure (op a b) : ma A)
      (γ₂.relComp Qm (fun c v => CompleteLattice.ofProp (encRelC R.realization.enc c v))) := by
  have h₁₂ := Refines.vcomp_top id_supPreserving
    (realization_square (mb := mb) (ma := ma) R γ₁ eps₁ (rfl : R.realization.enc a = _)
      (rfl : R.realization.enc b = _))
    (seam_square (mb := mb) (BE := BE) R (R.realization.enc a) (R.realization.enc b))
  rw [Concretization.id_relComp_eqRel] at h₁₂
  exact Refines.vcomp_top hsup h₁₂ hback

/-- The pasting of the realization square, the IR seam and the backend square along the
    identity concretization: the pure program of a machine state `m` whose result register holds
    the denotation of the emitted `Com` at the encoded operands refines `pure (op a b)` at the
    relation "the result register holds the encoding of the result". -/
theorem realizedKernel_machine_square (R : RealizedKernel op)
    (γ₁ : Concretization BPred APred) (eps₁ : AE → BE) {M : Type} (reg : M → BitVec 64)
    (m : M) (a b : A)
    (h : reg m = Com.denote R.com
      (.cons (R.realization.enc b) (.cons (R.realization.enc a) .nil))) :
    RefinementWP.Refines top (Concretization.id.comp (Concretization.id.comp γ₁))
      (fun e => eps₁ e) (pure m : mb M) (pure (op a b) : ma A)
      (fun c v => CompleteLattice.ofProp (encRelC R.realization.enc (reg c) v)) := by
  have := realizedKernel_machine_square_gen (mc := mb) (ma := ma) R γ₁ eps₁ Concretization.id
    (fun e : BE => e) id_supPreserving a b
    (backend_square (mc := mb) (mb := mb) R reg m _ h Concretization.id (fun e : BE => e))
  rwa [id_relComp_ofProp_graph] at this

end Squares

/-! ## The worked statements from the pasted square -/

section Worked

/-- Over the exact monad `MonoPT Unit` along the identity concretization, a refinement of pure
    programs at the relation `ofProp ∘ R` gives `R` at the two values. -/
theorem rel_of_refines_pure {α β : Type} {R : α → β → Prop} {c : α} {a : β}
    (h : RefinementWP.Refines top (Concretization.id (APred := Unit → Prop)) (fun e : Unit => e)
      (pure c : MonoPT Unit α) (pure a : MonoPT Unit β)
      (fun x y => CompleteLattice.ofProp (R x y))) :
    R c a := by
  have h1 : Concretization.id.post (fun x y => CompleteLattice.ofProp (R x y))
      (fun y (_ : Unit) => y = a) c () :=
    refines_top_iff.1 h (fun y _ => y = a) () () rfl
  obtain ⟨av, hR, rfl⟩ := (Concretization.post_apply ..).1 h1
  grind

/-- The statement of `RelationalFront.RealizedKernel.mres_computes_source` from the pasted
    square `realizedKernel_machine_square`, with the machine state the machine result itself. -/
theorem mres_computes_source_of_square {A : Type} {op : A → A → A} (R : RealizedKernel op)
    (mres : Ctxt.Valuation ([.reg 64, .reg 64] : Ctxt jasminDialect) → BitVec 64)
    (h_emit : ∀ V, mres V = Com.denote R.com V) (a b : A) :
    R.realization.enc (op a b)
      = mres (.cons (R.realization.enc b) (.cons (R.realization.enc a) .nil)) :=
  rel_of_refines_pure (R := fun c v => encRelC R.realization.enc (id c) v)
    (realizedKernel_machine_square (mb := MonoPT Unit) (ma := MonoPT Unit) R
      Concretization.id (fun e : Unit => e) id _ a b (h_emit _))

open CatCrypt.Crypto.SecureCompilation.ScalarLinDeBruijn
open CatCrypt.Crypto.SecureCompilation.ScalarLinFront
open CatCrypt.Crypto.SecureCompilation.ARMBackend
open CatCrypt.Crypto.SecureCompilation.ARMBackend.ComToArm

/-- The statement of `RelationalFront.addMod251_source_eq_arm` from the pasted square: the
    backend square is the AArch64 theorem `fieldAddMod251Com_arm_e2e` at the result register. -/
theorem addMod251_source_eq_arm_of_square (a b : ZMod 251)
    (s : BState) (hs : s.regs = envOf 2
      ((.cons (addMod251RealizedKernel.realization.enc b)
        (.cons (addMod251RealizedKernel.realization.enc a) .nil) :
          Ctxt.Valuation ([.reg 64, .reg 64] : Ctxt jasminDialect)))) :
    addMod251RealizedKernel.realization.enc ((fun x y : ZMod 251 => x + y) a b)
      = ((ComToArm.armTarget.runOps s
          (ComToArm.armTarget.compile (comToRegProg fieldAddMod251Com 2))).regs)
          (comRetName fieldAddMod251Com 2) :=
  rel_of_refines_pure (R := fun (st : BState) v => encRelC addMod251RealizedKernel.realization.enc
      (st.regs (comRetName fieldAddMod251Com 2)) v)
    (realizedKernel_machine_square (mb := MonoPT Unit) (ma := MonoPT Unit)
      addMod251RealizedKernel Concretization.id (fun e : Unit => e)
      (fun st : BState => st.regs (comRetName fieldAddMod251Com 2))
      (ComToArm.armTarget.runOps s
        (ComToArm.armTarget.compile (comToRegProg fieldAddMod251Com 2))) a b
      (FieldEmitGoldenAddMod.fieldAddMod251Com_arm_e2e _ s hs))

end Worked

end CatCrypt.Crypto.SecureCompilation.RelationalWRP
