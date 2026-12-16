/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.EffCore
public import RefinementWP.Compile

/-!
# The fundamental lemma of dialect lowerings as a refinement square

The source block runs in an abstract effect `ma` and the lowered block in a concrete effect
`mc`, related by a `Concretization` and an exception map. `fundamental_refines` states that the
lowered block refines the source block at the graph of the type transport; the leaf squares of
the operations are the hypothesis `OpLowerRefines`. `comp_refines` pastes the squares of two
lowerings through the identity concretization.

## Main definitions

* `graphRel`: the graph of a function as a relation.
* `OpLowerRefines`: the refinement square of one lowered operation.

## Main results

* `fundamental_refines`: the lowered block refines the source block.
* `comp_refines`: the square of the composite of two lowerings.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.VIR.EffRefines

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt (Var Valuation)
open CatCrypt.Crypto.SecureCompilation.VIR.ComParametricityTransport
open CatCrypt.Crypto.SecureCompilation.VIR.EffCore
open CatCrypt.Crypto.SecureCompilation.VIR.LoweringDataComp
open RefinementWP Std.WP Lean.Order

universe w w'

section FundamentalRefines

variable {mc ma : Type → Type} [Monad mc] [Monad ma] {CPred APred : Type w} {CE AE : Type w'}
  [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE]

/-- The return relation of a transport: the graph of `f`. -/
noncomputable def graphRel {α α' : Type} (f : α' → α) : α → α' → CPred :=
  fun cv av => CompleteLattice.ofProp (cv = f av)

/-- A refinement under a pure precondition is a refinement under its hypothesis. -/
theorem Refines.of_prop_pre [Heyting CPred] {γ : Concretization CPred APred} {eps : AE → CE}
    {α α' : Type} {c : mc α} {a : ma α'} {Q : α → α' → CPred} {p : Prop}
    (h : p → Refines top γ eps c a Q) : Refines (CompleteLattice.ofProp p) γ eps c a Q := by
  by_cases hp : p
  · exact (h hp).mono (le_top _) fun _ _ => PartialOrder.rel_refl
  · unfold Refines CompleteLattice.ofProp
    simp only [hp, ite_false]
    exact bot_le _

variable {d d' : Dialect} [TyDenote d.Ty] [DialectSignature d] [TyDenote d'.Ty]
  [DialectSignature d'] [DialectDenoteM d ma] [DialectDenoteM d' mc]

/-- The leaf square of an operation as a refinement: the lowered expression in the concrete
effect refines the source expression in the abstract effect, at the graph of the transport. -/
def OpLowerRefines (γ : Concretization CPred APred) (eps : AE → CE) (L : LoweringData d d')
    (transTy : TransTy L) (mapVal : MapVal L) : Prop :=
  ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t) (V : Valuation Γ),
    Refines top γ eps ((L.lowerExpr e).denoteM (M := mc) (mapVal V)) (e.denoteM (M := ma) V)
      (graphRel (transTy : ⟦t⟧ → ⟦L.mapTy t⟧))

/-- The fundamental lemma as a refinement: the source runs in `ma`, the lowered block in `mc`.
The `ret` case is `Refines.compile_pure`; the `var` case is `Refines.seq` at the graph of the
transport, with `Refines.of_prop_pre`. -/
theorem fundamental_refines [Heyting CPred] [WPMonadExact ma] (γ : Concretization CPred APred)
    (eps : AE → CE) (L : LoweringData d d') (transTy : TransTy L) (mapVal : MapVal L)
    (hVar : VarTransports L transTy mapVal)
    (hOp : OpLowerRefines (mc := mc) (ma := ma) γ eps L transTy mapVal)
    (hExt : MapValExtends L transTy mapVal) :
    ∀ {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t) (V : Valuation Γ),
      Refines top γ eps ((L.lowerCom c).denoteM (M := mc) (mapVal V)) (c.denoteM (M := ma) V)
        (graphRel (transTy : ⟦t⟧ → ⟦L.mapTy t⟧))
  | _, _, .ret v, V =>
      Refines.compile_pure (CompleteLattice.le_ofProp _ _ (hVar v V))
  | Γ, _, .var (t := t) e body, V => by
      refine Refines.seq _ (hOp e V) fun cv av => Refines.of_prop_pre fun h => ?_
      subst h
      have ih := fundamental_refines γ eps L transTy mapVal hVar hOp hExt body (V.extend av)
      rwa [← denoteM_cast (L.mapCtx_cons t Γ) (L.lowerCom body) _ _ (hExt V av)] at ih

end FundamentalRefines

section CompRefines

variable {mc mb ma : Type → Type} [Monad mc] [Monad mb] [Monad ma] {CPred APred : Type w}
  {CE BE AE : Type w'} [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion BE]
  [Assertion AE] [WPMonad mc CPred CE] [WPMonad mb CPred BE] [WPMonad ma APred AE]
  {d d' d'' : Dialect} [TyDenote d.Ty] [DialectSignature d] [TyDenote d'.Ty]
  [DialectSignature d'] [TyDenote d''.Ty] [DialectSignature d'']
  [DialectDenoteM d ma] [DialectDenoteM d' mb] [DialectDenoteM d'' mc]

/-- The square of a composite lowering. The squares of the two lowerings paste vertically
(`Refines.vcomp_top`); the second runs through the identity concretization, where the composite
return relation is the graph of the composite transport. -/
theorem comp_refines [Heyting CPred] [WPMonadExact ma] [WPMonadExact mb]
    (γ : Concretization CPred APred) (eps₁ : AE → BE) (eps₂ : BE → CE)
    (L1 : LoweringData d d') (L2 : LoweringData d' d'')
    (transTy1 : TransTy L1) (mapVal1 : MapVal L1)
    (hVar1 : VarTransports L1 transTy1 mapVal1)
    (hOp1 : OpLowerRefines (mc := mb) (ma := ma) γ eps₁ L1 transTy1 mapVal1)
    (hExt1 : MapValExtends L1 transTy1 mapVal1)
    (transTy2 : TransTy L2) (mapVal2 : MapVal L2)
    (hVar2 : VarTransports L2 transTy2 mapVal2)
    (hOp2 : OpLowerRefines (mc := mc) (ma := mb) Concretization.id eps₂ L2 transTy2 mapVal2)
    (hExt2 : MapValExtends L2 transTy2 mapVal2)
    {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t) (V : Valuation Γ) :
    Refines top γ (fun e => eps₂ (eps₁ e))
      (((L1.comp L2).lowerCom c).denoteM (M := mc) (compMapVal L1 L2 mapVal1 mapVal2 V))
      (c.denoteM (M := ma) V)
      (graphRel (compTransTy L1 L2 transTy1 transTy2 : ⟦t⟧ → ⟦(L1.comp L2).mapTy t⟧)) := by
  rw [lowerCom_comp L1 L2 c]
  have h1 := fundamental_refines (mc := mb) (ma := ma) γ eps₁ L1 transTy1 mapVal1 hVar1 hOp1
    hExt1 c V
  have h2 := fundamental_refines (mc := mc) (ma := mb) Concretization.id eps₂ L2 transTy2 mapVal2
    hVar2 hOp2 hExt2 (L1.lowerCom c) (mapVal1 V)
  refine (Refines.vcomp_top Concretization.id_supPreserving h1 h2).mono PartialOrder.rel_refl
    fun cv av => ?_
  unfold Concretization.relComp graphRel
  apply Lean.Order.iSup_le
  intro bv
  change meet (CompleteLattice.ofProp (cv = transTy2 bv))
    (CompleteLattice.ofProp (bv = transTy1 av)) ⊑ _
  rw [CompleteLattice.ofProp_meet_le_eq_imp]
  intro h
  subst h
  rw [CompleteLattice.ofProp_le_eq_imp]
  intro hb
  subst hb
  exact CompleteLattice.top_le_ofProp _ rfl

end CompRefines

end CatCrypt.Crypto.SecureCompilation.VIR.EffRefines
