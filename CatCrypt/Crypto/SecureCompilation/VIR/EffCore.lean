/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.LoweringDataComp
public import CatCrypt.Crypto.SecureCompilation.VIR.CoreM

/-!
# Effectful denotation of dialect lowerings

A pure dialect lifts into any monad by `DialectDenoteM.ofPure`. For a lawful monad `M`, the
fundamental lemma of a `LoweringData` holds in the equational form
`(L.lowerCom c).denoteM (mapVal V) = transTy <$> c.denoteM V`, by induction on the block with
`bind_congr`. For lifted pure dialects it reduces to `ComParametricityTransport.fundamental`.

## Main definitions

* `DialectDenoteM.ofPure`: the denotation of a pure dialect in a monad.
* `OpLowerTransportsM`: the leaf condition of a lowering in a monad.

## Main results

* `Com.denoteM_ofPure`: the lifted denotation of a block is `pure` of its pure denotation.
* `fundamentalM`: the fundamental lemma of a lowering in a lawful monad.
* `fundamentalM_ofPure`: its instance at a lifted pure dialect.
* `comp_fundamentalM`: the lemma for the composite of two lowerings.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.VIR.EffCore

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt (Var Valuation)
open CatCrypt.Crypto.SecureCompilation.VIR.ComParametricityTransport
open CatCrypt.Crypto.SecureCompilation.VIR.LoweringDataComp

section EffCore

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] [DialectDenote d]

/-- The lift of a pure dialect into a monad: each operation returns its pure value. -/
@[reducible] def DialectDenoteM.ofPure (d : Dialect) (M : Type → Type) [Pure M] [TyDenote d.Ty]
    [DialectSignature d] [DialectDenote d] : DialectDenoteM d M where
  denoteM op args := pure (DialectDenote.denote op args)

/-- A lifted expression runs as its value. -/
theorem Expr.denoteM_ofPure {M : Type → Type} [Monad M] {Γ : Ctxt d} {t : d.Ty}
    (e : Expr d Γ t) (V : Valuation Γ) :
    letI := DialectDenoteM.ofPure d M
    e.denoteM (M := M) V = pure (e.denote V) := by
  obtain ⟨op, rfl, args⟩ := e
  rfl

/-- A lifted block runs as its value. -/
theorem Com.denoteM_ofPure {M : Type → Type} [Monad M] [LawfulMonad M] :
    ∀ {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t) (V : Valuation Γ),
    letI := DialectDenoteM.ofPure d M
    c.denoteM (M := M) V = pure (c.denote V)
  | _, _, .ret _, _ => rfl
  | _, _, .var e body, V => by
      let _ := DialectDenoteM.ofPure d M
      change e.denoteM (M := M) V >>= _ = _
      rw [Expr.denoteM_ofPure e V, pure_bind]
      exact Com.denoteM_ofPure body _

end EffCore

section FundamentalM

variable {d d' : Dialect} [TyDenote d.Ty] [DialectSignature d] [TyDenote d'.Ty]
  [DialectSignature d']

/-- The leaf square of an operation in a monad: the lowered expression runs as the transport
of the source expression. -/
def OpLowerTransportsM (M : Type → Type) [Monad M] [DialectDenoteM d M] [DialectDenoteM d' M]
    (L : LoweringData d d') (transTy : TransTy L) (mapVal : MapVal L) : Prop :=
  ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t) (V : Valuation Γ),
    (L.lowerExpr e).denoteM (M := M) (mapVal V) = (transTy : ⟦t⟧ → ⟦L.mapTy t⟧) <$> e.denoteM V

/-- The value of a block carried along an equality of contexts. -/
theorem denoteM_cast {M : Type → Type} [Monad M] [DialectDenoteM d' M] {Γ₁ Γ₂ : Ctxt d'}
    {t : d'.Ty} (h : Γ₁ = Γ₂) (c : Com d' Γ₁ t) (W : Valuation Γ₁) (W' : Valuation Γ₂)
    (hW : W = h ▸ W') : (h ▸ c : Com d' Γ₂ t).denoteM (M := M) W' = c.denoteM W := by
  subst h
  subst hW
  rfl

/-- The fundamental lemma of `LoweringData` in a lawful monad, in equational form. The lowering
maps one expression to one expression, so the induction goes through with `bind_congr`. -/
theorem fundamentalM {M : Type → Type} [Monad M] [LawfulMonad M] [DialectDenoteM d M]
    [DialectDenoteM d' M] (L : LoweringData d d') (transTy : TransTy L) (mapVal : MapVal L)
    (hVar : VarTransports L transTy mapVal) (hOp : OpLowerTransportsM M L transTy mapVal)
    (hExt : MapValExtends L transTy mapVal) :
    ∀ {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t) (V : Valuation Γ),
      (L.lowerCom c).denoteM (M := M) (mapVal V) = (transTy : ⟦t⟧ → ⟦L.mapTy t⟧) <$> c.denoteM V
  | _, _, .ret v, V => by
      change pure _ = _ <$> pure _
      rw [map_pure, hVar v V]
  | Γ, _, .var (t := t) e body, V => by
      change (L.lowerExpr e).denoteM (mapVal V) >>= _ = _ <$> (e.denoteM V >>= _)
      rw [hOp e V, map_bind, bind_map_left]
      refine bind_congr fun x => ?_
      rw [← fundamentalM L transTy mapVal hVar hOp hExt body (V.extend x)]
      exact denoteM_cast (L.mapCtx_cons t Γ) (L.lowerCom body) _ _ (hExt V x)

end FundamentalM

/-- For lifted pure dialects the monadic square is the pure square of
`ComParametricityTransport.fundamental` under `Com.denoteM_ofPure`. -/
theorem fundamentalM_ofPure {d d' : Dialect} [TyDenote d.Ty] [DialectSignature d]
    [DialectDenote d] [TyDenote d'.Ty] [DialectSignature d'] [DialectDenote d']
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (L : LoweringData d d') (transTy : TransTy L) (mapVal : MapVal L)
    (hVar : VarTransports L transTy mapVal) (hOp : OpLowerTransports L transTy mapVal)
    (hExt : MapValExtends L transTy mapVal) {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t)
    (V : Valuation Γ) :
    letI := DialectDenoteM.ofPure d M
    letI := DialectDenoteM.ofPure d' M
    (L.lowerCom c).denoteM (M := M) (mapVal V) =
      (transTy : ⟦t⟧ → ⟦L.mapTy t⟧) <$> c.denoteM (M := M) V := by
  rw [Com.denoteM_ofPure, Com.denoteM_ofPure, map_pure,
    fundamental L transTy mapVal hVar hOp hExt c V]

section Comp

variable {d d' d'' : Dialect} [TyDenote d.Ty] [DialectSignature d] [TyDenote d'.Ty]
  [DialectSignature d'] [TyDenote d''.Ty] [DialectSignature d'']

/-- The composite of two lowerings satisfies the monadic square at the composite transports: the
lowering of `L1.comp L2` is the chain of the two lowerings (`lowerCom_comp`), and the
squares of `fundamentalM` compose under `Functor.map_map`. -/
theorem comp_fundamentalM {M : Type → Type} [Monad M] [LawfulMonad M] [DialectDenoteM d M]
    [DialectDenoteM d' M] [DialectDenoteM d'' M] (L1 : LoweringData d d')
    (L2 : LoweringData d' d'')
    (transTy1 : TransTy L1) (mapVal1 : MapVal L1)
    (hVar1 : VarTransports L1 transTy1 mapVal1)
    (hOp1 : OpLowerTransportsM M L1 transTy1 mapVal1)
    (hExt1 : MapValExtends L1 transTy1 mapVal1)
    (transTy2 : TransTy L2) (mapVal2 : MapVal L2)
    (hVar2 : VarTransports L2 transTy2 mapVal2)
    (hOp2 : OpLowerTransportsM M L2 transTy2 mapVal2)
    (hExt2 : MapValExtends L2 transTy2 mapVal2)
    {Γ : Ctxt d} {t : d.Ty} (c : Com d Γ t) (V : Valuation Γ) :
    ((L1.comp L2).lowerCom c).denoteM (M := M) (compMapVal L1 L2 mapVal1 mapVal2 V) =
      (compTransTy L1 L2 transTy1 transTy2 : ⟦t⟧ → ⟦(L1.comp L2).mapTy t⟧) <$> c.denoteM V := by
  rw [lowerCom_comp L1 L2 c]
  have h2 := fundamentalM L2 transTy2 mapVal2 hVar2 hOp2 hExt2 (L1.lowerCom c) (mapVal1 V)
  have h1 := fundamentalM L1 transTy1 mapVal1 hVar1 hOp1 hExt1 c V
  refine h2.trans ?_
  rw [h1, Functor.map_map]
  rfl

end Comp

end CatCrypt.Crypto.SecureCompilation.VIR.EffCore
