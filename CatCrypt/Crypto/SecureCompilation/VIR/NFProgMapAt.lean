/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.NFProgMap

/-!
# `NFProg.map?` over a carried target context

`NFProg.map? P hT p ren` lowers the expressions and variables of `p` by `P.lowerExprBlock?`
and `P.mapVar`, whose values live in `P.mapCtx Γ`. Contexts are run-time data, so a lowering
whose `P.mapCtx` is `List.map` builds a list of the length of `Γ` at every expression and
variable.

`NFProg.mapAt?` is the same recursion with the mapped context `Θ = P.mapCtx Γ` passed as an
argument, extended by one cell per binding, and with the variable and block maps of the
lowering taken at that context (`PartialBlockLowering.At`). A lowering whose maps read `Θ`
does not rebuild it.

## Main definitions

* `PartialBlockLowering.At` — the variable and block maps of a lowering over a given mapped
  context.
* `NFProg.mapAt?` — `map?` with the mapped context carried.

## Main results

* `NFProg.mapAt?_eq_map?` — `mapAt?` at maps that agree with those of `P` is `map?`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.VIR

open Ctxt (Var)
open BlockLoweringCPS (consHom castHom)

/-- The variable and block maps of a partial block lowering over a context `Θ` equal to
    the mapped context. -/
structure PartialBlockLowering.At {d d' : Dialect} [DialectSignature d] [DialectSignature d']
    (P : PartialBlockLowering d d') where
  /-- Variable transport into `Θ`. -/
  var : ∀ (Θ : Ctxt d') {Γ : Ctxt d} {t : d.Ty}, Θ = P.mapCtx Γ → Var Γ t → Var Θ (P.mapTy t)
  /-- The block of an expression over `Θ`. -/
  block : ∀ (Θ : Ctxt d') {Γ : Ctxt d} {t : d.Ty}, Θ = P.mapCtx Γ → Expr d Γ t →
    Option (Com d' Θ (P.mapTy t))

namespace PartialBlockLowering

variable {d d' : Dialect} [DialectSignature d] [DialectSignature d']

/-- A context equal to the mapped context stays so under one binding. -/
theorem cons_mapCtx (P : PartialBlockLowering d d') {Θ : Ctxt d'} {Γ : Ctxt d}
    (h : Θ = P.mapCtx Γ) (t : d.Ty) : P.mapTy t :: Θ = P.mapCtx (t :: Γ) := by
  rw [P.mapCtx_cons, h]

/-- A context equal to the mapped context stays so under a tuple of bindings. -/
theorem append_mapCtx (P : PartialBlockLowering d d') {Θ : Ctxt d'} {Γ : Ctxt d}
    (h : Θ = P.mapCtx Γ) : (cs : List d.Ty) → cs.map P.mapTy ++ Θ = P.mapCtx (cs ++ Γ)
  | [] => h
  | c :: cs => P.cons_mapCtx (P.append_mapCtx h cs) c

end PartialBlockLowering

namespace NFProg

section MapAt

variable {d d' : Dialect.{0, 0}} [DialectSignature d] [TyDenote d.Ty] [HasWord64 d]
  [HasBoolBit d] [DialectSignature d'] [TyDenote d'.Ty] [HasWord64 d'] [HasBoolBit d']

/-- The renaming of `a :: Θ` into `a' :: Δ` that sends the head to the head and the tail
    through `ren`, for `a = a'`. -/
def liftAt {Θ Δ : Ctxt d'} {a a' : d'.Ty} (h : a = a') (ren : Ctxt.Hom Θ Δ) :
    Ctxt.Hom (a :: Θ) (a' :: Δ) :=
  consHom (fun w => .there (ren w)) (varTyCast h.symm .here)

/-- The renaming of `cs.map P.mapTy ++ Θ` that sends the prefix to the prefix and the rest
    through `ren`. -/
def appAt (P : PartialBlockLowering d d') {Θ Δ : Ctxt d'} : (cs : List d.Ty) →
    Ctxt.Hom Θ Δ → Ctxt.Hom (cs.map P.mapTy ++ Θ) (cs.map P.mapTy ++ Δ)
  | [], ren => ren
  | _ :: cs, ren => liftAt rfl (appAt P cs ren)

/-- An argument vector of variables mapped by `f`. -/
def argsAt (P : PartialBlockLowering d d') {Γ : Ctxt d} {Δ : Ctxt d'}
    (f : ∀ {t : d.Ty}, Var Γ t → Var Δ (P.mapTy t)) :
    {ts : List d.Ty} → HVector (fun t => Var Γ t) ts →
    HVector (fun t => Var Δ t) (ts.map P.mapTy)
  | [], .nil => .nil
  | _ :: _, .cons v vs => .cons (f v) (argsAt P f vs)

/-- **`map?` with the mapped context `Θ` carried**: the recursion of `map?`, with the
    variable and block maps `L` taken at `Θ`, and `Θ` extended by one cell per binding. -/
def mapAt? (P : PartialBlockLowering d d') (hT : P.RegionTypes) (L : P.At) :
    {Γ : Ctxt d} → {ts : List d.Ty} → NFProg d Γ ts → (Θ : Ctxt d') → Θ = P.mapCtx Γ →
    {Δ : Ctxt d'} → Ctxt.Hom Θ Δ → Option (NFProg d' Δ (ts.map P.mapTy))
  | _, _, .ret vs, Θ, h, _, ren => some (.ret (argsAt P (fun v => ren (L.var Θ h v)) vs))
  | _, _, .var (t := u) e k, Θ, h, _, ren =>
      (L.block Θ h e).bind fun blk =>
        spliceNF? (Com.rename ren blk)
          (fun ren' res => mapAt? P hT L k (P.mapTy u :: Θ) (P.cons_mapCtx h u)
            (consHom (fun w => ren' (ren w)) res))
  | _, _, .forLoop (cs := cs) count inits body k, Θ, h, _, ren =>
      (mapAt? P hT L body (cs.map P.mapTy ++ (P.mapTy HasWord64.word :: Θ))
          (P.append_mapCtx (P.cons_mapCtx h _) cs)
          (appAt P cs (liftAt hT.word_eq ren))).bind fun body' =>
        (mapAt? P hT L k (cs.map P.mapTy ++ Θ) (P.append_mapCtx h cs)
            (appAt P cs ren)).map fun k' =>
          .forLoop (varTyCast hT.word_eq (ren (L.var Θ h count)))
            (argsAt P (fun v => ren (L.var Θ h v)) inits) body' k'
  | _, _, .ifThenElse (rs := rs) cond thn els k, Θ, h, _, ren =>
      (mapAt? P hT L thn Θ h ren).bind fun thn' =>
        (mapAt? P hT L els Θ h ren).bind fun els' =>
          (mapAt? P hT L k (rs.map P.mapTy ++ Θ) (P.append_mapCtx h rs)
              (appAt P rs ren)).map fun k' =>
            .ifThenElse (varTyCast hT.bit_eq (ren (L.var Θ h cond))) thn' els' k'
  | _, _, .whileLoop (cs := cs) inits body k, Θ, h, _, ren =>
      (mapAt? P hT L body (cs.map P.mapTy ++ Θ) (P.append_mapCtx h cs)
          (appAt P cs ren)).bind fun body' =>
        (mapAt? P hT L k (cs.map P.mapTy ++ Θ) (P.append_mapCtx h cs)
            (appAt P cs ren)).map fun k' =>
          .whileLoop (argsAt P (fun v => ren (L.var Θ h v)) inits)
            (castRetHead hT.bit_eq body') k'
  | _, _, .call (rs := rs) f args k, Θ, h, _, ren =>
      (mapAt? P hT L k (rs.map P.mapTy ++ Θ) (P.append_mapCtx h rs)
          (appAt P rs ren)).map (.call f (argsAt P (fun v => ren (L.var Θ h v)) args))

omit [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d] [TyDenote d'.Ty] [HasWord64 d']
  [HasBoolBit d'] in
/-- `liftTo` is `liftAt` after the cast of the context. -/
private theorem liftTo_eq_liftAt (P : PartialBlockLowering d d') {Γ : Ctxt d} {t : d.Ty}
    {Θ Δ : Ctxt d'} {t' : d'.Ty} (e : Θ = P.mapCtx Γ) (h : P.mapTy t = t')
    (ren : Ctxt.Hom Θ Δ) :
    @Eq (Ctxt.Hom (P.mapCtx (t :: Γ)) (t' :: Δ))
      (liftTo P h (fun v => ren (castHom e.symm v)))
      (fun v => liftAt h ren (castHom (P.cons_mapCtx e t).symm v)) := by
  subst e
  rfl

omit [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d] [TyDenote d'.Ty] [HasWord64 d']
  [HasBoolBit d'] in
/-- `appHom` is `appAt` after the cast of the context. -/
private theorem appHom_eq_appAt (P : PartialBlockLowering d d') {Γ : Ctxt d}
    {Θ Δ : Ctxt d'} (e : Θ = P.mapCtx Γ) (ren : Ctxt.Hom Θ Δ) : (cs : List d.Ty) →
    @Eq (Ctxt.Hom (P.mapCtx (cs ++ Γ)) (cs.map P.mapTy ++ Δ))
      (appHom P cs (fun v => ren (castHom e.symm v)))
      (fun v => appAt P cs ren (castHom (P.append_mapCtx e cs).symm v))
  | [] => rfl
  | _ :: cs =>
      (congrArg (liftTo P rfl) (appHom_eq_appAt P e ren cs)).trans
        (liftTo_eq_liftAt P (P.append_mapCtx e cs) rfl (appAt P cs ren))

omit [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d] [TyDenote d'.Ty] [HasWord64 d']
  [HasBoolBit d'] in
/-- `argsAt` at the composite of `P.mapVar` and `ren` is `mapArgs`. -/
private theorem argsAt_eq_mapArgs (P : PartialBlockLowering d d') {Γ : Ctxt d}
    {Δ : Ctxt d'} (ren : Ctxt.Hom (P.mapCtx Γ) Δ) : {ts : List d.Ty} →
    (vs : HVector (fun t => Var Γ t) ts) →
    argsAt P (fun v => ren (P.mapVar v)) vs = mapArgs P ren vs
  | [], .nil => rfl
  | _ :: _, .cons v vs => congrArg (HVector.cons (ren (P.mapVar v))) (argsAt_eq_mapArgs P ren vs)

/-- **`mapAt?` is `map?`** when the maps of `L` at the mapped context are those of `P`. -/
theorem mapAt?_eq_map? (P : PartialBlockLowering d d') (hT : P.RegionTypes) (L : P.At)
    (hVar : ∀ {Γ : Ctxt d} {t : d.Ty} (v : Var Γ t), L.var (P.mapCtx Γ) rfl v = P.mapVar v)
    (hBlk : ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t),
      L.block (P.mapCtx Γ) rfl e = P.lowerExprBlock? e)
    {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts) {Δ : Ctxt d'}
    (ren : Ctxt.Hom (P.mapCtx Γ) Δ) :
    mapAt? P hT L p (P.mapCtx Γ) rfl ren = map? P hT p ren := by
  have main : ∀ {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts) (Θ : Ctxt d')
      (e : Θ = P.mapCtx Γ) {Δ : Ctxt d'} (ren : Ctxt.Hom Θ Δ),
      mapAt? P hT L p Θ e ren = map? P hT p (fun v => ren (castHom e.symm v)) := by
    intro Γ ts p
    induction p with
    | ret vs =>
        intro Θ e Δ ren
        subst e
        simp only [mapAt?, map?, hVar]
        exact congrArg (fun x => some (NFProg.ret x)) (argsAt_eq_mapArgs P ren vs)
    | var x k ih =>
        intro Θ e Δ ren
        subst e
        simp only [mapAt?, map?, hBlk, ih]
        rfl
    | forLoop count inits body k ihb ihk =>
        intro Θ e Δ ren
        subst e
        have hb := fun cs : List d.Ty =>
          (congrArg (appHom P cs) (liftTo_eq_liftAt P rfl hT.word_eq ren)).trans
            (appHom_eq_appAt P (P.cons_mapCtx rfl _) (liftAt hT.word_eq ren) cs)
        have hk := appHom_eq_appAt P rfl ren
        simp only [mapAt?, map?, hVar, ihb, ihk]
        rw [argsAt_eq_mapArgs P ren inits]
        exact congr (congrArg (fun r => (map? P hT body r).bind) (hb _).symm)
          (funext fun _ => congrArg (fun r => (map? P hT k r).map _) (hk _).symm)
    | ifThenElse cond thn els k iht ihe ihk =>
        intro Θ e Δ ren
        subst e
        have hk := appHom_eq_appAt P rfl ren
        simp only [mapAt?, map?, hVar, iht, ihe, ihk]
        exact congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
          congrArg (fun r => (map? P hT k r).map _) (hk _).symm))
    | whileLoop inits body k ihb ihk =>
        intro Θ e Δ ren
        subst e
        have hk := appHom_eq_appAt P rfl ren
        simp only [mapAt?, map?, hVar, ihb, ihk]
        rw [argsAt_eq_mapArgs P ren inits]
        exact congr (congrArg (fun r => (map? P hT body r).bind) (hk _).symm)
          (funext fun _ => congrArg (fun r => (map? P hT k r).map _) (hk _).symm)
    | call f args k ih =>
        intro Θ e Δ ren
        subst e
        have hk := appHom_eq_appAt P rfl ren
        simp only [mapAt?, map?, hVar, ih]
        rw [argsAt_eq_mapArgs P ren args]
        exact congrArg (fun r => (map? P hT k r).map _) (hk _).symm
  exact main p _ rfl ren

end MapAt

end NFProg

end CatCrypt.Crypto.SecureCompilation.VIR
