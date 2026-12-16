/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.NFProg

/-!
# Structured programs in a monad

`NFProg.denote` runs a structured program in `Option`. This module gives its denotation in any
monad `M` with a computation `FuelOut.out` for a loop out of fuel: `NFProg.denoteM` at a
call environment `CallEnvM` and a fuel, with the loop iteration `whileIterM`. At `Option` it
is `NFProg.denoteAt` (`NFProg.denoteM_option`).

## Main definitions

* `FuelOut`, `CallEnvM`, `whileIterM`: the out-of-fuel computation, call environments and loop
  iteration in a monad.
* `NFProg.denoteM`: the denotation of a structured program in a monad.

## Main results

* `NFProg.denoteM_option`: at `Option` the denotation is `NFProg.denoteAt`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.VIR

open Ctxt (Var Valuation)
open MultiBlockLowering (hvAppend)

/-- The computation of a loop out of fuel. -/
class FuelOut (M : Type → Type) where
  /-- The computation of a loop out of fuel. -/
  out : {α : Type} → M α

instance : FuelOut Option := ⟨none⟩

/-- The callees of a dialect in a monad. -/
structure CallEnvM (d : Dialect.{0, 0}) [TyDenote d.Ty] (M : Type → Type) where
  /-- The callee of the symbol `f` at the signature `as → rs`. -/
  call : (f : String) → (as rs : List d.Ty) → Valuation as → M (Valuation rs)

section NFProgM

variable {d : Dialect.{0, 0}} [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
  {M : Type → Type} [Monad M] [FuelOut M]

/-- `NFProg.whileIter` in a monad. -/
def whileIterM {cs : List d.Ty}
    (step : Valuation cs → M (Valuation (HasBitType.bit (d := d) :: cs))) :
    Nat → Valuation cs → M (Valuation cs)
  | 0, _ => FuelOut.out
  | n + 1, acc => step acc >>= fun r =>
      if HasBoolBit.toBool (d := d) r.head then whileIterM step n r.tail else pure r.tail

namespace NFProg

/-- The denotation of `NFProg` in a monad, at a call environment and a fuel. -/
def denoteM [DialectDenoteM d M] (E : CallEnvM d M) (fuel : Nat) :
    {Γ : Ctxt d} → {ts : List d.Ty} → NFProg d Γ ts → Valuation Γ → M (Valuation ts)
  | _, _, .ret vs, V => pure (Expr.lookupArgs vs V)
  | _, _, .var e k, V => e.denoteM V >>= fun x => k.denoteM E fuel (V.extend x)
  | _, _, .forLoop count inits body k, V =>
      (List.range (HasWord64.toNat (d := d) (count.lookup V))).foldlM
          (fun acc i => body.denoteM E fuel (hvAppend acc (.cons (HasWord64.ofNat (d := d) i) V)))
          (Expr.lookupArgs inits V) >>= fun acc =>
        k.denoteM E fuel (hvAppend acc V)
  | _, _, .ifThenElse cond thn els k, V =>
      (if HasBoolBit.toBool (d := d) (cond.lookup V) then thn.denoteM E fuel V
        else els.denoteM E fuel V) >>= fun r =>
        k.denoteM E fuel (hvAppend r V)
  | _, _, .whileLoop inits body k, V =>
      whileIterM (fun acc => body.denoteM E fuel (hvAppend acc V)) fuel (Expr.lookupArgs inits V)
        >>= fun acc => k.denoteM E fuel (hvAppend acc V)
  | _, _, .call (as := as) (rs := rs) f args k, V =>
      E.call f as rs (Expr.lookupArgs args V) >>= fun r => k.denoteM E fuel (hvAppend r V)

variable [DialectDenoteM d M] (E : CallEnvM d M) (fuel : Nat)

/-- A return denotes its looked-up variables. -/
theorem denoteM_ret {Γ : Ctxt d} {ts : List d.Ty} (vs : HVector (fun t => Var Γ t) ts)
    (V : Valuation Γ) :
    (NFProg.ret (d := d) vs).denoteM E fuel V = pure (Expr.lookupArgs vs V) := rfl

/-- A let-binding denotes its continuation at the extended valuation. -/
theorem denoteM_var {Γ : Ctxt d} {t : d.Ty} {ts : List d.Ty} (e : Expr d Γ t)
    (k : NFProg d (t :: Γ) ts) (V : Valuation Γ) :
    (NFProg.var e k).denoteM E fuel V = e.denoteM V >>= fun x => k.denoteM E fuel (V.extend x) :=
  rfl

/-- A counted loop denotes the `List.range` monadic fold of its body, then its continuation. -/
theorem denoteM_forLoop {Γ : Ctxt d} {cs ts : List d.Ty}
    (count : Var Γ (HasWord64.word (d := d))) (inits : HVector (fun t => Var Γ t) cs)
    (body : NFProg d (cs ++ HasWord64.word (d := d) :: Γ) cs) (k : NFProg d (cs ++ Γ) ts)
    (V : Valuation Γ) :
    (NFProg.forLoop count inits body k).denoteM E fuel V =
      (List.range (HasWord64.toNat (d := d) (count.lookup V))).foldlM
          (fun acc i => body.denoteM E fuel (hvAppend acc (.cons (HasWord64.ofNat (d := d) i) V)))
          (Expr.lookupArgs inits V) >>= fun acc =>
        k.denoteM E fuel (hvAppend acc V) := rfl

/-- A branch denotes the arm its bit selects, then its continuation at the results. -/
theorem denoteM_ifThenElse {Γ : Ctxt d} {rs ts : List d.Ty}
    (cond : Var Γ (HasBitType.bit (d := d))) (thn els : NFProg d Γ rs)
    (k : NFProg d (rs ++ Γ) ts) (V : Valuation Γ) :
    (NFProg.ifThenElse cond thn els k).denoteM E fuel V =
      (if HasBoolBit.toBool (d := d) (cond.lookup V) then thn.denoteM E fuel V
        else els.denoteM E fuel V) >>= fun r => k.denoteM E fuel (hvAppend r V) := rfl

/-- An exit-flag loop denotes the fuel-bounded iteration of its body, then its continuation. -/
theorem denoteM_whileLoop {Γ : Ctxt d} {cs ts : List d.Ty}
    (inits : HVector (fun t => Var Γ t) cs)
    (body : NFProg d (cs ++ Γ) (HasBitType.bit (d := d) :: cs)) (k : NFProg d (cs ++ Γ) ts)
    (V : Valuation Γ) :
    (NFProg.whileLoop inits body k).denoteM E fuel V =
      whileIterM (fun acc => body.denoteM E fuel (hvAppend acc V)) fuel (Expr.lookupArgs inits V)
        >>= fun acc => k.denoteM E fuel (hvAppend acc V) := rfl

/-- A call denotes the callee of the environment at the looked-up arguments, then its
continuation at the results. -/
theorem denoteM_call {Γ : Ctxt d} {as rs ts : List d.Ty} (f : String)
    (args : HVector (fun t => Var Γ t) as) (k : NFProg d (rs ++ Γ) ts) (V : Valuation Γ) :
    (NFProg.call f args k).denoteM E fuel V =
      E.call f as rs (Expr.lookupArgs args V) >>= fun r => k.denoteM E fuel (hvAppend r V) :=
  rfl

end NFProg

omit [DialectSignature d] [HasWord64 d] in
/-- At `Option` the monadic loop iteration is `NFProg.whileIter`. -/
theorem whileIterM_option {cs : List d.Ty}
    (step : Valuation cs → Option (Valuation (HasBitType.bit (d := d) :: cs))) (n : Nat)
    (acc : Valuation cs) : whileIterM (M := Option) step n acc = NFProg.whileIter step n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp [whileIterM, NFProg.whileIter, ih]

/-- At `Option` the monadic denotation is `NFProg.denoteAt`. -/
theorem NFProg.denoteM_option [DialectDenoteM d Option] (E : CallEnv d) (fuel : Nat)
    {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts) (V : Valuation Γ) :
    p.denoteM (M := Option) ⟨E.call⟩ fuel V = p.denoteAt E fuel V := by
  induction p with
  | ret vs => rfl
  | var e k ih =>
    simp only [NFProg.denoteM, NFProg.denoteAt, NFProg.denote] at ih ⊢
    grind
  | forLoop count inits body k ihb ihk =>
    simp only [NFProg.denoteM, NFProg.denoteAt, NFProg.denote] at ihb ihk ⊢
    grind
  | ifThenElse cond thn els k iht ihe ihk =>
    simp only [NFProg.denoteM, NFProg.denoteAt, NFProg.denote] at iht ihe ihk ⊢
    grind
  | whileLoop inits body k ihb ihk =>
    simp only [NFProg.denoteM, NFProg.denoteAt, NFProg.denote, whileIterM_option] at ihb ihk ⊢
    grind
  | call f args k ih =>
    simp only [NFProg.denoteM, NFProg.denoteAt, NFProg.denote] at ih ⊢
    grind

end NFProgM

end CatCrypt.Crypto.SecureCompilation.VIR
