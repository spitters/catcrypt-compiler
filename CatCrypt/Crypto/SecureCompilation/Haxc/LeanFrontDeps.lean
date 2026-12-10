/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import Lean
public meta import CatCrypt.Hax.ReifyField
public import CatCrypt.Hax.ReifyField

/-!
# The Lean front on functions over a class of primitives

A haxpipeT extraction states the operations a crate calls and does not define as the fields
of a class `C (Self : Type)`, and an extracted function calls such an operation `m` as the
projection `C.m (Self := D) inst x₁ … xₖ` at an instance binder `[C D]`. `reifyDeps% n f` is
`reifyField% n f` on the body of `f` with each such call read as the call `.app "m" [x₁, …, xₖ]`
named by the method, and with each read `Hax.index a i` and write `Hax.array_update a i v` of
an array of integers read as the runtime calls `index` and `array_update`.

The reading is the one of `reifyField%`: before the body is reified, every class-method
projection applied to its class parameters and its instance is replaced by a local operation
named by the method (`replaceMethods`), and every read and write of an `Array Int` by a local
operation named `index` or `array_update` (`replaceIntArrOps`); the reifier reads a local
operation as a call of its name. No theorem covers the reading; each literal is validated by
`ascend_reified`, at a function over an instance of the class, under a table that answers each
method name.

## Main definitions

* `reifyDeps%` — the reifier on functions over a class of primitives.
* `classMethod?`, `replaceMethods` — a class-method call, and its replacement by a local
  operation.
* `intArrOp?`, `replaceIntArrOps` — a read or write of an array of integers, and its
  replacement by a local operation.
* `PairOps`, `mixPickLean`, `mixPickImp` — a class of two operations, a function over it that
  also reads and writes an integer array, and its literal.
* `pairBi`, `mixFlipLean`, `mixFlipImp` — the table of the two methods at an instance, a
  function of the two method calls, and its literal.

## Main results

* `mixPickImp_eq` — the literal of `mixPickLean`, stated in full.
* `mixFlip_fnCorres` — the literal of `mixFlipLean` denotes it at every instance of `PairOps`
  under the table of the two methods.
-/

@[expose] public section

set_option autoImplicit false

meta section

open Lean Meta Elab Term
open CatCrypt.Hax

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontDeps

/-- A call of a method of a class at an instance binder: the application of the projection
    function `c` of a class to its class parameters, an instance that is a free variable (an
    instance binder of the function read) and further arguments. The result is the projection
    function, the projection applied to the class parameters and the instance, and the further
    arguments. A projection at a closed instance, such as `OfNat.ofNat` of a numeral, is not a
    method call. -/
def classMethod? (e : Expr) : MetaM (Option (Name × Expr × Array Expr)) := do
  let .const c _ := e.getAppFn | return none
  let some info ← getProjectionFnInfo? c | return none
  unless info.fromClass do return none
  let args := e.getAppArgs
  let k := info.numParams + 1
  unless k ≤ args.size do return none
  unless (← instantiateMVars args[info.numParams]!).isFVar do return none
  return some (c, mkAppN e.getAppFn (args.extract 0 k), args.extract k args.size)

/-- The method calls of `e`, without repetition: the projection function and its application
    to the class parameters and the instance. -/
def collectMethods (e : Expr) : MetaM (Array (Name × Expr)) := do
  let r ← IO.mkRef (#[] : Array (Name × Expr))
  discard <| Meta.transform e (pre := fun t => do
    if let some (c, pre, _) ← classMethod? t then
      unless (← r.get).any (fun (_, p) => p == pre) do
        r.modify (·.push (c, pre))
    return .continue)
  r.get

/-- The call name of a method: the last component of its projection function. -/
def methodName (c : Name) : String :=
  match c with
  | .str _ s => s
  | _ => toString c

/-- Run `k` with one local operation per method call of `ms`, named by the method and of the
    type of the projection at the class parameters and the instance; `k` receives the free
    variable, the applied projection it replaces and the method name of each. -/
partial def withMethods {α : Type} (ms : List (Name × Expr))
    (k : List (Expr × Expr × String) → MetaM α) : MetaM α :=
  match ms with
  | [] => k []
  | (c, pre) :: rest => do
    let s := methodName c
    withLocalDeclD (Name.mkSimple s) (← inferType pre) fun x =>
      withMethods rest fun xs => k ((x, pre, s) :: xs)

/-- The body `e` with every method call of `ms` replaced by its local operation applied to the
    further arguments. -/
def replaceMethods (ms : List (Expr × Expr × String)) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if let some (_, pre, args) ← classMethod? t then
      if let some (x, _) := ms.find? (fun (_, p, _) => p == pre) then
        return .visit (mkAppN x args)
    return .continue)

/-- An application `Hax.index a i` (`false`) or `Hax.array_update a i v` (`true`) at the
    element type `Int`: whether it is an update, and the operands. -/
def intArrOp? (e : Expr) : MetaM (Option (Bool × Array Expr)) := do
  if e.isAppOfArity ``Hax.index 4 then
    if (← whnfR (e.getArg! 0)).isConstOf ``Int then
      return some (false, #[e.getArg! 2, e.getArg! 3])
  if e.isAppOfArity ``Hax.array_update 4 then
    if (← whnfR (e.getArg! 0)).isConstOf ``Int then
      return some (true, #[e.getArg! 1, e.getArg! 2, e.getArg! 3])
  return none

/-- The kinds of the integer array operations of `e`, without repetition: `false` for a read,
    `true` for a write. -/
def collectIntArrOps (e : Expr) : MetaM (Array Bool) := do
  let r ← IO.mkRef (#[] : Array Bool)
  discard <| Meta.transform e (pre := fun t => do
    if let some (u, _) ← intArrOp? t then
      unless (← r.get).contains u do r.modify (·.push u)
    return .continue)
  r.get

/-- Run `k` with one local operation per kind of `us`, of type `Array Int → Int → Int` for a
    read and `Array Int → Int → Int → Array Int` for a write. -/
partial def withIntArrOps {α : Type} (us : List Bool) (k : List (Expr × Bool) → MetaM α) :
    MetaM α :=
  match us with
  | [] => k []
  | u :: rest => do
    let int := Lean.mkConst ``Int
    let aty ← mkAppM ``Array #[int]
    let fty ← if u then do mkArrow aty (← mkArrow int (← mkArrow int aty))
      else do mkArrow aty (← mkArrow int int)
    withLocalDeclD (Name.mkSimple (CatCrypt.Hax.ReifyField.arrHead u)) fty fun x =>
      withIntArrOps rest fun xs => k ((x, u) :: xs)

/-- The body `e` with every integer array operation replaced by its local operation. -/
def replaceIntArrOps (ops : List (Expr × Bool)) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if let some (u, args) ← intArrOp? t then
      if let some (x, _) := ops.find? (fun (_, u') => u' == u) then
        return .visit (mkAppN x args)
    return .continue)

/-- The literal of the definition `c` over its last `n` explicit parameters, as
    `ReifyField.reifyFieldConst`, with the method calls of a class read as calls of the method
    names and the reads and writes of integer arrays as calls of `index` and `array_update`. -/
def reifyDepsConst (c : Name) (n : Nat) (us : Array Name) : MetaM Expr := do
  let info ← getConstInfo c
  let some v := info.value? | throwError "reifyDeps: {c} has no body"
  lambdaTelescope v fun xs body => do
    let mut rest : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      if d.binderInfo.isInstImplicit then continue
      if (← whnfR d.type).isSort then continue
      rest := rest.push x
    unless n ≤ rest.size do
      throwError "reifyDeps: {c} has {rest.size} parameters, fewer than {n}"
    let nOps := rest.size - n
    let mut ctx : CatCrypt.Hax.ReifyImp.Ctx := {}
    let mut used : List String := []
    for x in rest, i in [0:rest.size] do
      let s := CatCrypt.Hax.ReifyImp.freshName used
        (CatCrypt.Hax.ReifyImp.nameStr (← x.fvarId!.getUserName))
      used := s :: used
      if i < nOps then
        ctx := { ctx with ops := ctx.ops.insert x.fvarId! s }
      else
        ctx := { ctx with vars := ctx.vars.insert x.fvarId! s }
    let body := CatCrypt.Hax.ReifyField.reduceProjs
      (← CatCrypt.Hax.ReifyField.unfoldListed us body)
    let ms ← collectMethods body
    withMethods ms.toList fun mops => do
      let body ← replaceMethods mops body
      let ius ← collectIntArrOps body
      withIntArrOps ius.toList fun iops => do
        let body ← replaceIntArrOps iops body
        let mut ctx := ctx
        for (x, _, s) in mops do
          ctx := { ctx with ops := ctx.ops.insert x.fvarId! s }
        for (x, u) in iops do
          ctx := { ctx with ops := ctx.ops.insert x.fvarId! (CatCrypt.Hax.ReifyField.arrHead u) }
        (CatCrypt.Hax.ReifyField.reifyL ctx body).run' (used ++ mops.map (·.2.2))

/-- `reifyDeps% n f unfolding c₁ … cₖ` is the `ImpExpr` literal of the body of `f` over its
    last `n` explicit parameters, as `reifyField%`, with the constants `cᵢ` unfolded, each call
    `C.m (Self := D) inst x₁ … xₖ` of a method `m` of a class `C` read as the call
    `.app "m" [x₁, …, xₖ]`, and `Hax.index`, `Hax.array_update` on `Array Int` read as the
    calls `index` and `array_update`. Without `n`, every explicit binder is a parameter. -/
syntax (name := reifyDepsStx) "reifyDeps% " (num)? ident (" unfolding " ident+)? : term

/-- The elaborator of `reifyDeps%`. -/
@[term_elab reifyDepsStx]
def elabReifyDeps : TermElab := fun stx _ => do
  match stx with
  | `(reifyDeps% $[$n?]? $f:ident $[unfolding $us*]?) =>
    let c ← realizeGlobalConstNoOverloadWithInfo f
    let us ← match us with
      | some us => us.mapM fun u => realizeGlobalConstNoOverloadWithInfo u
      | none => pure #[]
    let n ← match n? with
      | some n => pure n.getNat
      | none => do
        let v := (← getConstInfo c).value?.getD (mkConst ``Unit)
        lambdaTelescope v fun xs _ => do
          let ys ← xs.filterM fun x => do
            let d ← x.fvarId!.getDecl
            return !d.binderInfo.isInstImplicit && !(← whnfR d.type).isSort
          return ys.size
    reifyDepsConst c n us
  | _ => throwUnsupportedSyntax

end CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontDeps

end

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontDeps

open _root_.Hax _root_.Hax.Ascent

/-! ## A test: a function over a class of two operations -/

/-- A class of two operations on integer arrays, in the form of a haxpipeT `Deps` class. -/
class PairOps (Self : Type) where
  /-- An operation on two arrays. -/
  mix (a b : Array Int) : Array Int
  /-- An operation on an array. -/
  flip (a : Array Int) : Array Int

/-- The element at `0` of `flip (mix a b)` written at position `1` of `a`. -/
def mixPickLean {D : Type} [PairOps D] (a b : Array Int) : Array Int :=
  let c := PairOps.flip (Self := D) (PairOps.mix (Self := D) a b)
  Hax.array_update a 1 (Hax.index c 0)

/-- The literal of `mixPickLean`. -/
def mixPickImp : ImpExpr := reifyDeps% mixPickLean

/-- The literal of `mixPickLean`, in full: the method calls are calls of `mix` and `flip`, the
    array operations calls of `index` and `array_update` (a test of the reading, checked by
    `rfl`). -/
theorem mixPickImp_eq : mixPickImp =
    .letBind "t" (.app "mix" [.var "a", .var "b"])
      (.letBind "c" (.app "flip" [.var "t"])
        (.letBind "t_1" (.lit (.int 1))
          (.letBind "t_2" (.lit (.int 0))
            (.letBind "t_3" (.app "index" [.var "c", .var "t_2"])
              (.letBind "t_4" (.app "array_update" [.var "a", .var "t_1", .var "t_3"])
                (.var "t_4")))))) :=
  rfl

/-- The table of the two methods of `PairOps` at an instance, over the runtime table. -/
noncomputable def pairBi (D : Type) [PairOps D] : Builtins :=
  Table.toBuiltins [("mix", leaf2 (PairOps.mix (Self := D))),
    ("flip", leaf1 (PairOps.flip (Self := D)))]

/-- The leaf of `mix` in `pairBi`. -/
theorem pairBi_mix (D : Type) [PairOps D] (a b : Array Int) :
    pairBi D "mix" [enc a, enc b] = some (enc (PairOps.mix (Self := D) a b)) := by
  rw [pairBi, Table.toBuiltins_of_lookup rfl, leaf2_apply]

/-- The leaf of `flip` in `pairBi`. -/
theorem pairBi_flip (D : Type) [PairOps D] (a : Array Int) :
    pairBi D "flip" [enc a] = some (enc (PairOps.flip (Self := D) a)) := by
  rw [pairBi, Table.toBuiltins_of_lookup rfl, leaf1_apply]

/-- The literal of the method calls alone. -/
def mixFlipLean {D : Type} [PairOps D] (a b : Array Int) : Array Int :=
  PairOps.flip (Self := D) (PairOps.mix (Self := D) a b)

/-- The literal of `mixFlipLean`. -/
def mixFlipImp : ImpExpr := reifyDeps% mixFlipLean

/-- **The literal of `mixFlipLean` is validated** at every instance of `PairOps`, under the
    table of its methods. -/
theorem mixFlip_fnCorres (D : Type) [PairOps D] :
    FnCorres (pairBi D) mixFlipImp (A := Array Int × Array Int × Unit)
      (fun a => bindParams [("a", enc a.1), ("b", enc a.2.1)]) (fun _ => True)
      (fun a => mixFlipLean (D := D) a.1 a.2.1) := by
  ascend_reified (mixFlipLean (D := D)) using [pairBi_mix, pairBi_flip]

end CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontDeps
