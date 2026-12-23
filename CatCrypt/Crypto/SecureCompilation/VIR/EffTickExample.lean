/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.NFProgMapRefines

/-!
# A lowering between two stateful dialects, as a refinement square

A source dialect with one operation `tick` (read the counter, increment it, return the value read)
is lowered to a target dialect with two operations `get` (read the counter) and `setSucc`
(store the successor of the argument and return it unchanged). Both run in `StateT Nat Option`.
The lowering of `tick` is the block `get; setSucc; ret`; the types and contexts are mapped by the
identity. The block leaf of `NFProg.map?_refines` is the equation of the two runs together with
`Refines.refl`; the call leaf and the out-of-fuel leaf are failure against failure.

## Main definitions

* `TickTy`: the types of both dialects, a word (the counter) and a bit.
* `tickLowering`: the partial block lowering of the two dialects.
* `twoTick`: the program that ticks twice and returns the first value.

## Main results

* `instFuelOutStateT`: the out-of-fuel computation of `StateT σ m` is that of `m`.
* `twoTick_lowers`: `NFProg.map?` lowers `twoTick`.
* `tick_block`, `tick_call`, `tick_out`: the block, call and out-of-fuel leaves.
* `twoTick_map_refines`: every lowered program refines `twoTick` at the graph of the transport.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.VIR.EffTickExample

open Ctxt (Var Valuation)
open BlockLoweringExtend (transArgs)
open EffRefines (graphRel)
open RefinementWP Std.WP Lean.Order

/-- The out-of-fuel computation of `StateT σ m` is that of `m`. -/
instance instFuelOutStateT {σ : Type} {m : Type → Type} [FuelOut m] : FuelOut (StateT σ m) where
  out := fun _ => FuelOut.out

/-- The types of the two dialects: a counter word and a bit. -/
inductive TickTy where
  /-- The counter word. -/
  | word
  /-- A bit. -/
  | bit

/-- The words denote natural numbers and the bits booleans. -/
instance : TyDenote TickTy where
  denote
    | .word => Nat
    | .bit => Bool

/-- The operation of the source dialect. -/
inductive SrcOp where
  /-- Read the counter, increment it, return the value read. -/
  | tick

/-- The operations of the target dialect. -/
inductive TgtOp where
  /-- Read the counter. -/
  | get
  /-- Store the successor of the argument and return the argument. -/
  | setSucc

/-- The source dialect. -/
abbrev srcD : Dialect.{0, 0} := ⟨SrcOp, TickTy⟩

/-- The target dialect. -/
abbrev tgtD : Dialect.{0, 0} := ⟨TgtOp, TickTy⟩

instance : DialectSignature srcD where
  sig _ := []
  ret _ := TickTy.word

instance : DialectSignature tgtD where
  sig
    | .get => []
    | .setSucc => [TickTy.word]
  ret _ := TickTy.word

instance : HasWord64 srcD where
  word := TickTy.word
  toNat n := n
  ofNat n := n

instance : HasWord64 tgtD where
  word := TickTy.word
  toNat n := n
  ofNat n := n

instance : HasBoolBit srcD where
  bit := TickTy.bit
  toBool b := b

instance : HasBoolBit tgtD where
  bit := TickTy.bit
  toBool b := b

/-- `tick` reads the counter, increments it and returns the value read. -/
instance : DialectDenoteM srcD (StateT Nat Option) where
  denoteM
    | .tick, _ => do
        let n ← get
        set (n + 1)
        pure n

/-- `get` reads the counter; `setSucc` stores the successor of its argument and returns it. -/
instance : DialectDenoteM tgtD (StateT Nat Option) where
  denoteM
    | .get, _ => get
    | .setSucc, args => do
        let n : Nat := args.head
        set (n + 1)
        pure n

/-- The block of `tick`: read the counter, store its successor, return the value read. -/
def tickBlock (Γ : Ctxt tgtD) : Com tgtD Γ TickTy.word :=
  .var ⟨.get, rfl, .nil⟩ (.var ⟨.setSucc, rfl, .cons .here .nil⟩ (.ret .here))

/-- A variable of the source context as a variable of the target context. -/
def castVar : {Γ : Ctxt srcD} → {t : TickTy} → Var Γ t → Var (d := tgtD) Γ t
  | _, _, .here => .here
  | _, _, .there v => .there (castVar v)

/-- The partial block lowering of `srcD` into `tgtD`: identity on types and contexts, `tick` to
    its block. -/
def tickLowering : PartialBlockLowering srcD tgtD where
  mapTy := fun t => t
  mapCtx := fun Γ => Γ
  mapCtx_cons := fun _ _ => rfl
  mapVar := castVar
  lowerExprBlock? := fun {Γ t} e =>
    match e with
    | ⟨.tick, h, _⟩ => some (by
        have h' : TickTy.word = t := h
        subst h'
        exact tickBlock Γ)

/-- The value transport is the identity. -/
def tickTransTy : tickLowering.TransTy := fun {_} x => x

/-- The valuation transport is the identity. -/
def tickMapVal : tickLowering.MapVal := fun {_} V => V

/-- The program that ticks twice and returns the first value. -/
def twoTick : NFProg srcD [] [TickTy.word] :=
  .var ⟨.tick, rfl, .nil⟩ (.var ⟨.tick, rfl, .nil⟩ (.ret (.cons (.there .here) .nil)))

/-- The trip-counter and bit types are preserved. -/
theorem tickRegionTypes : tickLowering.RegionTypes := ⟨rfl, rfl⟩

/-- The identity transport commutes with the readings of the counter and the bit. -/
theorem tickRegionTransports : tickLowering.RegionTransports tickRegionTypes tickTransTy :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The variable transport reads the same value. -/
theorem tickVarTransports : tickLowering.VarTransports tickTransTy tickMapVal := by
  intro Γ t v V
  induction v with
  | here => cases V; rfl
  | there v ih => cases V; exact ih _

/-- The valuation transport commutes with the extension. -/
theorem tickMapValExtends : tickLowering.MapValExtends tickTransTy tickMapVal :=
  fun _ _ => rfl

/-- The lowering accepts `twoTick`. -/
theorem twoTick_lowers :
    ∃ q, NFProg.map? tickLowering tickRegionTypes twoTick (fun v => v) = some q :=
  ⟨_, rfl⟩

/-- The block leaf: the lowered block and `tick` run alike in `StateT Nat Option`. -/
theorem tick_block {Γ : Ctxt srcD} {t : TickTy} (e : Expr srcD Γ t) (blk)
    (hb : tickLowering.lowerExprBlock? e = some blk) (V : Valuation Γ) :
    Refines top (Concretization.id (APred := Nat → Prop)) (fun e => e)
      (blk.denoteM (M := StateT Nat Option) (tickMapVal V))
      (e.denoteM (M := StateT Nat Option) V) (graphRel (tickTransTy (t := t))) := by
  obtain ⟨op, h, args⟩ := e
  cases op
  obtain rfl : t = TickTy.word := h.symm
  obtain rfl := Option.some.inj hb
  cases args
  exact Refines.refl _ _

/-- The call leaf: every callee fails. -/
theorem tick_call (f : String) (as rs : List TickTy) (x : Valuation (d := srcD) as) :
    Refines top (Concretization.id (APred := Nat → Prop)) (fun e => e)
      ((⟨fun _ _ _ _ => fun _ => none⟩ : CallEnvM tgtD (StateT Nat Option)).call f
        (as.map tickLowering.mapTy) (rs.map tickLowering.mapTy)
        (transArgs tickLowering.mapTy tickTransTy x))
      ((⟨fun _ _ _ _ => fun _ => none⟩ : CallEnvM srcD (StateT Nat Option)).call f as rs x)
      (graphRel (transArgs tickLowering.mapTy tickTransTy)) := by
  refine refines_top_iff.mpr fun Qa Ea => ?_
  intro s hs
  refine (StateT.wp_apply_eq _ _ _ _).mpr ?_
  have hs' := (StateT.wp_apply_eq _ _ _ _).mp hs
  change wp (none : Option _) _ _ at hs' ⊢
  rw [Option.wp_apply_eq] at hs' ⊢
  exact hs'

/-- The out-of-fuel leaf: both fail. -/
theorem tick_out {α α' : Type} (Q : α → α' → Nat → Prop) :
    Refines top (Concretization.id (APred := Nat → Prop)) (fun e => e)
      (FuelOut.out : StateT Nat Option α) (FuelOut.out : StateT Nat Option α') Q := by
  refine refines_top_iff.mpr fun Qa Ea => ?_
  intro s hs
  refine (StateT.wp_apply_eq _ _ _ _).mpr ?_
  have hs' := (StateT.wp_apply_eq _ _ _ _).mp hs
  change wp (none : Option _) _ _ at hs' ⊢
  rw [Option.wp_apply_eq] at hs' ⊢
  exact hs'

/-- **The lowered two-tick program refines the source program.** Every program that `map?`
    returns for `twoTick` refines it in `StateT Nat Option`, at every fuel and every initial
    valuation, at the graph of the transport of result tuples. -/
theorem twoTick_map_refines (fuel : Nat) (V : Valuation (d := srcD) [])
    (q : NFProg tgtD [] ([TickTy.word].map tickLowering.mapTy))
    (hq : NFProg.map? tickLowering tickRegionTypes twoTick (fun v => v) = some q) :
    Refines top (Concretization.id (APred := Nat → Prop)) (fun e => e)
      (q.denoteM (⟨fun _ _ _ _ => fun _ => none⟩ : CallEnvM tgtD (StateT Nat Option)) fuel
        (tickMapVal V))
      (twoTick.denoteM (⟨fun _ _ _ _ => fun _ => none⟩ : CallEnvM srcD (StateT Nat Option)) fuel V)
      (graphRel (transArgs tickLowering.mapTy tickTransTy)) :=
  NFProg.map?_refines Concretization.id (fun e => e) tickLowering tickTransTy tickMapVal
    tickRegionTypes tickVarTransports (fun e blk hb V => tick_block e blk hb V)
    tickMapValExtends tickRegionTransports _ _ tick_call tick_out fuel twoTick (fun v => v) V
    (tickMapVal V) (NFProg.renRel_id _) q hq

end CatCrypt.Crypto.SecureCompilation.VIR.EffTickExample
