/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat

/-!
# The carry-chain pass with liveness instructions

`placeChain keep code` is the output of `FlagChain.flagChain keep code` with one nonempty
segment per instruction of the code: a removed carry-out binding becomes a liveness instruction
`LIVEPIN`, which the allocation removes. The liveness instructions name the registers that the
local renaming keeps (`keptB`) and that the segment of the pass does not name.

## Main definitions

* `keptB`: the names that are no block-local body register.
* `placeSeg`, `placeSegs`, `placeChain`: the segment of an instruction, the segments and the
  output.
* `placeMap`: the position map of the output.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPins

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat

/-! ## 1. The pass -/

/-- The name `n` is read after the code, is no body register, or is read before it is written
    in some block of the code. The local renaming keeps such a name. -/
def keptB (keep : List String) (code : List LinstrRM) : String → Bool :=
  let ex := exposedNames code
  let cx := callExposedNames code
  fun n => (regIdx? n).isNone || keep.contains n || ex.contains n || cx.contains n

/-- The operand is no register of a name outside `kept`. -/
def keptOp (kept : String → Bool) : LOperand → Bool
  | .reg r => kept r
  | _ => true

/-- The liveness instruction with the destinations `ds` and the sources `ss`. -/
def chainPin (ds ss : List LOperand) : LinstrRM := (.Lopn ds "LIVEPIN" ss, .reg none)

/-- The segment of the instruction `i` with the segment `s` in the output of `flagChain`. In
    place of a removed instruction it is a liveness instruction on its kept operands. Before the
    two-address form of a carry add it has a liveness instruction that reads the carry-in, when
    the carry-in is kept. -/
def placeSeg (kept : String → Bool) (i : LinstrRM) (s : List LinstrRM) : List LinstrRM :=
  match s with
  | [] =>
      match i.1 with
      | .Lopn ds _ ss => [chainPin (ds.filter (keptOp kept)) (ss.filter (keptOp kept))]
      | _ => [i]
  | [(.Lopn _ _ [_, _, _], _)] => s
  | s =>
      match i.1 with
      | .Lopn _ o [_, _, .reg c] =>
          if o = "ADCX:64" ∧ kept c = true then chainPin [] [.reg c] :: s else s
      | _ => s

/-- The segments of `placeChain`, one per instruction of the code. -/
def placeSegs (keep : List String) (code : List LinstrRM) : List (List LinstrRM) :=
  List.zipWith (placeSeg (keptB keep code)) code (flagChainSegs keep code)

/-- **The carry chains of a code in the carry flag, with one nonempty segment per
    instruction.** -/
def placeChain (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  (placeSegs keep code).flatten

/-- The position map of `placeChain`: the position in the code of each output position, and the
    end of the code at the end. -/
def placeMap (keep : List String) (code : List LinstrRM) (x : Nat) : Nat :=
  (segPos (placeSegs keep code)).getD x code.length

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPins
