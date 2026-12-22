/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPins
public import Std.Data.HashSet.Basic

/-!
# The carry chains whose operands have a known width

The value validation of the gate compares a carry add on registers with a two-source add in the
carry flag. The flag form reads its sources at width 64, so the two agree only when the reference
fixes that width. A word loaded from memory has the width 64 in the reference only when some
instruction reads it at that width, as a high product does. `chainKeep` adds the carry names of
every add with a source of unknown width to the names that `FlagChainPins.placeChain` keeps, and
`placeChain` leaves a chain with a kept carry unchanged.

## Main definitions

* `widthKnown`: the names whose width 64 the code fixes.
* `chainKeep`: the kept names together with the carry names of the adds outside `widthKnown`.

## Main results

* `mem_chainKeep`: `chainKeep` contains the given names.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainKeep

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem

/-- The register names among the operands `os`. -/
def regNames (os : List LOperand) : List String :=
  os.filterMap fun o => match o with
    | .reg r => some r
    | _ => none

/-- The names that a high product of `code` reads at width 64. -/
def readWide (code : List LinstrRM) : Std.HashSet String :=
  code.foldl (fun K i => match i.1 with
    | .Lopn _ "MULXHI:64" ss => K.insertMany (regNames ss)
    | _ => K) ∅

/-- Whether the instruction writes words of width 64 when the names `K` have width 64: a high
    product, a move of an immediate, or an operation other than a load whose first source is in
    `K`. -/
def writesWide (K : Std.HashSet String) : LinstrR → Bool
  | .Lopn _ m ss =>
      m == "MULXHI:64" || match ss with
        | .imm _ :: _ => m == "MOV:64"
        | .reg a :: _ => !m.startsWith "LOAD" && K.contains a
        | _ => false
  | _ => false

/-- The names whose width 64 the code fixes. -/
def widthKnown (code : List LinstrRM) : Std.HashSet String :=
  code.foldl (fun K i =>
    if writesWide K i.1 then
      match i.1 with
      | .Lopn ds _ _ => K.insertMany (regNames ds)
      | _ => K
    else K) (readWide code)

/-- The carry names of an add on registers with a source outside `K`: the carry-in, and the
    carry-out of the carry binding. -/
def openCarries (K : Std.HashSet String) : LinstrR → List String
  | .Lopn [.reg d] m [.reg a, .reg b, .reg c] =>
      if K.contains a && K.contains b then []
      else if m == "ADCXHI:64" then [d, c]
      else if m == "ADCX:64" then [c]
      else []
  | _ => []

/-- The names `keep` and the carry names of the adds with a source of unknown width. -/
def chainKeep (keep : List String) (code : List LinstrRM) : List String :=
  let K := widthKnown code
  keep ++ code.flatMap fun i => openCarries K i.1

/-- `chainKeep` contains the given names. -/
theorem mem_chainKeep {keep : List String} {code : List LinstrRM} {n : String} (h : n ∈ keep) :
    n ∈ chainKeep keep code :=
  List.mem_append_left _ h

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainKeep
