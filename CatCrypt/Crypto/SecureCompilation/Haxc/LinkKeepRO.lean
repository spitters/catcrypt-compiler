/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep

/-!
# The read-only check of a linked calling body

`RegionArrKeep.roKeepB` and `RegionArrKeep.regionROB` check the read-only regions of a
call-free body. `RegionArrKeep.noArrWriteB` inspects the stores `STOREIDX`, `ZEROARR` and
`STOREIMM` only, and a call of an out kernel writes its array result to the destination array
of the call. This module states the check of a calling body: on the image `callImg` of the
printed body, no store writes the array of a read-only region, and no call with an array result
has that array as destination.

## Main results

* `callOutFreeB`, `callOutFreeB_spec`: no call of a body with an array result writes it to a
  given array.
* `roKeepCB`: the read-only check of the image of a calling body at a slot map.
* `regionROTB`: `RegionArrKeep.regionROB` on a program whose export has no call, and
  `roKeepCB` at the parts the gate of `regionBack` computes on a program with calls.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (slotOfReg)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen unren)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep (noArrWriteB regionROB)

/-- **The call clause of the read-only check**: no instruction of `B` is a shadow call to a
    symbol `f` with an array result (`ao f` is some length) whose destination is `A`. -/
def callOutFreeB (ao : String → Option Nat) (A : String) (B : List LinstrRM) : Bool :=
  B.all fun i => match LprogIsa.shadowCall? i.1 with
    | some (dst, f, _) => (ao f).isNone || dst != A
    | none => true

/-- A shadow call of a body that passes `callOutFreeB ao A` to a symbol with an array result
    has a destination other than `A`. -/
theorem callOutFreeB_spec {ao : String → Option Nat} {A : String} {B : List LinstrRM}
    (h : callOutFreeB ao A B = true) {i : LinstrRM} (hi : i ∈ B) {dst f : String} {x : _}
    (hc : LprogIsa.shadowCall? i.1 = some (dst, f, x)) {n : Nat} (hn : ao f = some n) :
    dst ≠ A := by
  have h1 := List.all_eq_true.1 h i hi
  simp only [hc, hn, Option.isNone_some, Bool.false_or, bne_iff_ne] at h1
  exact h1

/-- **The read-only check of the image of a calling body**: each array parameter `j` of `σ`
    whose region is not the region of an out result has its register, its renamed name
    `renOf ps (argName j)` names it back (`unren`) and is the slot array of the region's length
    at the slot of its register in the slot map `sl`, no instruction of the image `img` stores
    into that array, and no call of `img` with an array result has it as destination. -/
def roKeepCB (σ : AbiLayout) (nm : String → String) (ps : List (String × String))
    (sl : String → Option (String × Nat)) (ao : String → Option Nat) (img : List LinstrRM) :
    Bool :=
  (List.range σ.args.length).all fun j =>
    match σ.args[j]? with
    | some x =>
        match x.kind with
        | .words n =>
            isResRegion σ (x.reg, n)
              || (sl (slotOfReg (nm x.reg)) == some (renOf ps (argName j), n)
                && abiReg σ (argName j) == some x.reg
                && unren ps (renOf ps (argName j)) == argName j
                && img.all (noArrWriteB (renOf ps (argName j)))
                && callOutFreeB ao (renOf ps (argName j)) img)
        | .scalar => true
    | none => true

/-- **The read-only check of the back half at linked functions**: `regionROB` on a program
    whose export calls no linked function, and on a program with calls `roKeepCB` at the image
    `callImg` of the printed body, at the slot map and the pairs of the parts that the gate of
    `regionBack` computes at the table `regionCallee` finds; `false` when a stage declines. -/
def regionROTB (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData) : Bool :=
  match exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 with
  | some r0 =>
      match regionCallee linked (legalizeRegion p) r0.code with
      | some none => regionROB σ a p
      | some (some T) =>
          match regionLprogC a (legalizeRegion p) (some T) (regionWebsEx σ exportReg) with
          | some (P, cert) =>
              match firstBody (regionPrinted P) with
              | some b =>
                  let r := regionWebsAt (regionWebsEx σ exportReg) (some T) r0
                  let d := regionCoParts σ exportReg b t (calleeCodeT (some T) r.code) r.res
                    cert (some T)
                  let sl := slotRen (FrameSlotMap.slotArrR σ exportReg b) (renOf d.ps)
                  roKeepCB σ exportReg d.ps sl (calleeAOT (some T))
                    (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b)
              | none => false
          | none => false
      | none => false
  | none => false

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO
