/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep

/-!
# The read-only gate of the region back half

`RegionArrKeep.roKeepB` and `RegionArrKeep.regionROB` check the read-only regions of a
call-free body. On a calling body the image `callImg` of the printed body is checked: no store
writes the array of a read-only region, and no call with an array result has that array as
destination. `compileRegionRO` is `compileRegion` refusing a calling program that fails this
check.

## Main definitions

* `LinkKeepRO.callOutFreeB`: no call of a body with an array result writes it to a given array.
* `LinkKeepRO.roKeepCB`: the read-only check of the image of a calling body at a slot map.
* `LinkKeepRO.regionROTB`: `RegionArrKeep.regionROB` on a program whose export has no call,
  and `roKeepCB` at the parts the gate of `regionBack` computes on a program with calls.
* `regionBackRO`: the stages of `regionBack` with the read-only check taken at the parts
  those stages compute, so that each stage runs once.
* `compileRegionRO`: `compileRegion` on a program without `call`, and on a program with a
  `call` only when its widened program passes `regionROTB`.

## Main results

* `regionBackRO_eq`, `compileRegionRO_eq`: the fused back half is `regionBack`, and
  `compileRegionRO` is `compileRegion`, gated by `regionROTB` on a program with a `call`.
* `compileRegionRO_eq_some`: a result of `compileRegionRO` is a result of `regionBack` on the
  widened program, which passes `regionROTB` when it has a `call`.
* `compileRegionRO_of_callFree`: on a program without `call` the gate is `compileRegion`.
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

namespace CatCrypt.Crypto.SecureCompilation.Haxc

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO (regionROTB roKeepCB)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep (regionROB)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode (regionGateExp regionGateOkB)

/-- **The region back half fused with the read-only check**: the stages of `regionBack` on
    `q`, whose gate on the printed body adds the read-only check, which holds when `q` has no
    `call` and otherwise is taken at the export, callee table, allocation certificate and
    printed body those stages compute: `regionROB` without a callee table, and `roKeepCB` at
    the image `callImg` of the printed body at a callee table. The export, the callee table,
    the allocation and the printed program are computed once. -/
def regionBackRO (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (q : NFProg jasminDialect Γ [t]) (linked : List CalleeData) :
    Option (Lprog × List (BitVec 8)) :=
  if regionExportableB (legalizeRegion q) = true then
    match exportR Γ.length a.fname (legalizeRegion q) Γ.length 0 with
    | some r0 =>
        match regionCallee linked (legalizeRegion q) r0.code with
        | some callee =>
            let r := regionWebsAt (regionWebsEx σ exportReg) callee r0
            let g := regionGateExp a callee t r
            match regionLprogC a (legalizeRegion q) callee (regionWebsEx σ exportReg) with
            | some (P, cert) =>
                regionEncode P (fun b =>
                    (q.callFree || match callee with
                      | none => regionROB σ a q
                      | some T =>
                          let d := regionCoParts σ exportReg b t (calleeCodeT (some T) r.code)
                            r.res cert (some T)
                          let sl := slotRen (FrameSlotMap.slotArrR σ exportReg b) (renOf d.ps)
                          roKeepCB σ exportReg d.ps sl (calleeAOT (some T))
                            (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b))
                      && regionGateOkB σ a callee t r
                      && regionCoB σ exportReg b t g.code g.res cert callee a.fname
                      && calleeCtB σ exportReg callee b t g.code g.res cert)
                  callee
            | none => none
        | none => none
    | none => none
  else none

/-- The fused back half is `regionBack` gated by the read-only check `regionROTB` on a
    program with a `call`. -/
theorem regionBackRO_eq (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (q : NFProg jasminDialect Γ [t]) (linked : List CalleeData) :
    regionBackRO σ a q linked =
      if (q.callFree || regionROTB σ a q linked) = true then regionBack σ a q linked
      else none := by
  unfold regionBackRO regionBack regionROTB
  by_cases hE : regionExportableB (legalizeRegion q) = true
  · simp only [hE, ite_true]
    cases h0 : exportR Γ.length a.fname (legalizeRegion q) Γ.length 0 with
    | none => simp
    | some r0 =>
        cases h1 : regionCallee linked (legalizeRegion q) r0.code with
        | none => simp [h1]
        | some callee =>
            cases h2 : regionLprogC a (legalizeRegion q) callee (regionWebsEx σ exportReg) with
            | none => cases callee <;> simp [h1, h2]
            | some Pc =>
                obtain ⟨P, cert⟩ := Pc
                unfold regionEncode
                cases h3 : firstBody (regionPrinted P) with
                | none => cases callee <;> simp [h1, h2, h3]
                | some b =>
                    cases h4 : calleeBytes callee b with
                    | none => cases callee <;> simp [h1, h2, h3, h4]
                    | some bs => cases callee <;> simp [h1, h2, h3, h4] <;> grind
  · simp [hE]

/-- **The region back half with the read-only gate**: `compileRegion` on a program without
    `call`, and on a program with a `call` only when its widened program `narrowPrep p`
    passes the read-only check `regionROTB` at the linked functions; `none` otherwise. The
    stages of `regionBack` and the check run once, in `regionBackRO`. -/
def compileRegionRO (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData := []) :
    Option (Lprog × List (BitVec 8)) :=
  if regionExportableB p = true then
    (VIR.NarrowWords.narrowPrep p).bind fun q => regionBackRO σ a q linked
  else none

/-- **The gated back half as a gate on `compileRegion`**: `compileRegion` when the program
    has no `call` or its widened program passes `regionROTB`, `none` otherwise. -/
theorem compileRegionRO_eq (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData) :
    compileRegionRO σ a p linked =
      if (p.callFree || (VIR.NarrowWords.narrowPrep p).any fun q => regionROTB σ a q linked)
        = true then compileRegion σ a p linked
      else none := by
  unfold compileRegionRO compileRegion
  cases hq : VIR.NarrowWords.narrowPrep p with
  | none => split <;> simp
  | some q =>
      have hc := VIR.NarrowWords.callFree_narrowPrep hq
      by_cases hE : regionExportableB p = true <;> simp [hE, regionBackRO_eq, hc]

/-- On a program without `call` the gated back half is `compileRegion`. -/
theorem compileRegionRO_of_callFree (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} (h : p.callFree = true)
    (linked : List CalleeData) : compileRegionRO σ a p linked = compileRegion σ a p linked := by
  simp [compileRegionRO_eq, h]

/-- A result of the gated back half is a result of `compileRegion`. -/
theorem compileRegion_of_compileRegionRO {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {linked : List CalleeData} {r : Lprog × List (BitVec 8)}
    (h : compileRegionRO σ a p linked = some r) : compileRegion σ a p linked = some r := by
  rw [compileRegionRO_eq] at h
  split at h
  · exact h
  · cases h

/-- **A result of the gated back half**: the program passes `regionExportableB`, its widened
    program `q` is compiled by `regionBack` to the result, and `q` passes the read-only check
    `regionROTB` when it has a `call`. -/
theorem compileRegionRO_eq_some {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData}
    {r : Lprog × List (BitVec 8)} :
    compileRegionRO σ a p linked = some r ↔ regionExportableB p = true ∧
      ∃ q, VIR.NarrowWords.narrowPrep p = some q ∧ regionBack σ a q linked = some r
        ∧ (q.callFree = false → regionROTB σ a q linked = true) := by
  constructor
  · intro h
    have hc := compileRegion_of_compileRegionRO h
    obtain ⟨he, q, hq, hb⟩ := compileRegion_eq_some.mp hc
    refine ⟨he, q, hq, hb, fun hcf => ?_⟩
    rw [compileRegionRO_eq] at h
    split at h
    · rename_i hg
      rw [VIR.NarrowWords.callFree_narrowPrep hq] at hcf
      simpa [hcf, hq] using hg
    · cases h
  · rintro ⟨he, q, hq, hb, hro⟩
    have hc : compileRegion σ a p linked = some r := compileRegion_eq_some.mpr ⟨he, q, hq, hb⟩
    rw [compileRegionRO_eq]
    cases hcf : q.callFree
    · simp [hq, hro hcf, hc]
    · simp [← VIR.NarrowWords.callFree_narrowPrep hq, hcf, hc]

end CatCrypt.Crypto.SecureCompilation.Haxc
