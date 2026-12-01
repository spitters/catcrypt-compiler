/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgSplit

/-!
# No frame-array name in the allocated body with split intervals

The allocation `lfundefPhysAbiOfVirtCert` of a call-free body at the split configuration
`bodySplitOpt` writes no frame-array name (`faB`) when no argument register is one. Its body is
the prologue, the further saves, the argument materialisation and the base reloads of the
expansion with split intervals `physBodySplit`, followed by the epilogue. An instruction of
`physBodySplit` is a move between the register of a piece, an allocated name `physRegName`, and
an operand renamed through the allocation table, or an instruction of the expansion under a
renaming whose images are such operands (`FieldDomComplete.mem_physBodySplit`); none of these
names is a frame-array name.

## Main results

* `physBodySplit_opN`: every instruction of the expansion with split intervals is of `OpN`
  operands.
* `noFa_lfundefPhysAbiOfVirtCert_split`: the call-free physical ABI export with split intervals
  has no frame-array name.
* `noFa_regionAllocFnSplit`: the allocated function `regionAllocFnSplit` of the region route has
  no frame-array name.
* `faB_bodyNamesI_printed_split`: no name of the first printed body of `regionLprogC` at its
  default arguments is a frame-array name.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAllocSplit

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (instrNames opNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter (x86Abi)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted (NoFaI faB_reloadScratch
  faB_reloadScratch2)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete (opsOf opsOf_lopn
  mem_physBodySplit reg_of_mem_bodySplitPieces)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc (OpN opN_reg LN lN_ptrLoad
  noFa_of_opsOf physExpand_opN buildArgPtrMaterialize_opN faB_of_reloadMap)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgEmit (faB_physRegName abiSaveOfExt_faB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysAbiShape (physExpand physExpand_eq)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapAlign
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgSplit (regionAllocFnSplit
  regionLprogC_lp_funcs_split)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgGate
  (firstBody_printedLprog_regionPostFuse)

/-! ## 1. The expansion with split intervals -/

/-- **Every instruction of the expansion with split intervals is of `OpN` operands**, under a
    reload map of slots without a frame-array name. -/
theorem physBodySplit_opN {shiftImm : ShiftImmOracle} {body : Lcmd} {cfg : SplitCfg}
    {mbr : String → Option String} (hq : ∀ b q, mbr b = some q → faB q = false) :
    ∀ j ∈ physBodySplit shiftImm body cfg mbr x86Abi, ∀ a ∈ opsOf j.li_i, OpN a := by
  intro j hj
  have hpcs : ∀ p ∈ bodySplitPieces body cfg x86Abi, faB p.reg = false := by
    intro p hp
    obtain ⟨ph, he⟩ := reg_of_mem_bodySplitPieces hp
    rw [he]
    exact faB_physRegName ph
  have hrm : ∀ a, OpN (remapOperand body (physAllocTbl body [] [] x86Abi (some cfg)) a x86Abi) := by
    intro a
    cases a <;> simp [remapOperand, faB_physRegName]
  rcases mem_physBodySplit hj with ⟨p, hp, mov, he | he⟩ | ⟨i, hi, u64, rk, hrk, hj⟩
  · rw [he]
    intro a ha
    simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact opN_reg.mpr (hpcs p hp)
    · exact hrm _
  · rw [he]
    intro a ha
    simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hrm _
    · exact opN_reg.mpr (hpcs p hp)
  · have hrk' : ∀ a, OpN (rk a) := by
      intro a
      rcases hrk a with he | ⟨p, hp, nm, -, he⟩
      · rw [he]
        exact hrm a
      · rw [he, opN_reg]
        exact hpcs p hp
    have he : physExpandR shiftImm u64 rk mbr i = physExpand shiftImm u64 rk mbr i := by
      rw [physExpand_eq]
      rfl
    rw [he] at hj
    exact physExpand_opN hq hrk' i j hj

/-! ## 2. The allocated body -/

/-- The base reloads of the constant writes keep `OpN` operands, under a reload map of slots
    without a frame-array name. -/
theorem reloadArrImmBody_opN {mbr : String → Option String}
    (hq : ∀ b q, mbr b = some q → faB q = false) {l : Lcmd}
    (h : ∀ r ∈ l, ∀ a ∈ opsOf r.li_i, OpN a) :
    ∀ r ∈ reloadArrImmBody mbr l, ∀ a ∈ opsOf r.li_i, OpN a := by
  intro r hr
  obtain ⟨r0, hr0, hr⟩ := List.mem_flatMap.mp hr
  split at hr
  · rename_i l' hl
    have h0 := h r0 hr0
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    unfold reloadArrImm at hl
    split at hl
    · split at hl
      · obtain ⟨q, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact lN_ptrLoad (hq _ _ hb) _ (List.mem_singleton_self _)
        · intro a ha
          simp only [opsOf_lopn, List.nil_append, List.mem_cons, List.not_mem_nil,
            or_false] at ha
          rcases ha with rfl | rfl | rfl <;> simp [faB_reloadScratch2]
      · cases hl
    · rename_i d b v k he
      split at hl
      · obtain ⟨q, hb, rfl⟩ := Option.map_eq_some_iff.mp hl
        have hv : faB v = false := by
          have := h0 (.reg v) (by rw [he]; simp)
          simpa using this
        rcases List.mem_cons.mp hx with rfl | hx
        · exact lN_ptrLoad (hq _ _ hb) _ (List.mem_singleton_self _)
        · rcases mem_storeImmVia hx with rfl | rfl | rfl <;>
            simp [hv, faB_reloadScratch, faB_reloadScratch2]
      · cases hl
    · cases hl
  · rw [List.mem_singleton] at hr
    rw [hr]
    exact h _ hr0

/-- The insertion of the epilogue keeps `OpN` operands. -/
theorem insertEpilogue_opN {body epi : Lcmd} (h1 : ∀ r ∈ body, ∀ a ∈ opsOf r.li_i, OpN a)
    (h2 : ∀ r ∈ epi, ∀ a ∈ opsOf r.li_i, OpN a) :
    ∀ r ∈ insertEpilogue body epi, ∀ a ∈ opsOf r.li_i, OpN a := by
  intro r hr
  simp only [insertEpilogue, List.mem_append, List.mem_singleton] at hr
  rcases hr with (hr | hr) | rfl
  · exact h1 r (List.dropLast_subset _ hr)
  · exact h2 r hr
  · simp [opsOf]

/-- The prologue and the further saves are of `OpN` operands, when no argument register is a
    frame-array name. -/
theorem prologue_opN (virt : Lfundef) (tbl : Array Nat) {abiArgs : List String}
    (habi : ∀ a ∈ abiArgs, faB a = false) :
    ∀ r ∈ buildPrologue virt tbl (fun _ => none) ++ extraInputSaves abiArgs,
      ∀ a ∈ opsOf r.li_i, OpN a := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [buildPrologue, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro a ha <;>
      simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
      rcases ha with rfl | rfl <;>
      exact opN_reg.mpr (by decide +kernel)
  · obtain ⟨reg, hreg, hr⟩ := List.mem_filterMap.mp hr
    have hg : faB reg = false := habi reg (List.mem_of_mem_drop (List.mem_of_mem_filter hreg))
    split at hr
    · rename_i q hq
      cases hr
      intro a ha
      simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact opN_reg.mpr (abiSaveOfExt_faB hq)
      · exact opN_reg.mpr hg
    · cases hr

/-- The epilogue is of `OpN` operands. -/
theorem epilogue_opN : ∀ r ∈ calleeSaveRestoreEpilogue, ∀ a ∈ opsOf r.li_i, OpN a := by
  intro r hr
  simp only [calleeSaveRestoreEpilogue, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro a ha <;>
    simp only [opsOf_lopn, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl <;>
    exact opN_reg.mpr (by decide +kernel)

/-- **The call-free physical ABI export with split intervals has no frame-array name**, when no
    argument register is one. -/
theorem noFa_lfundefPhysAbiOfVirtCert_split (virt0 : Lfundef) (outArg' : String)
    (inArgs' : List String) (shiftImm : ShiftImmOracle) (abiArgs : List String)
    (abiTyin : List Nat) (posBind : Bool)
    (hcf : bodyHasCall ((if abiArgs.length ≥ 4 then
        [⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
          ((List.range abiArgs.length).map (fun j => (.reg (argName j) : LOperand)))⟩]
        else []) ++ canonicalizeMemrefThread virt0.lfd_body)
        = false)
    (habi : ∀ a ∈ abiArgs, faB a = false) :
    ∀ j ∈ (lfundefPhysAbiOfVirtCert virt0 outArg' inArgs' [] shiftImm abiArgs abiTyin x86Abi
      posBind [] bodySplitOpt).1.lfd_body, NoFaI j := by
  intro j hj
  refine noFa_of_opsOf ?_
  unfold lfundefPhysAbiOfVirtCert at hj
  simp only [List.foldl_nil, faReloadPairs, List.map_nil, List.nil_append, List.mem_append,
    or_assoc] at hj
  rcases hj with hj | hj | hj | hj
  · exact prologue_opN _ _ habi j (List.mem_append_left _ hj)
  · exact prologue_opN virt0 #[] habi j (List.mem_append_right _ hj)
  · exact buildArgPtrMaterialize_opN _ _ habi j hj
  · refine insertEpilogue_opN (reloadArrImmBody_opN (fun b q hq => faB_of_reloadMap hq)
      fun r hr => ?_) epilogue_opN j hj
    replace hr := List.mem_of_mem_filter hr
    revert hr r
    split
    · exact physBodySplit_opN (fun b q hq => faB_of_reloadMap hq)
    · rename_i heq
      simp [bodySplitOpt, hcf] at heq

/-! ## 3. The region route -/

/-- **The allocated function of the region route with split intervals has no frame-array
    name**: for a program without `call` that passes `regionExportableB`, an exported code `r`
    (`RegionExp`), a result other than one register, at the export names of the direct
    route. -/
theorem noFa_regionAllocFnSplit (fname : String) (σ : AbiLayout) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) {ex : List String} {r : Exported}
    (hr : RegionExp fname p ex r) (hts : ∀ w, ts ≠ [.reg w]) (fd0 : Lfundef) :
    ∀ j ∈ (regionAllocFnSplit (nfAbiNames fname σ) ts r fd0).lfd_body, NoFaI j := by
  have hB : ∀ i ∈ regionAllocBody (nfAbiNames fname σ) Γ.length ts r, ShapeB i.li_i :=
    shapeB_regionAllocBody _ _ ts r fun i hi => (hr.mnemDom hp hc i hi).2.2
  have hcf := bodyHasCall_of_shapeB hB
  have hb1 : regionAllocBody (nfAbiNames fname σ) Γ.length ts r =
      (if (nfAbiNames fname σ).abiArgs.length ≥ 4 then
        [⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
          ((List.range (nfAbiNames fname σ).abiArgs.length).map
            (fun j => (.reg (argName j) : LOperand)))⟩]
        else []) ++ canonicalizeMemrefThread
          (arrBasePins (nfAbiNames fname σ)
              (regionAllocCode (r.code ++ regionLprogCopy (nfAbiNames fname σ) none ts r.code
                r.res) []
                (resAliasOf none (some (nfAbiNames fname σ).outArg) ts r.res))
            ++ ((regionAllocCode (r.code ++ regionLprogCopy (nfAbiNames fname σ) none ts
                r.code r.res) []
                (resAliasOf none (some (nfAbiNames fname σ).outArg) ts r.res)).map
                  (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩])) := by
    unfold regionAllocBody
    split
    · exact absurd rfl (hts _)
    · rfl
  rw [hb1] at hcf
  simp only [regionAllocFnSplit, calleeAllocCert]
  exact noFa_lfundefPhysAbiOfVirtCert_split _ _ _ (fun _ => none) _ _ true hcf
    (FrameNoFaAlloc.faB_abiArgs_nfAbiNames fname σ)

/-- **No name of the first printed body of the region route with split intervals is a
    frame-array name.** For the allocated program `P` of `regionLprogC` at its default
    arguments without a callee, of a program without `call` and without frame roots that passes
    `regionExportableB`, at a result other than one register, and the first body `b` of the
    printed program `regionPrinted P`, every name of `b` has no frame-array prefix. -/
theorem faB_bodyNamesI_printed_split (fname : String) (σ : AbiLayout) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) {r0 : Exported} (hr0 : exportR Γ.length fname p Γ.length 0 = some r0)
    {fd0 : Lfundef} (hfd : exportRLfundef fname p = some fd0) (hts : ∀ w, ts ≠ [.reg w])
    (ex : List String) {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC (nfAbiNames fname σ) p none ex = some (P, cert))
    (hnil : NoFrameRootsC (nfAbiNames fname σ) p ex)
    {b : Lcmd} (hb : firstBody (regionPrinted P) = some b) :
    ∀ q ∈ bodyNamesI b, faB q = false := by
  obtain ⟨P0, rfl, hP0⟩ := regionLprogC_lp_funcs_split (nfAbiNames fname σ) p ex hr0 hfd hts hP hnil
  rw [firstBody_regionPrinted, firstBody_printedLprog_regionPostFuse hP0, Option.map_some,
    Option.some.injEq] at hb
  subst hb
  have hX : RegionExp fname p ex (regionWebsAt ex none r0) := by
    rw [regionWebsAt_none]
    exact regionExp_webs ex hr0
  exact FrameNoFaPrinted.faB_bodyNamesI (FrameNoFaPrinted.noFa_frameTrim_printedBody _
    (noFa_regionAllocFnSplit fname σ p hp hc hX hts fd0))

/-! ## 4. The reloads of the post-pass body -/

/-- **No 64-bit reload of a body without frame-array names writes a frame-array name**: the
    destination of a reload is a name of the instruction. -/
theorem reloadDstNoFaB_of_noFa {B : Lcmd} (h : ∀ j ∈ B, NoFaI j) :
    X86Backend.PhysImgSidePass.reloadDstNoFaB B = true := by
  rw [X86Backend.PhysImgSidePass.reloadDstNoFaB_iff]
  intro j hj d s mn hw
  obtain ⟨he, -⟩ := CatCrypt.Crypto.Optimizer.LoadCSE.asWideReload_eq hw
  exact h j hj d (by rw [he]; simp [instrNames, opNames])

/-- **No 64-bit reload of the post-pass body of the allocated function with split intervals
    writes a frame-array name**, under the hypotheses of `noFa_regionAllocFnSplit`. -/
theorem reloadDstNoFaB_postBody_split (fname : String) (σ : AbiLayout)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} (p : NFProg jasminDialect Γ ts)
    (hp : regionExportableB p = true) (hc : p.callFree = true) {ex : List String}
    {r : Exported} (hr : RegionExp fname p ex r) (hts : ∀ w, ts ≠ [.reg w]) (fd0 : Lfundef) :
    X86Backend.PhysImgSidePass.reloadDstNoFaB
      (RegionPhysImgGate.postBody (regionAllocFnSplit (nfAbiNames fname σ) ts r fd0).lfd_body)
      = true :=
  reloadDstNoFaB_of_noFa
    (FrameNoFaPrinted.noFa_postBody (noFa_regionAllocFnSplit fname σ p hp hc hr hts fd0))

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAllocSplit
