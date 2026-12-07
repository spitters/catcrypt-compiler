/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomChainField
import CatCrypt.Crypto.SecureCompilation.Haxc.FrameRootsNil

/-!
# The frame roots of the field domain

A program of the shape `LoadsChain` without `call` that passes `regionExportableB` has no
frame root at any export of its webs: the export code, the code of its webs and its result copy
have no `ZEROARR`, no `STOREIMM` and the shape `ShapeB`.

## Main results

* `noFrameRootsC_field`: the hypothesis `NoFrameRootsC` of the allocation of the region route
  on a program of the shape `LoadsChain`.
* `fieldDom_frameRoots`: a member of the field domain has no frame root, which discharges the
  field `frameRoots` of `FieldDomStages`.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions

/-- **The hypothesis `NoFrameRootsC` on the field domain**: a program of the shape `LoadsChain`
    without `call` that passes `regionExportableB` has no frame root, whatever the excluded
    names `ex`. -/
theorem noFrameRootsC_field (a : AbiNames) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (ex : List String) (hL : LoadsChain p)
    (hcf : p.callFree = true) (hEx : regionExportableB p = true) :
    RegionAllocMapAlign.NoFrameRootsC a p ex := by
  refine FrameRootsNil.noFrameRootsC_of _ _ _ fun r0 hr0 => ?_
  obtain ⟨x, -, -, -, hE, -⟩ := loadsChain_export_class (fn := a.fname) hL le_rfl hr0
  have hI := RegionPhysImgArg.exportR_immCode_copy a _ hcf hr0
  have hP0 : ∀ i ∈ r0.code,
      RegionPhysImgArg.NoArrImm i.1 ∧ RegionAllocMapDom.ShapeB i.1 := by
    intro i hi
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hi
    have hp := (hE k i hk).1
    have hm := hI i (List.mem_append_left _ hi)
    refine ⟨fun ds o ss he => ⟨?_, ?_⟩,
      (RegionAllocMapDom.exportR_mnemDom _ _ _ hEx hcf _ _ _ hr0 i hi).2.2⟩
    · rintro rfl
      obtain ⟨_, _, _, _, _, rfl⟩ := hm.1 ds ss he
      exact absurd hp id
    · rintro rfl
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hm.2 ds ss he
      exact absurd hp id
  have hW : ∀ i ∈ (regionWebsAt ex none r0).code,
      RegionPhysImgArg.NoArrImm i.1 ∧ RegionAllocMapDom.ShapeB i.1 := by
    rcases regionWebsAt_cases ex r0 with he | ⟨tab, L, -, he⟩ <;> rw [he]
    · exact hP0
    · exact X86Backend.ArrWebs.forall_mem_webRen
        (P := fun i => RegionPhysImgArg.NoArrImm i.1 ∧ RegionAllocMapDom.ShapeB i.1)
        (fun ρ i hi => ⟨fun ds o ss he => by
            obtain ⟨ds0, ss0, hj, -⟩ := RegionPhysImgArg.renArr_lopn ρ he
            exact hi.1 ds0 o ss0 hj,
          RegionAllocMapDom.shapeB_renArr ρ hi.2⟩) _ _ hP0
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hW i hi
  · exact ⟨RegionPhysImgArg.noArrImm_regionLprogCopy _ _ _ _ i hi,
      RegionAllocMapDom.shapeB_regionLprogCopy _ _ _ _ i hi⟩

/-- **The frame roots of a member of the field domain** (the field `frameRoots` of
    `FieldDomStages`): the allocation of the webs of its export has no frame root. -/
theorem fieldDom_frameRoots {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    RegionFrameCode.regionFrameRoots (nfAbiNames fname σ) none [t] r = [] := by
  obtain ⟨t0, q, q', r0, P, hq, hq', hr0, rfl, -, -, rfl⟩ := hB
  have hE0 : regionExportableB q = true := fieldDom_exportable (fieldDom_refusal h) hq
  obtain ⟨q'', hq'', hE1⟩ := NarrowWords.narrowPrep_of_exportable q hE0
  rw [hq'] at hq''
  cases hq''
  have hcf : (legalizeRegion q').callFree = true :=
    legalizeRegion_callFree ((NarrowWords.callFree_narrowPrep hq').trans (fieldDom_callFree h hq))
  have hEx : regionExportableB (legalizeRegion q') = true := fieldDom_legalize hE1
  have hL := fieldDom_legalize_loadsChain h hq hq'
  exact noFrameRootsC_field (nfAbiNames fname σ) (legalizeRegion q')
    (regionWebsEx σ exportReg) hL hcf hEx r0 hr0

example (S : FieldDomStages) : type_of% @S.frameRoots :=
  fun h hB => fieldDom_frameRoots (fieldDomB_of_fieldDomB' h) hB

end CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete
