/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgArg

/-!
# The frame roots of the region route and the codes without a zeroing

The frame roots of a code are the destinations of its zeroings `ZEROARR` that are none of a
list of excluded names and whose first mention is their zeroing. A code without a zeroing has
no frame root. The code given to the allocation of a region export whose export code and
result copy have no `ZEROARR` and no `STOREIMM` (the hypothesis of
`RegionPhysImgArg.noArrImm_regionAllocBody`, which the completeness domains discharge) has
no zeroing, so it has no frame root.

The frame roots are those of the allocation stage (`zeroRoot?`, `frameRootsOf` of the region
back half).

## Main results

* `frameRootsOf_nil_of_noArrImm`: a code without `ZEROARR` has no frame root.
* `noArrImm_regionAllocCode`, `frameRootsOf_regionAllocCode`: the code given to the
  allocation has no zeroing and no frame root.
* `noFrameRootsC_of`: the hypothesis `NoFrameRootsC` from the absence of zeroings in the
  code of the webs of every export.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameRootsNil

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightRoute (zeroFirstB)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgArg
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapAlign
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom

/-- An instruction without `ZEROARR` and `STOREIMM` zeroes no root. -/
theorem zeroRoot?_of_noArrImm {i : LinstrRM} (h : NoArrImm i.1) : zeroRoot? i = none := by
  unfold zeroRoot?
  split
  · rename_i d o n ss hw
    rw [ite_eq_right (h _ _ _ hw).1]
  · rfl

/-- **A code without `ZEROARR` has no frame root.** -/
theorem frameRootsOf_nil_of_noArrImm (ex : List String) {code : List LinstrRM}
    (h : ∀ i ∈ code, NoArrImm i.1) : frameRootsOf ex code = [] :=
  frameRootsOf_eq_nil fun i hi p hp => by
    rw [zeroRoot?_of_noArrImm (h i hi)] at hp
    cases hp

/-- **The code `regionAllocCodeBase` has no `ZEROARR` and no `STOREIMM`** when the export
    code and its result copy have none and have the shape `ShapeB`. -/
theorem noArrImm_regionAllocCodeBase (a : AbiNames) {ts : List JasminTy} (r : Exported)
    (hC : ∀ i ∈ r.code ++ regionLprogCopy a none ts r.code r.res, NoArrImm i.1 ∧ ShapeB i.1) :
    ∀ i ∈ regionAllocCodeBase (r.code ++ regionLprogCopy a none ts r.code r.res) []
      (resAliasOf none (some a.outArg) ts r.res), NoArrImm i.1 := by
  refine noArrImm_backEdgePins fun i hi => ?_
  rcases mem_pinSelfMoves hi with hi | ⟨t, b, z, _, _, _, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact noArrImm_renArr _ (hC j hj).1 (hC j hj).2
  · exact noArrImm_lopn (by decide)
  · exact noArrImm_lopn (by decide)

/-- **The code given to the allocation has no `ZEROARR` and no
    `STOREIMM`** when the export code and its result copy have none and have the shape
    `ShapeB`. -/
theorem noArrImm_regionAllocCode (keep : List String) (a : AbiNames) {ts : List JasminTy}
    (r : Exported)
    (hC : ∀ i ∈ r.code ++ regionLprogCopy a none ts r.code r.res, NoArrImm i.1 ∧ ShapeB i.1) :
    ∀ i ∈ regionAllocCode keep (r.code ++ regionLprogCopy a none ts r.code r.res) []
      (resAliasOf none (some a.outArg) ts r.res), NoArrImm i.1 :=
  RegionPhysImgArg.noArrImm_allocPrep
    (RegionPhysImgArg.noArrImm_placeChain (noArrImm_regionAllocCodeBase a r hC))

/-- **The code given to the allocation has no frame root.** -/
theorem frameRootsOf_regionAllocCode (keep ex : List String) (a : AbiNames) {ts : List JasminTy}
    (r : Exported)
    (hC : ∀ i ∈ r.code ++ regionLprogCopy a none ts r.code r.res, NoArrImm i.1 ∧ ShapeB i.1) :
    frameRootsOf ex (regionAllocCode keep (r.code ++ regionLprogCopy a none ts r.code r.res) []
      (resAliasOf none (some a.outArg) ts r.res)) = [] :=
  frameRootsOf_nil_of_noArrImm ex (noArrImm_regionAllocCode keep a r hC)

/-- **The hypothesis `NoFrameRootsC` of the allocation without a callee** holds when, at every
    export of the program, the code of its webs and its result copy have no `ZEROARR`, no
    `STOREIMM` and the shape `ShapeB`. -/
theorem noFrameRootsC_of (a : AbiNames) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (ex : List String)
    (h : ∀ r0, exportR Γ.length a.fname p Γ.length 0 = some r0 →
      ∀ i ∈ (regionWebsAt ex none r0).code
          ++ regionLprogCopy a none ts (regionWebsAt ex none r0).code
            (regionWebsAt ex none r0).res,
        NoArrImm i.1 ∧ ShapeB i.1) :
    NoFrameRootsC a p ex :=
  fun r0 hr => frameRootsOf_regionAllocCode _ _ a _ (h r0 hr)

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameRootsNil
