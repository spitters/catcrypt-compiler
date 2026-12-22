/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgCmp

/-!
# The instruction-wise conditions of the carry chains

The output `placeChain keep code` of the carry-chain pass keeps the instruction-wise side
conditions of the allocation and of the printed image.

## Main results

* `shapeB_placeChain`, `namesQ_placeChain`, `noCArr_placeChain`, `accP_placeChain`,
  `noArrImm_placeChain`, `storeOwnBase_placeChain`, `flagForm_placeChain`,
  `idxAcc_placeChain`: the instruction-wise conditions.
* `cmpRefines_placeChain`: the output refines the code for `cmpAccFreeB`.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSideCmp
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeak (NoCArr)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (opNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom (ShapeB shapeB_lopn MnemB NamesQ)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins (TouchW)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgArg
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgFlag (FlagForm flagForm_lopn)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgSide (IdxAcc)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgCmp (toL isMemB_mn isCmpB_mn
  cmpRefines_flatten_of_forall₂)

variable {keep : List String} {code : List LinstrRM}

/-! ## 1. The instruction-wise conditions -/

/-- **The output has the shape `ShapeB`** when the code has it. -/
theorem shapeB_placeChain (h : ∀ i ∈ code, ShapeB i.1) :
    ∀ i ∈ placeChain keep code, ShapeB i.1 := by
  refine forall_placeChain (P := fun i => ShapeB i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  have hm : MnemB o' := by rcases ho' with rfl | rfl | rfl | rfl <;> (unfold MnemB; decide)
  exact hj ▸ shapeB_lopn hm

/-- **Every register name of the output satisfies `Q`** when every one of the code does. -/
theorem namesQ_placeChain {Q : String → Prop} (h : ∀ i ∈ code, NamesQ Q i.1) :
    ∀ i ∈ placeChain keep code, NamesQ Q i.1 := by
  refine forall_placeChain (P := fun i => NamesQ Q i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  grind [NamesQ, RegionAllocMapDom.mem_instrNames_lopn]

/-- **The output has no constant-index array operand** when the code has none. -/
theorem noCArr_placeChain (h : ∀ i ∈ code, NoCArr i.1) :
    ∀ i ∈ placeChain keep code, NoCArr i.1 := by
  refine forall_placeChain (P := fun i => NoCArr i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  grind [NoCArr]

/-- **The output has the access form `AccP P`** when the code has it. -/
theorem accP_placeChain {P : String → Prop} (h : ∀ i ∈ code, AccP P i.1) :
    ∀ i ∈ placeChain keep code, AccP P i.1 := by
  refine forall_placeChain (P := fun i => AccP P i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  have hu : X86Backend.PhysImgEmit.AccUntagged o' := by
    rcases ho' with rfl | rfl | rfl | rfl <;> exact accUntagged_of_caret_free (by decide)
  have hb := (hP ds o ss hi).2.2.1
  have hn : o' ≠ "LOADIDX" ∧ o' ≠ "STOREIDX" ∧ o' ≠ "ZEROARR" ∧ o' ≠ "STOREIMM" := by
    rcases ho' with rfl | rfl | rfl | rfl <;> decide
  unfold AccP
  grind

/-- **The output has no constant-index array write** when the code has none. -/
theorem noArrImm_placeChain (h : ∀ i ∈ code, NoArrImm i.1) :
    ∀ i ∈ placeChain keep code, NoArrImm i.1 := by
  refine forall_placeChain (P := fun i => NoArrImm i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  exact hj ▸ noArrImm_lopn (by rcases ho' with rfl | rfl | rfl | rfl <;> decide)

/-- **The memory stores of the output write their own base** when those of the code do. -/
theorem storeOwnBase_placeChain (h : ∀ i ∈ code, StoreOwnBase i.1) :
    ∀ i ∈ placeChain keep code, StoreOwnBase i.1 := by
  refine forall_placeChain (P := fun i => StoreOwnBase i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  have hm : isMemStore o' = false := by
    rcases ho' with rfl | rfl | rfl | rfl <;> decide
  grind [StoreOwnBase]

/-- **The output has the flag form** when the code has it. -/
theorem flagForm_placeChain (h : ∀ i ∈ code, FlagForm i.1) :
    ∀ i ∈ placeChain keep code, FlagForm i.1 := by
  refine forall_placeChain (P := fun i => FlagForm i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ -
  exact hj ▸ flagForm_lopn (by rcases ho' with rfl | rfl | rfl | rfl <;> decide)

/-- **The indexed operands of the output are in its accesses** when those of the code are. -/
theorem idxAcc_placeChain (h : ∀ i ∈ code, IdxAcc i.1) :
    ∀ i ∈ placeChain keep code, IdxAcc i.1 := by
  refine forall_placeChain (P := fun i => IdxAcc i.1) h ?_
  rintro i j ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', hsub⟩ hP
  have hb := hP ds o ss hi (by rcases ho with rfl | rfl <;> decide)
    (by rcases ho with rfl | rfl <;> decide)
  grind [IdxAcc]

/-- An instruction of a changed segment is no memory access and no compare. -/
theorem PlaceOp.quiet {i j : LinstrRM} (h : PlaceOp i j) :
    isMemB (toL j).li_i = false ∧ isCmpB (toL j).li_i = false := by
  obtain ⟨ds, o, ss, ds', o', ss', hi, ho, hj, ho', -⟩ := h
  change isMemB j.1 = false ∧ isCmpB j.1 = false
  rw [hj]
  rcases ho' with rfl | rfl | rfl | rfl <;>
    exact ⟨isMemB_mn (by decide +kernel), isCmpB_mn (by decide +kernel)⟩

/-- **The output refines the code** for `cmpAccFreeB`: the instructions of a changed segment
    are no compare and no memory access. -/
theorem cmpRefines_placeChain (keep : List String) (code : List LinstrRM) :
    CmpRefines ((placeChain keep code).map toL) (code.map toL) := by
  refine cmpRefines_flatten_of_forall₂ (R := PlaceSeg (keptB keep code)) (fun i s h => ?_)
    (forall₂_placeSegs keep code)
  by_cases hs : s = [i]
  · exact hs ▸ CmpRefines.refl _
  have hi : isOpnB (toL i).li_i = true := by
    change isOpnB i.1 = true
    rcases h with h | ⟨x, ss, hi, -⟩ | ⟨o, d, a, b, c, -, hi, -⟩
    · exact absurd h hs
    · rw [hi]; rfl
    · rw [hi]; rfl
  refine cmpRefines_ops hi (fun r hr hm => ?_) (fun r hr hm => ?_)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    rcases h.mem hj with rfl | hp
    · exact hm
    · grind [PlaceOp.quiet]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    rcases h.mem hj with rfl | hp
    · exact hm
    · grind [PlaceOp.quiet]

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
