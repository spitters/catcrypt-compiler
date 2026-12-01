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

## Main definitions

* `zeroRoot?`, `firstByName`, `frameRootsOf`: the frame roots of a code.

## Main results

* `frameRootsOf_eq_nil`: a code whose zeroings zero excluded names has no frame root.
* `frameRootsOf_nil_of_noArrImm`: a code without `ZEROARR` has no frame root.
* `noArrImm_regionAllocCode`, `frameRootsOf_regionAllocCode`: the code given to the
  allocation has no zeroing and no frame root.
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

/-- The zeroed root of one instruction: the destination `r` of a zeroing
    `ZEROARR [r] [n, w]` with its length `n`. -/
def zeroRoot? (i : LinstrRM) : Option (String × Nat) :=
  match i.1 with
  | .Lopn [.reg d] o (.imm n :: _) => if o = "ZEROARR" then some (d, n) else none
  | _ => none

/-- The first entry of each name of a list of pairs. -/
def firstByName (ps : List (String × Nat)) : List (String × Nat) :=
  ps.foldl (fun acc p => if acc.any (·.1 == p.1) then acc else acc ++ [p]) []

/-- **The frame roots of a code**: the destinations `r` of the zeroings of the code, with
    their lengths, that are none of the names `ex` and whose first mention in the code is
    their zeroing (`zeroFirstB`), one entry per name. -/
def frameRootsOf (ex : List String) (code : List LinstrRM) : List (String × Nat) :=
  firstByName (code.filterMap fun i => (zeroRoot? i).bind fun p =>
    if !ex.contains p.1 && zeroFirstB p.1 code then some p else none)

/-- **A code whose zeroings zero the names `ex` has no frame root.** -/
theorem frameRootsOf_eq_nil {ex : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, ∀ p, zeroRoot? i = some p → p.1 ∈ ex) : frameRootsOf ex code = [] := by
  have hnil : (code.filterMap fun i => (zeroRoot? i).bind fun p =>
      if !ex.contains p.1 && zeroFirstB p.1 code then some p else none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro i hi
    cases hz : zeroRoot? i with
    | none => rfl
    | some p => simp [h i hi p hz]
  unfold frameRootsOf
  rw [hnil]
  rfl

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

/-- **The code given to the allocation has no `ZEROARR` and no `STOREIMM`** when the export
    code and its result copy have none and have the shape `ShapeB`. -/
theorem noArrImm_regionAllocCode (a : AbiNames) {ts : List JasminTy} (r : Exported)
    (hC : ∀ i ∈ r.code ++ regionLprogCopy a none ts r.code r.res, NoArrImm i.1 ∧ ShapeB i.1) :
    ∀ i ∈ regionAllocCode (r.code ++ regionLprogCopy a none ts r.code r.res) []
      (resAliasOf none (some a.outArg) ts r.res), NoArrImm i.1 := by
  refine noArrImm_backEdgePins fun i hi => ?_
  rcases mem_pinSelfMoves hi with hi | ⟨t, b, z, _, _, _, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact noArrImm_renArr _ (hC j hj).1 (hC j hj).2
  · exact noArrImm_lopn (by decide)
  · exact noArrImm_lopn (by decide)

/-- **The code given to the allocation has no frame root** when the export code and its
    result copy have no `ZEROARR`, no `STOREIMM` and the shape `ShapeB`. -/
theorem frameRootsOf_regionAllocCode (ex : List String) (a : AbiNames) {ts : List JasminTy}
    (r : Exported)
    (hC : ∀ i ∈ r.code ++ regionLprogCopy a none ts r.code r.res, NoArrImm i.1 ∧ ShapeB i.1) :
    frameRootsOf ex (regionAllocCode (r.code ++ regionLprogCopy a none ts r.code r.res) []
      (resAliasOf none (some a.outArg) ts r.res)) = [] :=
  frameRootsOf_nil_of_noArrImm ex (noArrImm_regionAllocCode a r hC)

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameRootsNil
