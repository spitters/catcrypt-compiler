/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgArg
public import CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVBlocks

@[expose] public section

set_option autoImplicit false

/-!
# The live ranges of the certified body at the merge check

This module proves the cover condition `hcov` of `mergeSep_regionLprogC_layout` for programs
without `call`: a name live after a write in the renamed code of the parts and the written
name, both kept by the merge, are live at one trace position of the certified body.

## Main results

* `regionCoBody_eq_allocCo`: the coalesced code of the parts is the coalesced code given to
  the allocation followed by the copy into the result register.
* `pLiveR_parts_allocCo`: a name in the liveness table of the parts is the image under the
  pairs of the renaming of a name live in the coalesced code given to the allocation.
* `regionAllocBody_split`: the certified body holds the code given to the allocation.
* `regionAllocBody_split_prep`: the certified body holds `allocPrep` of the back-edge pins
  of the pinned coalesced code, and its suffix touches the names read after the code.
* `touches_allocPrep`, `not_localOkK_of_mem_crossNames`, `liveAt_hull_prep`: the passes
  `allocPrep` keep the touches of a name they do not rename, a name of `crossNames` fixed by
  the pairs is read after the code or not renamed, and the hull over the passes.
* `hcov_regionCoParts`: the cover condition of the merge.
* `resCopyOf_nfAbiNames`: at the export names `nfAbiNames`, the result copies of the
  allocation and of the parts agree when the result buffer has the length of the result.
* `canonicalizeMemrefThread_of_storeOwnBase`, `storeOwnBase_backEdgePins`: the store-thread
  canonicalization fixes the virtual body when every memory store of the coalesced code
  writes its own base.
* `storeOwnBase_renArr`: every memory store of the renamed code writes its own base when the
  stores agree with the roots of their bases (`StoreRootAgree`).
* `mergeSep_regionLprogC_complete`: the merge conditions at the export names `nfAbiNames`,
  with the cover condition, the copy agreement and the canonicalization premise proved.
-/

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (findLabelMem)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames regDefs
  arrUse? jumpLabel? storeHit?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.TwoAddrLegalize (x86Data)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ToLprogFaithfulRAInterference (LiveAt)
open RegionAllocMapComplete RegionAllocMapPins RegionAllocMapAlign RegionAllocMapClose

/-! ## 1. Names the merge keeps -/

/-- On a body without `call`, the allocation sends no name the merge keeps to itself, when
    it names no vector register. -/
theorem allocName_ne_self_of_keep {B : Lcmd} {tbl : Array Nat} {σ : AbiLayout}
    {arrs X : List String} {y : String} (hcall : bodyHasCall B = false)
    (hvec : allocName B tbl y ∉ vectorRegNames) (hK : certMergeKeep σ arrs X y = true) :
    allocName B tbl y ≠ y := by
  intro he
  have hc : allocName B tbl y = physRegName (physMapTabled tbl (nameSlot B y)) := by
    simp [allocName, hcall]
  rcases physRegName_cases (physMapTabled tbl (nameSlot B y)) with h | h | h <;>
    rw [← hc, he] at h
  · simp [certMergeKeep, h] at hK
  · simp [certMergeKeep, h] at hK
  · rw [he] at hvec
    exact hvec h

/-- The pairs of the renaming fix a name the merge keeps, when the allocation names no vector
    register. -/
theorem eq_of_renOf_certArgs_keep_of_noVec {σ : AbiLayout} {B : Lcmd} {tbl : Array Nat}
    {arrs X : List String} {y0 y : String}
    (h : JasminLsemRenameLoop.renOf (certArgs σ (allocCertOf B tbl)) y0 = y)
    (hK : certMergeKeep σ arrs X y = true) (hvec : ∀ n, allocName B tbl n ∉ vectorRegNames) :
    y0 = y := by
  unfold certArgs at h
  rw [renOf_filter_allocCertOf B tbl _ (fun s => isArgNameB σ s || faB s) y0] at h
  split_ifs at h with hc
  · subst h
    rcases allocName_cases B tbl y0 with h1 | h1 | h1 | h1
    · simp [certMergeKeep, h1] at hK
    · simp [certMergeKeep, h1] at hK
    · exact absurd h1 (hvec y0)
    · exact h1.symm
  · exact h

/-! ## 2. Touches -/

/-- A name a renamed instruction touches is the image of a name the instruction touches. -/
theorem touchW_renRM {τ : String → String} {i : LinstrRM} {y : String}
    (h : TouchW y (JasminLsemExportTransfer.renRM τ i).1) :
    ∃ y0, τ y0 = y ∧ TouchW y0 i.1 := by
  have hreg : ∀ o : LOperand, (JasminLsemExportTransfer.renOperand τ o).regName?
      = o.regName?.map τ := by
    intro o; cases o <;> rfl
  have hsrc : ∀ o : LOperand, (JasminLsemExportTransfer.renOperand τ o).srcRegNames
      = o.srcRegNames.map τ := by
    intro o; cases o <;> rfl
  obtain ⟨w, tag⟩ := i
  obtain ⟨ds, o, ss, hw, hy⟩ := h
  cases w with
  | Lopn ds0 o0 ss0 =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      LinstrR.Lopn.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    have e1 : (ds0.map (JasminLsemExportTransfer.renOperand τ)).head?.bind LOperand.regName?
        = (ds0.head?.bind LOperand.regName?).map τ := by
      cases ds0 <;> simp [hreg]
    have e2 : (ss0.map (JasminLsemExportTransfer.renOperand τ)).flatMap LOperand.srcRegNames
        = (ss0.flatMap LOperand.srcRegNames).map τ := by
      simp [List.flatMap_map, hsrc, List.map_flatMap]
    rw [e1, e2] at hy
    rcases hy with hy | hy
    · cases hd : ds0.head?.bind LOperand.regName? with
      | none => rw [hd] at hy; cases hy
      | some d =>
        rw [hd] at hy
        refine ⟨d, ?_, ds0, o0, ss0, rfl, Or.inl ?_⟩
        · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hy
          exact hy.symm
        · simp [hd]
    · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
      exact ⟨y0, rfl, ds0, o0, ss0, rfl, Or.inr hy0⟩
  | _ => simp [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR] at hw

/-- An instruction of the shape `CoShape` touches every register name it writes. -/
theorem touchW_of_regDefs {i : LinstrRM} (hc : CoShape i) {x : String} (hx : x ∈ regDefs i) :
    TouchW x i.1 := by
  have hsub : x ∈ defNames i.1 := by
    unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hx
    split_ifs at hx <;> simp_all
  obtain ⟨w, tag⟩ := i
  cases w with
  | Lopn ds o ss =>
    obtain ⟨x', rfl⟩ := hc.2.2 ds o ss rfl
    simp [defNames, JasminLsemExportRewrites.opNames] at hsub
    subst hsub
    exact ⟨_, o, ss, rfl, Or.inl (by simp [LOperand.regName?])⟩
  | _ => simp [defNames] at hsub

/-- A name an instruction touches is touched at the same position of the code with its
    self-moves pinned. -/
theorem touchW_pinSelfMoves {C : List LinstrRM} {q : Nat} {j iP : LinstrRM} {y : String}
    (hj : C[q]? = some j) (hP : (pinSelfMoves C)[q]? = some iP) (ht : TouchW y j.1) :
    TouchW y iP.1 := by
  obtain ⟨j', hj', hc⟩ := getElem?_pinSelfMoves C q iP hP
  rw [hj] at hj'
  obtain rfl := Option.some.inj hj'
  rcases hc with rfl | ⟨t, a, z, sc, w, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ht
  · obtain ⟨ds, o, ss, hw, hy⟩ := ht
    cases hw
    refine ⟨_, _, _, rfl, ?_⟩
    simp [LOperand.regName?, LOperand.srcRegNames] at hy ⊢
    grind
  · obtain ⟨ds, o, ss, hw, hy⟩ := ht
    cases hw
    refine ⟨_, _, _, rfl, ?_⟩
    simp [LOperand.regName?, LOperand.srcRegNames] at hy ⊢
    grind

/-- **A live name is touched before or live at the start**: in a code whose instructions at
    the positions `n + q`, `q < m`, have the shape `CoShape`, a name live at `n + m` is touched
    by one of these instructions or is live at `n`. -/
theorem touch_or_live {L : List LinstrRM} {outs : List String} {y : String} {n : Nat} :
    ∀ m, (∀ q, q < m → ∃ i, L[n + q]? = some i ∧ CoShape i) →
      PLiveR L outs (n + m) y →
      (∃ q i, q < m ∧ L[n + q]? = some i ∧ TouchW y i.1) ∨ PLiveR L outs n y := by
  intro m
  induction m with
  | zero => intro _ h; exact Or.inr (by simpa using h)
  | succ m ih =>
    intro hL h
    obtain ⟨i, hi, hc⟩ := hL m (by omega)
    by_cases ht : TouchW y i.1
    · exact Or.inl ⟨m, i, by omega, hi, ht⟩
    · have h' : PLiveR L outs (n + m) y :=
        .next hi hc.1 (fun ds o ss _ hd => ht (touchW_of_regDefs hc hd)) h
      rcases ih (fun q hq => hL q (by omega)) h' with ⟨q, i', hq, hi', ht'⟩ | h0
      · exact Or.inl ⟨q, i', by omega, hi', ht'⟩
      · exact Or.inr h0

/-! ## 3. The coalesced code of the allocation inside the coalesced code of the parts -/

/-- The code given to the allocation at one result type `t`, before its self-moves are pinned
    and its back-edge pins inserted: the exported code followed by the result copy
    `regionLprogCopy`, renamed at its array positions by its coalescing renaming at the result
    alias `resAliasOf none (some a.outArg) [t] res`. -/
def allocCo (a : AbiNames) (t : JasminTy) (code : List LinstrRM) (res : List LOperand) :
    List LinstrRM :=
  (code ++ regionLprogCopy a none [t] code res).map
    (X86Backend.ImageCoalesceCfg.renArr (canonMemrefName
      (resAliasTab [] (resAliasOf none (some a.outArg) [t] res)
        (code ++ regionLprogCopy a none [t] code res))))

/-- **The coalesced code of the parts is the coalesced code of the allocation followed by the
    copy into the result register** (`regionCoBody_eq_allocCo`), when the output array of `a`
    is the result buffer of the layout, every result copy of the allocation is the result
    copy of the parts, and the result aliases of the parts and of the allocation agree. -/
theorem regionCoBody_eq_allocCo (σ : AbiLayout) (nm : String → String) (t : JasminTy)
    (code : List LinstrRM) (res : List LOperand) (a : AbiNames)
    (hout : ∀ D n, regionResBuf σ nm = some (D, n) → a.outArg = D)
    (hcopy : ∀ c, resCopyOf a.outArg t code res = some c →
      regionCopy σ nm t none code res = some c)
    (hrr : resAliasOf none ((regionResBuf σ nm).map Prod.fst) [t] res
      = resAliasOf none (some a.outArg) [t] res) :
    regionCoBody σ nm t code res none
      = allocCo a t code res ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList := by
  rcases hc : regionCopy σ nm t none code res with _ | ⟨src, D, m⟩
  · have hn : resCopyOf a.outArg t code res = none := by
      cases h : resCopyOf a.outArg t code res with
      | none => rfl
      | some c => rw [hcopy c h] at hc; cases hc
    have hcp : regionLprogCopy a none [t] code res = [] := by simp [regionLprogCopy, hn]
    have hal0 : X86Backend.ImageStraightRoute.aliasTab []
        (code ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList)
        = X86Backend.ImageStraightRoute.aliasTab [] code := by
      unfold X86Backend.ImageStraightRoute.aliasTab
      rw [List.foldl_append, foldl_aliasStepO_movesOf]
    have hal : regionAliasTab σ nm t none res
        (code ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList)
        = resAliasTab [] (resAliasOf none (some a.outArg) [t] res) code := by
      unfold regionAliasTab
      rw [hrr]
      cases t with
      | stackArr w m => simp [regionRet, JasminLsemRenameLoop.movesOf, calleeOuts]
      | reg w => exact hal0
      | inlineInt => exact hal0
      | bool => exact hal0
    have hmv : (JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList).map
        (X86Backend.ImageCoalesceCfg.renArr (canonMemrefName
          (resAliasTab [] (resAliasOf none (some a.outArg) [t] res) code)))
        = JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList :=
      RegionExportDefInitSort.map_renArr_of_regTag (fun i hi =>
        ⟨by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi; exact ⟨none, rfl⟩,
          RegionCoComplete.noShadow_movesOf _ i hi⟩)
    unfold regionCoBody allocCo
    rw [hc, hcp, List.append_nil]
    show (code ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList).map
      (X86Backend.ImageCoalesceCfg.renArr (canonMemrefName
        (regionAliasTab σ nm t none res
          (code ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t res).toList)))) = _
    rw [hal, List.map_append, hmv]
  · obtain ⟨-, ht, -, -, -, -⟩ := regionCopy_some hc
    have hc' := hc
    unfold regionCopy at hc'
    split at hc'
    · rename_i D' n hbuf
      obtain ⟨hc1, -⟩ := Option.filter_eq_some_iff.mp hc'
      have hD := resCopyOf_buf hc1
      subst hD
      have haD := hout _ _ hbuf
      have hcp : regionLprogCopy a none [t] code res = resCopyCode src D m := by
        simp [regionLprogCopy, haD, hc1]
      have hret : regionRet σ nm t res = none := by
        subst ht
        rfl
      have hcode : regionCoCode σ nm t code res (some (src, D, m))
          = code ++ regionLprogCopy a none [t] code res := by
        unfold regionCoCode
        rw [hret, hcp]
        simp [JasminLsemRenameLoop.movesOf]
      unfold regionCoBody allocCo regionAliasTab
      rw [hc, hcode, hret, hrr]
      simp [JasminLsemRenameLoop.movesOf, calleeOuts]
    · cases hc'

/-- **The liveness of the parts restricted to the coalesced code of the allocation**: a name in
    the liveness table of the parts at `d.pre.length + k`, `k ≤ (allocCo a t code res).length`,
    is the image under the pairs `d.ps` of a name live at `k` in `allocCo a t code res` read
    after as `allocOuts t res`. -/
theorem pLiveR_parts_allocCo (σ : AbiLayout) (nm : String → String) (body : Lcmd)
    (t : JasminTy) (code : List LinstrRM) (res : List LOperand) (cert : List (String × String))
    (a : AbiNames) (hRA : ∀ RA, σ.result = .reg RA → isHwRegName (nm RA) = true)
    (hout : ∀ D n, regionResBuf σ nm = some (D, n) → a.outArg = D)
    (hcopy : ∀ c, resCopyOf a.outArg t code res = some c →
      regionCopy σ nm t none code res = some c)
    (hrr : resAliasOf none ((regionResBuf σ nm).map Prod.fst) [t] res
      = resAliasOf none (some a.outArg) [t] res)
    {k : Nat} {y : String} (hk : k ≤ (allocCo a t code res).length)
    (hy : y ∈ tabAt (regionCoParts σ nm body t code res cert none).live
      ((regionCoParts σ nm body t code res cert none).pre.length + k)) :
    ∃ y0, JasminLsemRenameLoop.renOf (regionCoParts σ nm body t code res cert none).ps y0 = y
      ∧ PLiveR (allocCo a t code res) (allocOuts t res) k y0 := by
  have hB := regionCoBody_eq_allocCo σ nm t code res a hout hcopy hrr
  have hpre : ∀ i ∈ (regionCoParts σ nm body t code res cert none).pre, ∀ l,
      JasminLsemLabeled.isLabel l i.1 = false := by
    intro i hi l
    rcases List.mem_append.mp hi with hi | hi
    · exact isLabel_movesOf _ i hi l
    · exact isLabel_movesOf _ i hi l
  have hlen : (allocCo a t code res).length
      ≤ (regionCoParts σ nm body t code res cert none).ren.length := by
    show _ ≤ ((regionCoBody σ nm t code res none).map _).length
    rw [List.length_map, hB]
    simp
  have h1 : PLiveR ((regionCoParts σ nm body t code res cert none).pre
      ++ (regionCoParts σ nm body t code res cert none).ren ++ [])
      (regionCoParts σ nm body t code res cert none).outs
      ((regionCoParts σ nm body t code res cert none).pre.length + k) y := by
    rw [List.append_nil]
    exact mem_liveRegTab_iff.mp hy
  have h2 := pLiveR_segment hpre (by simp) (by omega) h1
  rw [List.append_nil, ← List.length_append, liveRegTab_end] at h2
  obtain ⟨y0, hy0, h3⟩ := pLiveR_renRM (L := regionCoBody σ nm t code res none)
    (O0 := (regionCoParts σ nm body t code res cert none).outs)
    (fun z hz => ⟨z, hz, renOf_certArgs_of_hw
      (RegionAllocMapAlign.outs_hw_regionCoParts body t code res cert none hRA z hz)⟩) h2
  refine ⟨y0, hy0, ?_⟩
  rw [hB] at h3
  have h4 := pLiveR_segment (pre := []) (by simp) (isLabel_movesOf _) hk
    (by simpa using h3)
  refine pLiveR_mono_outs (fun z hz => ?_) h4
  have hz' := mem_liveRegTab_iff.mp hz
  simp only [List.nil_append, List.length_nil, Nat.zero_add] at hz'
  have houts : (regionCoParts σ nm body t code res cert none).outs
      = (regionRet σ nm t res).toList.map Prod.snd := rfl
  rw [houts] at hz'
  rcases hr : regionRet σ nm t res with _ | ⟨s, R⟩
  · rw [hr] at hz'
    have := pLiveR_end hz' (by simp [JasminLsemRenameLoop.movesOf])
    simp at this
  · obtain ⟨w, RA, op, rfl, -, rfl, rfl, rfl⟩ := regionRet_some hr
    rw [hr] at hz'
    have hmv : JasminLsemRenameLoop.movesOf [(JasminLsemWidthN.operandName op, nm RA)]
        = [(JasminLsemExportLower.movWire (nm RA) (JasminLsemWidthN.operandName op)
          "MOV:64", .reg none)] := rfl
    rw [Option.toList_some, hmv] at hz'
    obtain rfl := pLiveR_append_mov hz' rfl
    simp [allocOuts]

/-- **The certified body holds the code given to the allocation** (`regionAllocBody_split`),
    when `canonicalizeMemrefThread` leaves the virtual body unchanged: behind a prefix, one
    instruction per instruction, followed by a suffix, which at a register result type holds a
    liveness instruction reading the name of the returned operand. -/
theorem regionAllocBody_split (a : AbiNames) (nArgs : Nat) (ts : List JasminTy)
    (r : ExportRegions.Exported)
    (hr : ∀ i ∈ r.code, RegionAllocMapDom.ShapeB i.1)
    (hcanon : ∀ Pre : Lcmd,
      (Pre = [] ∨ Pre = arrBasePins a
        (regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code r.res) []
          (resAliasOf none (some a.outArg) ts r.res))) →
      canonicalizeMemrefThread (Pre
        ++ ((regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code r.res)
            []
          (resAliasOf none (some a.outArg) ts r.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩]))
      = Pre ++ ((regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code
          r.res) []
          (resAliasOf none (some a.outArg) ts r.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩])) :
    ∃ Pre Suf : Lcmd, regionAllocBody a nArgs ts r = Pre
        ++ (regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code r.res)
            []
          (resAliasOf none (some a.outArg) ts r.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ Suf
      ∧ ∀ w, ts = [.reg w] → ∀ z ∈ (r.res.map JasminLsemWidthN.operandName).head?.toList,
          ∃ li ∈ Suf, TouchW z li.li_i := by
  have hacS : ∀ i ∈ regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code
      r.res) []
          (resAliasOf none (some a.outArg) ts r.res),
      RegionAllocMapDom.ShapeB i.1 := by
    refine RegionAllocMapDom.shapeB_regionAllocCode fun i hi => ?_
    rcases List.mem_append.mp hi with hi | hi
    · exact hr i hi
    · exact RegionAllocMapDom.shapeB_regionLprogCopy a ts r.code r.res i hi
  have hbody : ∀ i ∈ (regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts
      r.code r.res)
      [] (resAliasOf none (some a.outArg) ts r.res)).map (fun i => (⟨0, i.1⟩ : Linstr))
        ++ [⟨0, .Lret⟩],
      RegionAllocMapDom.ShapeB i.li_i := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      exact hacS j hj
    · rw [List.mem_singleton.mp hi]
      exact RegionAllocMapDom.shapeB_nonLopn (fun _ _ _ e => by cases e) (fun _ _ e => by cases e)
  unfold RegionAllocMapAlign.regionAllocBody
  dsimp only
  split
  · have hc0 := hcanon [] (Or.inl rfl)
    simp only [List.nil_append] at hc0
    rw [RegionAllocMapDom.expandCallShadows_of_shapeB hbody, hc0]
    refine ⟨[⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
      ((List.range nArgs).map fun j => (.reg (argName j) : LOperand))⟩],
      [⟨0, .Lret⟩] ++ resLivePin true [] (r.res.map JasminLsemWidthN.operandName),
      by simp only [List.append_assoc], fun w _ z hz => ?_⟩
    cases hh : (r.res.map JasminLsemWidthN.operandName).head? with
    | none => rw [hh] at hz; cases hz
    | some rn =>
      rw [hh, Option.toList_some, List.mem_singleton] at hz
      subst hz
      refine ⟨⟨0, .Lopn [.reg "%livepin"] "LIVEPIN" [.reg z]⟩, ?_,
        ⟨_, _, _, rfl, Or.inr (by simp [LOperand.srcRegNames])⟩⟩
      simp [resLivePin, hh]
  · rename_i hts
    refine ⟨(if a.abiArgs.length ≥ 4 then
        [⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
          ((List.range a.abiArgs.length).map fun j => (.reg (argName j) : LOperand))⟩]
       else []) ++ arrBasePins a
        (regionAllocCode (allocKeep ts r.res) (r.code ++ regionLprogCopy a none ts r.code r.res) []
          (resAliasOf none (some a.outArg) ts r.res)),
      [⟨0, .Lret⟩], ?_, fun w hw => absurd hw (hts _)⟩
    rw [hcanon _ (Or.inr rfl)]
    simp only [List.append_assoc]

/-! ## 4. The cover condition -/

section CoverKeep

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (findLabelMem IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames regDefs
  jumpLabel?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.ToLprogFaithfulRAInterference (LiveAt)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapComplete
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapAlign
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapClose
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (srcOf argPairs argBind)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat (allocPrep localOkK localOk localNames
  localGo carrySplit carrySplitSegs carrySplitGo carrySite? carryMov CarrySeg rematReach
  rematReachSegs ReachSegW InstrFix OpFix TiedRen exposedNames fixedNames expStep freshBase
  regIdx? bodyName idxPin CarrySegB
  forall₂_carrySplitGoB withIdxReg idxReg? renameDst opRegNames dstReads)
open CatCrypt.Crypto.SecureCompilation.X86Backend.AllocCheck.LcmdCFG (cfgOf isLeader CFG isTermR
  isLabelR)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (build_blk blockAt_some
  leaderStarts_get isLeader_toArray)

/-- A hardware register name is no body register name. -/
theorem regIdx?_of_mem_hwRegNames {n : String} (h : n ∈ hwRegNames) : regIdx? n = none := by
  exact (by simp [hwRegNames, gpRegNames, sysvSseArgRegs, reloadScratch, reloadScratch2,
    regIdx?] : ∀ m ∈ hwRegNames, regIdx? m = none) n h

/-- The source of a hardware register name is no body register name. -/
theorem regIdx?_srcOf_of_hw {n : String} (h : isHwRegName n = true) :
    regIdx? (srcOf n) = none := by
  unfold srcOf
  split
  · simp [regIdx?, JasminLsemAddrImage.slotOfReg]
  · exact regIdx?_of_mem_hwRegNames (by simpa [isHwRegName] using h)

/-- The coalesced code of the allocation has no call shadow when the code has the shape
    `ShapeB`. -/
theorem shadowCall?_allocCo_of_shapeB {a : AbiNames} {t : JasminTy}
    {code : List LinstrRM} {res : List LOperand}
    (hr : ∀ i ∈ code, RegionAllocMapDom.ShapeB i.1) :
    ∀ i ∈ allocCo a t code res, LprogIsa.shadowCall? i.1 = none := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  refine RegionAllocMapDom.shadowCall?_of_shapeB (RegionAllocMapDom.shapeB_renArr _ ?_)
  rcases List.mem_append.mp hj with hj | hj
  · exact hr j hj
  · exact RegionAllocMapDom.shapeB_regionLprogCopy a [t] code res j hj

/-- **The certified body holds the passes `allocPrep` of the back-edge pins of the pinned
    coalesced code** (`regionAllocBody_split_prep`): `regionAllocBody_split` at one result type
    `t`, with the code given to the allocation unfolded and a suffix that touches every name of
    `allocOuts t r.res`. -/
theorem regionAllocBody_split_prep (a : AbiNames) (nArgs : Nat) (t : JasminTy)
    (r : ExportRegions.Exported)
    (hr : ∀ i ∈ r.code, RegionAllocMapDom.ShapeB i.1)
    (hcanon : ∀ Pre : Lcmd,
      (Pre = [] ∨ Pre = arrBasePins a
        (regionAllocCode (allocKeep [t] r.res) (r.code ++ regionLprogCopy a none [t] r.code r.res)
            []
          (resAliasOf none (some a.outArg) [t] r.res))) →
      canonicalizeMemrefThread (Pre
        ++ ((regionAllocCode (allocKeep [t] r.res) (r.code ++ regionLprogCopy a none [t] r.code
            r.res) []
          (resAliasOf none (some a.outArg) [t] r.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩]))
      = Pre ++ ((regionAllocCode (allocKeep [t] r.res) (r.code ++ regionLprogCopy a none [t] r.code
          r.res) []
          (resAliasOf none (some a.outArg) [t] r.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩])) :
    ∃ Pre Suf : Lcmd, regionAllocBody a nArgs [t] r = Pre
        ++ (allocPrep (allocOuts t r.res)
          (backEdgePins (pinSelfMoves (allocCo a t r.code r.res)))).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ Suf
      ∧ ∀ z ∈ allocOuts t r.res, ∃ li ∈ Suf, TouchW z li.li_i := by
  obtain ⟨Pre, Suf, hBeq, hSuf⟩ := regionAllocBody_split a nArgs [t] r hr hcanon
  refine ⟨Pre, Suf, hBeq, fun z hz => ?_⟩
  cases t with
  | reg w => exact hSuf w rfl z hz
  | _ => simp [allocOuts] at hz

/-! ### Segments -/

section Segs

variable {β γ : Type}

/-- The start of the segment `j` in the flattened segments. -/
def segStart (segs : List (List β)) (j : Nat) : Nat := (segs.take j).flatten.length

/-- The start of the next segment is the start of a segment plus its length. -/
theorem segStart_succ {segs : List (List β)} {j : Nat} {s : List β} (hs : segs[j]? = some s) :
    segStart segs (j + 1) = segStart segs j + s.length := by
  simp [segStart, List.take_add_one, hs]

/-- The element `t` of the segment `j` is the element at `segStart segs j + t` of the
    flattened segments. -/
theorem getElem?_flatten_segStart {segs : List (List β)} {j t : Nat} {s : List β}
    (hs : segs[j]? = some s) (ht : t < s.length) :
    segs.flatten[segStart segs j + t]? = s[t]? := by
  have hsplit : segs = segs.take j ++ s :: segs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j segs]
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hs).1,
      (List.getElem?_eq_some_iff.mp hs).2]
  have hf : segs.flatten = (segs.take j).flatten ++ (s ++ (segs.drop (j + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons]
  rw [hf, segStart,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

/-- `segStart` is monotone. -/
theorem segStart_mono (segs : List (List β)) {j j' : Nat} (h : j ≤ j') :
    segStart segs j ≤ segStart segs j' := by
  unfold segStart
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [List.take_add]

/-- With non-empty segments, `segStart` is strictly monotone up to the number of segments. -/
theorem segStart_lt {segs : List (List β)} (hne : ∀ s ∈ segs, s ≠ []) {j j' : Nat}
    (h : j < j') (h' : j' ≤ segs.length) : segStart segs j < segStart segs j' := by
  obtain ⟨s, hs⟩ : ∃ s, segs[j]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have h1 := segStart_succ hs
  have h2 := segStart_mono segs (show j + 1 ≤ j' by omega)
  have h3 : s ≠ [] := hne s (List.mem_of_getElem? hs)
  have h4 : 0 < s.length := List.length_pos_iff.mpr h3
  omega

/-- The start of the end is the length of the flattened segments. -/
theorem segStart_length (segs : List (List β)) :
    segStart segs segs.length = segs.flatten.length := by
  simp [segStart]

/-- The element at a position of the left list of `List.Forall₂ R` is related to the element at
    the same position of the right list. -/
theorem forall₂_getElem?_left {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') {j : Nat} {a : β} (ha : l[j]? = some a) :
    ∃ b, l'[j]? = some b ∧ R a b := by
  induction h generalizing j with
  | nil => simp at ha
  | cons hr _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢
      subst ha
      exact ⟨_, rfl, hr⟩
    | succ j => simpa using ih (by simpa using ha)

end Segs

/-! ### Touches through the passes -/

/-- A touch of an instruction is a touch of an element of its segment of `carrySplit`. -/
theorem touchW_carrySeg {i : LinstrRM} {s : List LinstrRM} (h : CarrySeg i s) {n : String}
    (ht : TouchW n i.1) : ∃ (t : Nat) (c : LinstrRM), s[t]? = some c ∧ TouchW n c.1 := by
  rcases h with rfl | ⟨x, ss, m, hi, rfl⟩
  · exact ⟨0, i, rfl, ht⟩
  · obtain ⟨ds, o, ss', hw, hn⟩ := ht
    rw [hi] at hw
    simp only [LinstrR.Lopn.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    rcases hn with hn | hn
    · refine ⟨1, carryMov x (bodyName m), rfl, ⟨_, _, _, rfl, Or.inl ?_⟩⟩
      simpa [LOperand.regName?] using hn
    · exact ⟨0, _, rfl, ⟨_, _, _, rfl, Or.inr hn⟩⟩

/-- A touch of a name the renaming keeps is a touch of the renamed instruction. -/
theorem touchW_instrFix {F : String → Prop} {i j : LinstrRM} (h : InstrFix F i j) {n : String}
    (hF : F n) (ht : TouchW n i.1) : TouchW n j.1 := by
  obtain ⟨ds, o, ss, hw, hn⟩ := ht
  simp only [InstrFix, hw] at h
  obtain ⟨ds', ss', rfl, hd, hs⟩ := h
  refine ⟨ds', o, ss', rfl, ?_⟩
  rcases hn with hn | hn
  · left
    cases hd with
    | nil => simp at hn
    | cons hop _ => cases hop <;> simp_all [LOperand.regName?]
  · right
    obtain ⟨op, hop, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hop
    obtain ⟨op', hq', hr⟩ := forall₂_getElem?_left hs hq
    refine List.mem_flatMap.mpr ⟨op', List.mem_of_getElem? hq', ?_⟩
    cases hr <;> grind [LOperand.srcRegNames]

/-- A touch of an instruction is a touch of an element of its segment of `rematReach`. -/
theorem touchW_reachSegW {L : List LinstrRM} {i : LinstrRM} {s : List LinstrRM}
    (h : ReachSegW L i s) {n : String} (ht : TouchW n i.1) :
    ∃ (t : Nat) (c : LinstrRM), s[t]? = some c ∧ TouchW n c.1 := by
  rcases h with rfl | ⟨x, d, m, hx, -, -, -, rfl⟩
  · exact ⟨0, i, rfl, ht⟩
  · obtain ⟨ds, o, ss, hw, hn⟩ := ht
    by_cases hnx : n = x
    · subst hnx
      exact ⟨2, idxPin n, rfl, ⟨_, _, _, rfl, Or.inr (by simp [LOperand.srcRegNames])⟩⟩
    · rw [hw] at hx
      obtain ⟨b, s, rest, rfl⟩ : ∃ b s rest, ss = .arrIdx b x s :: rest := by
        unfold idxReg? at hx
        split at hx <;> (try split_ifs at hx) <;> simp_all
      refine ⟨1, (withIdxReg (bodyName m) i.1, i.2), rfl, ?_⟩
      rw [hw]
      refine ⟨ds, o, _, rfl, ?_⟩
      simp_all [LOperand.srcRegNames]
      grind

/-- **Leaf T.** The touches of a name the passes do not rename, segment by segment: `lo j` is
    the first position of the segment of the instruction `j`. -/
theorem touches_allocPrep (keep : List String) (A : List LinstrRM) :
    ∃ lo : Nat → Nat, (∀ j j', j < j' → j' ≤ A.length → lo j < lo j')
      ∧ lo A.length = (allocPrep keep A).length
      ∧ ∀ j i n, A[j]? = some i → TouchW n i.1 → localOkK keep (carrySplit A) n = false →
        ∃ q i', lo j ≤ q ∧ q < lo (j + 1) ∧ (allocPrep keep A)[q]? = some i'
          ∧ TouchW n i'.1 := by
  set S1 := carrySplitSegs A 16 with hS1
  have h1 : List.Forall₂ CarrySeg A S1 := RegionRemat.forall₂_carrySplitSegs A 16
  set C1 := carrySplit A with hC1def
  have hC1 : C1 = S1.flatten := rfl
  set L := localNames keep C1 with hLdef
  have h2 : List.Forall₂
      (fun i j => InstrFix (fun n => localOkK keep C1 n = false) i j ∧ TiedRen i j) C1 L := by
    rw [hLdef, localNames]
    exact RegionRemat.forall₂_localGo_fix (fun n h hF => by simp_all) _ _ _ _
      (RegionRemat.frozen_empty _)
  set S2 := rematReachSegs L with hS2
  have h3 : List.Forall₂ (ReachSegW L) L S2 := RegionRemat.forall₂_rematReachSegsW L
  have hP : allocPrep keep A = S2.flatten := rfl
  have hne1 : ∀ s ∈ S1, s ≠ [] := by
    intro s hs
    obtain ⟨i, -, hc⟩ := RegionRemat.exists_mem_of_forall₂ h1 hs
    rcases hc with rfl | ⟨_, _, _, _, rfl⟩ <;> simp
  have hne2 : ∀ s ∈ S2, s ≠ [] := by
    intro s hs
    obtain ⟨i, -, hc⟩ := RegionRemat.exists_mem_of_forall₂ h3 hs
    rcases hc with rfl | ⟨_, _, _, _, _, _, _, rfl⟩ <;> simp
  have hl1 : S1.length = A.length := h1.length_eq.symm
  have hl2 : L.length = C1.length := h2.length_eq.symm
  have hl3 : S2.length = L.length := h3.length_eq.symm
  have hfl1 : S1.flatten.length = S2.length := by rw [← hC1, hl3, hl2]
  refine ⟨fun j => segStart S2 (segStart S1 j), ?_, ?_, ?_⟩
  · intro j j' h h'
    have ha := segStart_lt hne1 h (by omega)
    have hb := segStart_mono S1 (show j' ≤ S1.length by omega)
    rw [segStart_length] at hb
    exact segStart_lt hne2 ha (by omega)
  · change segStart S2 (segStart S1 A.length) = (allocPrep keep A).length
    rw [← hl1, segStart_length, hfl1, segStart_length, hP]
  · intro j i n hj ht hk
    obtain ⟨s1, hs1, hc⟩ := forall₂_getElem?_left h1 hj
    obtain ⟨t, c, hct, htc⟩ := touchW_carrySeg hc ht
    have htl : t < s1.length := (List.getElem?_eq_some_iff.mp hct).1
    have hC1c : C1[segStart S1 j + t]? = some c := by
      rw [hC1, getElem?_flatten_segStart hs1 htl, hct]
    obtain ⟨c', hc', hfx, -⟩ := forall₂_getElem?_left h2 hC1c
    have htc' := touchW_instrFix hfx hk htc
    obtain ⟨s2, hs2, hr⟩ := forall₂_getElem?_left h3 hc'
    obtain ⟨t2, c2, hct2, htc2⟩ := touchW_reachSegW hr htc'
    have ht2l : t2 < s2.length := (List.getElem?_eq_some_iff.mp hct2).1
    have e1 := segStart_succ hs1
    have e2 := segStart_succ hs2
    have m1 := segStart_mono S2 (show segStart S1 j ≤ segStart S1 j + t by omega)
    have m2 := segStart_mono S2 (show segStart S1 j + t + 1 ≤ segStart S1 (j + 1) by omega)
    refine ⟨segStart S2 (segStart S1 j + t) + t2, c2, ?_, ?_, ?_, htc2⟩
    · beta_reduce
      omega
    · beta_reduce
      omega
    rw [hP, getElem?_flatten_segStart hs2 ht2l, hct2]

/-! ### Touches behind a position and before a write -/

/-- The position in `backEdgePins P` of the position `k` of `P`. -/
abbrev bp (P : List LinstrRM) (k : Nat) : Nat := insPos (bePre (liveRegTab P []) P) P 0 k

/-- **Leaf F.** A name live after the position `k` of `P` is read after the code or touched in
    `backEdgePins P` behind the image of `k` (the forward part of `liveAt_hull`). -/
theorem fwd_touch_backEdgePins {P : List LinstrRM} {O : List String} {k : Nat}
    {y : String} (hy : PLiveR P O (k + 1) y) :
    y ∈ O ∨ ∃ jA iA, bp P k < jA ∧ (backEdgePins P)[jA]? = some iA ∧ TouchW y iA.1 := by
  have hac : backEdgePins P = insBefore (bePre (liveRegTab P []) P) P 0 :=
    backEdgePins_eq_insBefore P
  rcases pLiveR_or_outs hy with h | h
  · right
    rcases liveRegTab_fwd (liveRegTab_stable P []) (mem_liveRegTab_iff.mpr h) with
      ⟨j, i', hj, hi', hu⟩ | ⟨j, i', l, p, hj, hi', hl, -, -, ns, hpin, hns⟩
    · have hjl : j < P.length := (List.getElem?_eq_some_iff.mp hi').1
      refine ⟨bp P j, i', insPos_lt (ins := bePre (liveRegTab P []) P) P 0
        (show k < j by omega) hjl.le, ?_, touchW_of_useNames hu⟩
      rw [hac, getElem?_insPos P 0 j hjl, hi']
    · have hbe : bePre (liveRegTab P []) P j i'
          = [(.Lopn [.reg "%livepin"] "LIVEPIN" (ns.map LOperand.reg), .reg none)] := by
        rw [← hpin]
        obtain ⟨w, tg⟩ := i'
        cases w <;> simp_all [bePre, jumpLabel?]
      obtain ⟨b, hb1, hb2, hb3⟩ :=
        insBefore_pre (ins := bePre (liveRegTab P []) P) P 0 j i' hi'
      rw [Nat.zero_add, hbe] at hb1 hb2
      have hb0 := hb2 0 (by simp)
      have hkb := hb3 k (by omega)
      refine ⟨b, (.Lopn [.reg "%livepin"] "LIVEPIN" (ns.map LOperand.reg), .reg none), hkb, ?_,
        ⟨_, _, _, rfl, Or.inr ?_⟩⟩
      · rw [Nat.add_zero] at hb0
        rw [hac, hb0]
        rfl
      · simpa [List.flatMap_map, LOperand.srcRegNames] using hns
  · exact Or.inl h

/-- An instruction of the shape `CoShape` writes at most one register name. -/
theorem regDefs_eq_of_coShape {i : LinstrRM} (hc : CoShape i) {x y : String}
    (hx : x ∈ regDefs i) (hy : y ∈ regDefs i) : x = y := by
  have hsx : x ∈ defNames i.1 := by
    unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hx
    split_ifs at hx <;> simp_all
  have hsy : y ∈ defNames i.1 := by
    unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hy
    split_ifs at hy <;> simp_all
  obtain ⟨w, tag⟩ := i
  cases w with
  | Lopn ds o ss =>
    obtain ⟨x', rfl⟩ := hc.2.2 ds o ss rfl
    simp only [defNames, JasminLsemExportRewrites.opNames, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_singleton] at hsx hsy
    rw [hsx, hsy]
  | _ => simp [defNames] at hsx

/-- **Leaf B.** A name live after a write of another name is touched strictly before the
    write, or live at the start. -/
theorem touch_lt_or_live {L : List LinstrRM} {outs : List String} {y x : String} {n m : Nat}
    {i : LinstrRM} (hL : ∀ q, q < m + 1 → ∃ i, L[n + q]? = some i ∧ CoShape i)
    (hi : L[n + m]? = some i) (hx : x ∈ regDefs i) (hyx : y ≠ x)
    (hy : PLiveR L outs (n + m + 1) y) :
    (∃ q i', q < m ∧ L[n + q]? = some i' ∧ TouchW y i'.1) ∨ PLiveR L outs n y := by
  obtain ⟨i0, hi0, hc⟩ := hL m (by omega)
  rw [hi] at hi0
  obtain rfl := Option.some.inj hi0
  have hm : PLiveR L outs (n + m) y := by
    by_cases hu : y ∈ useNames i.1
    · exact .read hi hu
    · exact .next hi hc.1 (fun _ _ _ _ hd => hyx (regDefs_eq_of_coShape hc hd hx)) hy
  exact touch_or_live m (fun q hq => hL q (by omega)) hm

/-! ### The names the merge keeps are not renamed -/

/-- The name `y` is read at the position `p` of `L` and written at no position from `s` to `p`,
    and `s` is the start of `L` or follows an instruction that is no `Lopn`. -/
def ExpoP (L : List LinstrRM) (y : String) : Prop :=
  ∃ s p i, s ≤ p ∧ L[p]? = some i ∧ y ∈ Haxc.regReads i.1
    ∧ (∀ q j, s ≤ q → q < p → L[q]? = some j → y ∉ Haxc.regWrites j.1)
    ∧ (s = 0 ∨ ∃ j, L[s - 1]? = some j ∧ ¬ IsLopn j)

/-- The written set of `expStep` after an instruction that is no `Lopn` is empty. -/
theorem expStep_snd_of_not_lopn {st : Std.HashSet String × Std.HashSet String} {i : LinstrRM}
    (h : ¬ IsLopn i) : (expStep st i).2 = {} := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss => exact absurd ⟨ds, o, ss, rfl⟩ h
  | _ => rfl

/-- A name no instruction of `M` writes stays out of the written set of `expStep`. -/
theorem not_mem_foldl_expStep_snd {y : String} : ∀ (M : List LinstrRM)
    (st : Std.HashSet String × Std.HashSet String),
    (∀ j ∈ M, y ∉ Haxc.regWrites j.1) → y ∉ st.2 → y ∉ (M.foldl expStep st).2
  | [], _, _, h => h
  | j :: M, st, hM, h => by
    refine not_mem_foldl_expStep_snd M _ (fun j' hj' => hM j' (List.mem_cons_of_mem _ hj')) ?_
    have hj := hM j List.mem_cons_self
    obtain ⟨w, t⟩ := j
    unfold expStep
    cases w with
    | Lopn ds o ss =>
      simp only
      rw [RegionRemat.mem_foldl_insReg]
      rintro (h' | h')
      · exact h h'
      · exact hj (by simp only [Haxc.regWrites, List.mem_flatMap]; exact ⟨_, h', by simp⟩)
    | _ => simp

/-- A name an instruction reads, outside the written set, enters the exposed set of
    `expStep`. -/
theorem mem_expStep_fst {st : Std.HashSet String × Std.HashSet String} {i : LinstrRM}
    {y : String} (hr : y ∈ Haxc.regReads i.1) (hw : y ∉ st.2) : y ∈ (expStep st i).1 := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    unfold expStep
    simp only
    rw [RegionRemat.mem_foldl_insRd]
    refine Or.inr ⟨?_, hw⟩
    simp only [Haxc.regReads, List.mem_append, List.mem_flatMap] at hr ⊢
    rcases hr with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
    · exact Or.inl ⟨a, ha, by cases a <;> simp_all [opRegNames]⟩
    · exact Or.inr ⟨a, ha, by cases a <;> simp_all [dstReads]⟩
  | _ => simp [Haxc.regReads] at hr

/-- **Leaf K, the fold.** A name read before it is written in a block of the code is a name
    of `exposedNames`. -/
theorem mem_exposedNames_of_expoP {L : List LinstrRM} {y : String} (h : ExpoP L y) :
    y ∈ exposedNames L := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := h
  have hpl : p < L.length := (List.getElem?_eq_some_iff.mp hp).1
  have hL : L = (L.take s ++ (L.drop s).take (p - s)) ++ i :: L.drop (p + 1) := by
    have hi : L[p] = i := (List.getElem?_eq_some_iff.mp hp).2
    rw [← List.take_add, Nat.add_sub_cancel' hsp, ← hi, ← List.drop_eq_getElem_cons hpl,
      List.take_append_drop]
  have h0 : y ∉ ((L.take s).foldl expStep ({}, {})).2 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    rcases hs with hs | ⟨j, hj, hnl⟩
    · omega
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hs1 : L.take (t + 1) = L.take t ++ [j] := by
      simp only [Nat.add_sub_cancel] at hj
      simp [List.take_add_one, hj]
    rw [hs1, List.foldl_append, List.foldl_cons, List.foldl_nil, expStep_snd_of_not_lopn hnl]
    simp
  have h1 : y ∉ (((L.drop s).take (p - s)).foldl expStep
      ((L.take s).foldl expStep ({}, {}))).2 := by
    refine not_mem_foldl_expStep_snd _ _ ?_ h0
    intro j hj
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hj
    have hq' : q < p - s ∧ L[s + q]? = some j := by
      simp only [List.getElem?_take, List.getElem?_drop] at hq
      split_ifs at hq with hlt
      exact ⟨hlt, hq⟩
    exact hw (s + q) j (by omega) (by omega) hq'.2
  unfold exposedNames
  rw [hL, List.foldl_append, List.foldl_append, List.foldl_cons]
  exact RegionRemat.mem_foldl_expStep _ _ (mem_expStep_fst hr h1)

/-- The start of the segment `k + 1` of a segment list with a head segment. -/
theorem segStart_cons_succ {β : Type} (a : List β) (segs : List (List β)) (k : Nat) :
    segStart (a :: segs) (k + 1) = a.length + segStart segs k := by
  simp [segStart]

/-- A position of the flattened segments lies in some segment. -/
theorem exists_seg_of_lt {β : Type} : ∀ (segs : List (List β)) (q : Nat),
    q < segs.flatten.length →
    ∃ k sk t, segs[k]? = some sk ∧ t < sk.length ∧ q = segStart segs k + t
  | [], q, h => by simp at h
  | a :: segs, q, h => by
    by_cases hq : q < a.length
    · exact ⟨0, a, q, rfl, hq, by simp [segStart]⟩
    · obtain ⟨k, sk, t, hk, ht, he⟩ := exists_seg_of_lt segs (q - a.length)
        (by simp at h; grind)
      exact ⟨k + 1, sk, t, by simpa using hk, ht, by rw [segStart_cons_succ]; omega⟩

/-- The conditions on one segment under which `ExpoP` passes to the flattened segments: the
    segment is not empty, ends with an instruction that is no `Lopn` as its instruction does,
    writes `y` only where its instruction does, and reads `y` before writing it where its
    instruction reads `y`. -/
def SegOK (y : String) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s ≠ [] ∧ (¬ IsLopn i → s.getLast? = some i)
    ∧ (∀ j ∈ s, y ∈ Haxc.regWrites j.1 → y ∈ Haxc.regWrites i.1)
    ∧ (y ∈ Haxc.regReads i.1 → ∃ (t : Nat) (j : LinstrRM), s[t]? = some j
      ∧ y ∈ Haxc.regReads j.1
      ∧ ∀ (t' : Nat) (j' : LinstrRM), t' < t → s[t']? = some j' → y ∉ Haxc.regWrites j'.1)

/-- **Leaf K, the transport.** `ExpoP` passes to a segmented rewrite whose segments satisfy
    `SegOK`. -/
theorem expoP_flatten {R : LinstrRM → List LinstrRM → Prop} {L : List LinstrRM}
    {segs : List (List LinstrRM)} (h : List.Forall₂ R L segs) {y : String}
    (hR : ∀ i s, i ∈ L → R i s → SegOK y i s) (hE : ExpoP L y) : ExpoP segs.flatten y := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := hE
  have hlen : segs.length = L.length := h.length_eq.symm
  have hseg : ∀ (k : Nat) (ik : LinstrRM), L[k]? = some ik →
      ∃ sk, segs[k]? = some sk ∧ SegOK y ik sk := by
    intro k ik hk
    obtain ⟨sk, hsk, hR'⟩ := forall₂_getElem?_left h hk
    exact ⟨sk, hsk, hR ik sk (List.mem_of_getElem? hk) hR'⟩
  have hseg' : ∀ (k : Nat) (sk : List LinstrRM), segs[k]? = some sk →
      ∃ ik, L[k]? = some ik ∧ SegOK y ik sk := by
    intro k sk hk
    have hkl : k < L.length := hlen ▸ (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨sk', hsk', hok⟩ := hseg k _ (List.getElem?_eq_getElem hkl)
    rw [hk] at hsk'
    cases hsk'
    exact ⟨_, List.getElem?_eq_getElem hkl, hok⟩
  obtain ⟨sp, hsp', hokp⟩ := hseg p i hp
  obtain ⟨t, j, hjt, hjr, hjw⟩ := hokp.2.2.2 hr
  have htl : t < sp.length := (List.getElem?_eq_some_iff.mp hjt).1
  refine ⟨segStart segs s, segStart segs p + t, j, ?_, ?_, hjr, ?_, ?_⟩
  · have := segStart_mono segs hsp
    omega
  · rw [getElem?_flatten_segStart hsp' htl, hjt]
  · intro q' j' hq1 hq2 hq'
    obtain ⟨k, sk, t', hk, ht', rfl⟩ :=
      exists_seg_of_lt segs q' (List.getElem?_eq_some_iff.mp hq').1
    rw [getElem?_flatten_segStart hk ht'] at hq'
    obtain ⟨ik, hik, hok⟩ := hseg' k sk hk
    have hks : s ≤ k := by
      by_contra hc
      have h1 := segStart_succ hk
      have h2 := segStart_mono segs (show k + 1 ≤ s by omega)
      omega
    have hkp : k ≤ p := by
      by_contra hc
      have h1 := segStart_succ hsp'
      have h2 := segStart_mono segs (show p + 1 ≤ k by omega)
      omega
    rcases Nat.lt_or_eq_of_le hkp with hkp | hkp
    · intro hy
      exact hw k ik hks hkp hik (hok.2.2.1 j' (List.mem_of_getElem? hq') hy)
    · subst hkp
      obtain rfl : sk = sp := Option.some.inj (hk.symm.trans hsp')
      exact hjw t' j' (by omega) hq'
  · by_cases hs0 : s = 0
    · left
      simp [hs0, segStart]
    right
    rcases hs with hs | ⟨j0, hj0, hnl⟩
    · exact absurd hs hs0
    obtain ⟨sk, hsk, hok⟩ := hseg (s - 1) j0 hj0
    have hlast := hok.2.1 hnl
    have hskl : 0 < sk.length := List.length_pos_iff.mpr hok.1
    have h1 := segStart_succ hsk
    rw [show s - 1 + 1 = s by omega] at h1
    refine ⟨j0, ?_, hnl⟩
    rw [show segStart segs s - 1 = segStart segs (s - 1) + (sk.length - 1) by omega,
      getElem?_flatten_segStart hsk (by omega), ← List.getLast?_eq_getElem?, hlast]

/-- `ExpoP` passes to a code of the same length whose instruction at each position writes `y`
    only where the instruction of the code does, reads `y` where it does, and is no `Lopn`
    only where it is not. -/
theorem expoP_of_pointwise {L L' : List LinstrRM} {y : String} (hlen : L'.length = L.length)
    (hpt : ∀ (k : Nat) (i' : LinstrRM), L'[k]? = some i' → ∃ i, L[k]? = some i ∧
      (y ∈ Haxc.regWrites i'.1 → y ∈ Haxc.regWrites i.1) ∧
      (y ∈ Haxc.regReads i.1 → y ∈ Haxc.regReads i'.1) ∧ (¬ IsLopn i → ¬ IsLopn i'))
    (h : ExpoP L y) : ExpoP L' y := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := h
  have hpl : p < L'.length := hlen ▸ (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨i0, hi0, -, hrd, -⟩ := hpt p _ (List.getElem?_eq_getElem hpl)
  rw [hp] at hi0
  cases hi0
  refine ⟨s, p, _, hsp, List.getElem?_eq_getElem hpl, hrd hr, ?_, ?_⟩
  · intro q j' hq1 hq2 hq hy
    obtain ⟨j, hj, hwr, -, -⟩ := hpt q j' hq
    exact hw q j hq1 hq2 hj (hwr hy)
  · rcases hs with hs | ⟨j, hj, hnl⟩
    · exact Or.inl hs
    have hsl : s - 1 < L'.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨j0, hj0, -, -, hl⟩ := hpt (s - 1) _ (List.getElem?_eq_getElem hsl)
    rw [hj] at hj0
    cases hj0
    exact Or.inr ⟨_, List.getElem?_eq_getElem hsl, hl hnl⟩

/-- A segment of instructions none of which writes `y`, followed by the instruction `i`,
    satisfies `SegOK`. -/
theorem segOK_of_pre {y : String} {i : LinstrRM} {pre : List LinstrRM}
    (hpre : ∀ j ∈ pre, y ∉ Haxc.regWrites j.1) : SegOK y i (pre ++ [i]) := by
  refine ⟨by simp, fun _ => by simp, ?_, fun hr => ⟨pre.length, i, by simp, hr, ?_⟩⟩
  · intro j hj hy
    rcases List.mem_append.mp hj with hj | hj
    · exact absurd hy (hpre j hj)
    · rw [List.mem_singleton.mp hj] at hy
      exact hy
  · intro t' j' ht' hj'
    rw [List.getElem?_append_left ht'] at hj'
    exact hpre j' (List.mem_of_getElem? hj')

/-- The code with instructions inserted before its instructions is the flattening of segments,
    each the inserted instructions followed by the instruction. -/
theorem exists_segs_insBefore (ins : Nat → LinstrRM → List LinstrRM) :
    ∀ (C : List LinstrRM) (n : Nat), ∃ segs : List (List LinstrRM),
      insBefore ins C n = segs.flatten ∧
        List.Forall₂ (fun i s => ∃ k, s = ins k i ++ [i]) C segs := by
  intro C
  induction C with
  | nil => exact fun _ => ⟨[], rfl, .nil⟩
  | cons i C ih =>
    intro n
    obtain ⟨segs, he, hf⟩ := ih (n + 1)
    exact ⟨(ins n i ++ [i]) :: segs, by simp [insBefore, he], .cons ⟨n, rfl⟩ hf⟩

/-- The index of the body register name `r<m>` is `m`. -/
theorem regIdx?_bodyName (m : Nat) : regIdx? (bodyName m) = some m := by
  have := charsToNat?_toString_toList m
  simp_all [regIdx?, bodyName, strDropToNat?]

/-- `ExpoP` passes to the code with its self-moves pinned. -/
theorem expoP_pinSelfMoves {C : List LinstrRM} {y : String} (hy : y ≠ "%livepin")
    (h : ExpoP C y) : ExpoP (pinSelfMoves C) y := by
  refine expoP_of_pointwise (length_pinSelfMoves C) (fun k i' hk => ?_) h
  obtain ⟨i, hi, hc⟩ := getElem?_pinSelfMoves C k i' hk
  refine ⟨i, hi, ?_⟩
  rcases hc with rfl | ⟨t, a, z, sc, w, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨id, id, id⟩
  · refine ⟨?_, ?_, fun h => absurd ⟨_, _, _, rfl⟩ h⟩
    · simp [selfPinLoad, Haxc.regWrites]
    · simp only [selfPinLoad, Haxc.regReads]
      grind
  · refine ⟨?_, ?_, fun h => absurd ⟨_, _, _, rfl⟩ h⟩
    · simp only [selfPinStore, Haxc.regWrites]
      grind
    · simp only [selfPinStore, Haxc.regReads]
      grind

/-- `ExpoP` passes to the code with its back-edge pins. -/
theorem expoP_backEdgePins {C : List LinstrRM} {y : String} (hy : y ≠ "%livepin")
    (h : ExpoP C y) : ExpoP (backEdgePins C) y := by
  have hins : ∀ k i, ∀ j ∈ bePre (liveRegTab C []) C k i, y ∉ Haxc.regWrites j.1 := by
    intro k i j hj
    simp only [bePre, backEdgePin] at hj
    split at hj <;> (try split at hj) <;> (try split at hj) <;>
      simp_all [Haxc.regWrites]
  obtain ⟨segs, he, hf⟩ := exists_segs_insBefore (bePre (liveRegTab C []) C) C 0
  rw [backEdgePins_eq_insBefore, he]
  refine expoP_flatten hf (fun i s _ hR => ?_) h
  obtain ⟨k, rfl⟩ := hR
  exact segOK_of_pre (hins k i)

/-- `ExpoP` passes to `carrySplit`. -/
theorem expoP_carrySplit {C : List LinstrRM} {y : String} (h : ExpoP C y) :
    ExpoP (carrySplit C) y := by
  have hfresh : ∀ m, freshBase C ≤ m → y ≠ bodyName m := by
    obtain ⟨s, p, i, -, hp, hr, -, -⟩ := h
    rintro m hm rfl
    obtain ⟨w, t⟩ := i
    cases w with
    | Lopn ds o ss =>
      have hn : bodyName m ∈ (ds ++ ss).flatMap opRegNames := by
        simp only [Haxc.regReads, List.mem_append, List.mem_flatMap] at hr
        simp only [List.flatMap_append, List.mem_append, List.mem_flatMap]
        rcases hr with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
        · exact Or.inr ⟨a, ha, by cases a <;> simp_all [opRegNames]⟩
        · exact Or.inl ⟨a, ha, by cases a <;> simp_all [opRegNames]⟩
      have := RegionRemat.lt_freshBase (List.mem_of_getElem? hp) rfl hn (regIdx?_bodyName m)
      omega
    | _ => simp [Haxc.regReads] at hr
  unfold carrySplit carrySplitSegs
  refine expoP_flatten (forall₂_carrySplitGoB _ 16 0 C) (fun i s _ hR => ?_) h
  rcases hR with rfl | ⟨x, ss, m, hm, he, rfl⟩
  · exact segOK_of_pre (pre := []) (by simp)
  refine ⟨by simp, fun hnl => absurd ⟨_, _, _, he⟩ hnl, ?_, fun hr => ?_⟩
  · intro j hj hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp only [Haxc.regWrites, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton] at hy
      exact absurd hy (hfresh m hm)
    · simp only [carryMov, Haxc.regWrites, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_singleton] at hy
      rw [he, hy]
      simp [Haxc.regWrites]
  · refine ⟨0, _, rfl, ?_, fun t' _ ht' => by omega⟩
    rw [he] at hr
    simpa [Haxc.regReads] using hr

/-- A name of the first component of the fold of `regExposed` from `acc` is a name of `acc.1`,
    or is read at a position, is outside `acc.2`, and is written at no position before. -/
theorem exposed_of_mem_foldlK : ∀ (is : List LinstrR) (acc : List String × List String)
    {x : String},
    x ∈ (is.foldl (fun (acc : List String × List String) i =>
      (acc.1 ++ ((Haxc.regReads i).filter fun x => !acc.2.contains x && !acc.1.contains x
        ).eraseDups, acc.2 ++ Haxc.regWrites i)) acc).1 →
    x ∈ acc.1 ∨ ∃ (j : Nat) (i : LinstrR), is[j]? = some i ∧ x ∈ Haxc.regReads i ∧ x ∉ acc.2 ∧
      ∀ (m : Nat) (i' : LinstrR), m < j → is[m]? = some i' → x ∉ Haxc.regWrites i'
  | [], acc, x, h => .inl h
  | i :: is, acc, x, h => by
      rw [List.foldl_cons] at h
      rcases exposed_of_mem_foldlK is _ h with h1 | ⟨j, i', hj, hr, hw, hm⟩
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact .inl h1
        · right
          obtain ⟨hr, hf⟩ := List.mem_filter.mp (List.mem_eraseDups.mp h1)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
          refine ⟨0, i, rfl, hr, ?_, fun m _ hm => absurd hm (Nat.not_lt_zero _)⟩
          intro hx
          have hc := List.contains_iff_mem.mpr hx
          rw [hf.1] at hc
          cases hc
      · right
        simp only [List.mem_append, not_or] at hw
        refine ⟨j + 1, i', by simpa using hj, hr, hw.1, fun m i'' hmj hi'' => ?_⟩
        cases m with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi''
            subst hi''
            exact hw.2
        | succ m => exact hm m i'' (by omega) (by simpa using hi'')

/-- A name of `regExposed` of the instructions of `L` is read at a position of `L` and written
    at no position before it. -/
theorem exposed_of_mem_regExposedK {L : List LinstrRM} {x : String}
    (h : x ∈ regExposed (L.map Prod.fst)) :
    ∃ (t : Nat) (i : LinstrRM), L[t]? = some i ∧ x ∈ Haxc.regReads i.1 ∧
      ∀ (m : Nat) (j : LinstrRM), m < t → L[m]? = some j → x ∉ Haxc.regWrites j.1 := by
  unfold regExposed at h
  rcases exposed_of_mem_foldlK _ ([], []) h with h1 | ⟨t, i, ht, hr, -, hm⟩
  · simp at h1
  · grind

/-- The start of a block of the graph of a body is a leader of the body. -/
theorem isLeader_blk_start {wl : List LinstrR} {G : CFG} (hG : cfgOf wl = some G) {k : Nat}
    (hk : k < G.blocks.size) : isLeader wl.toArray (G.blk k).start = true := by
  have hb : X86Backend.AllocCheck.LcmdCFG.build wl.toArray = some G := by
    unfold cfgOf at hG
    grind
  obtain ⟨hsz, hblk⟩ := build_blk hb
  obtain ⟨e1, -⟩ := blockAt_some (hblk k hk)
  rw [e1]
  exact (leaderStarts_get _ (by omega)).2

/-- A name read at `st + t` and written at no position from the leader `st` of the code to
    before `st + t` satisfies `ExpoP`. -/
theorem expoP_of_leader {S : List LinstrRM} {y : String} {st t : Nat} {i : LinstrRM}
    (hL : isLeader (S.map Prod.fst).toArray st = true) (hi : S[st + t]? = some i)
    (hr : y ∈ Haxc.regReads i.1)
    (hw : ∀ m j, m < t → S[st + m]? = some j → y ∉ Haxc.regWrites j.1) : ExpoP S y := by
  by_cases hlab : ((S.map Prod.fst)[st]?.any isLabelR) = true
  · obtain ⟨l0, hl0, hlb⟩ : ∃ l0, S[st]? = some l0 ∧ isLabelR l0.1 = true := by
      grind
    have ht : t ≠ 0 := by
      rintro rfl
      simp only [Nat.add_zero, hl0, Option.some.injEq] at hi
      subst hi
      obtain ⟨w, m⟩ := l0
      cases w <;> simp_all [isLabelR, Haxc.regReads]
    have hnl : ¬ IsLopn l0 := by
      grind [IsLopn, isLabelR]
    have hw' : ∀ q j, st + 1 ≤ q → q < st + t → S[q]? = some j → y ∉ Haxc.regWrites j.1 := by
      intro q j h1 h2 hj
      exact hw (q - st) j (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])
    exact ⟨st + 1, st + t, i, by omega, hi, hr, hw', Or.inr ⟨l0, by simpa using hl0, hnl⟩⟩
  · have hw' : ∀ q j, st ≤ q → q < st + t → S[q]? = some j → y ∉ Haxc.regWrites j.1 := by
      intro q j h1 h2 hj
      exact hw (q - st) j (by omega) (by rwa [Nat.add_sub_cancel' h1])
    have hs : st = 0 ∨ ∃ j, S[st - 1]? = some j ∧ ¬ IsLopn j := by
      rw [isLeader_toArray] at hL
      rcases st with _ | p <;> grind [IsLopn, isTermR]
    exact ⟨st, st + t, i, by omega, hi, hr, hw', hs⟩

/-- **Leaf K, the reference.** A name of `crossNames` of a code without call shadows is read
    before it is written in a block. -/
theorem expoP_of_mem_crossNames {S : List LinstrRM} {y : String} (hy : y ∈ crossNames S)
    (hcall : ∀ i ∈ S, LprogIsa.shadowCall? i.1 = none) : ExpoP S y := by
  unfold crossNames at hy
  split at hy
  next G hG =>
    simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_range] at hy
    obtain ⟨k, hk, P, hP, hyP⟩ := hy
    have hpieces : callPieces ((S.drop (G.blk k).start).take
        ((G.blk k).stop - (G.blk k).start)) =
        [(S.drop (G.blk k).start).take ((G.blk k).stop - (G.blk k).start)] :=
      callPieces_of_noCall fun i hi => hcall i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    rw [hpieces, List.mem_singleton] at hP
    subst hP
    obtain ⟨t, i, hti, hr, hw⟩ := exposed_of_mem_regExposedK hyP
    have hSi : S[(G.blk k).start + t]? = some i := by
      grind
    have hSw : ∀ m j, m < t → S[(G.blk k).start + m]? = some j →
        y ∉ Haxc.regWrites j.1 := by
      intro m j hm hj
      exact hw m j hm (by grind)
    exact expoP_of_leader (isLeader_blk_start hG hk) hSi hr hSw
  next => simp at hy

/-- A name the renamed instruction reads is the image of a name the instruction reads. -/
theorem mem_regReads_renRM {τ : String → String} {i : LinstrRM} {y : String}
    (h : y ∈ Haxc.regReads (JasminLsemExportTransfer.renRM τ i).1) :
    ∃ y0 ∈ Haxc.regReads i.1, τ y0 = y := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      Haxc.regReads, List.flatMap_map, List.mem_append, List.mem_flatMap] at h ⊢
    grind only [RegionExportDefInitSort.renOperand_fix, JasminLsemExportRewrites.renOperand_eq_reg,
      = List.mem_cons, ← List.not_mem_nil, JasminLsemExportRewrites.renOperand_reg,
      JasminLsemExportRewrites.renOperand_eq_arrIdx, JasminLsemExportRewrites.renOperand_arrIdx]
  | _ => simp [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      Haxc.regReads] at h

/-- The image of a name the instruction writes is written by the renamed instruction. -/
theorem mem_regWrites_renRM {τ : String → String} {i : LinstrRM} {y : String}
    (h : y ∈ Haxc.regWrites i.1) :
    τ y ∈ Haxc.regWrites (JasminLsemExportTransfer.renRM τ i).1 := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      Haxc.regWrites, List.flatMap_map, List.mem_flatMap] at h ⊢
    grind +lax only [JasminLsemExportRewrites.renOperand_reg, = List.mem_cons,
      ← List.not_mem_nil]
  | _ => simp [Haxc.regWrites] at h

/-- The renaming of an `Lopn` is an `Lopn`. -/
theorem isLopn_renRM {τ : String → String} {i : LinstrRM} (h : IsLopn i) :
    IsLopn (JasminLsemExportTransfer.renRM τ i) := by
  obtain ⟨d, o, s, he⟩ := h
  refine ⟨d.map (JasminLsemExportTransfer.renOperand τ), o,
    s.map (JasminLsemExportTransfer.renOperand τ), ?_⟩
  simp only [JasminLsemExportTransfer.renRM, he, JasminLsemExportTransfer.renLinstrR]

/-- A name read before it is written in a block of the renamed code, read by no instruction
    of `pre`, is read after the code or read before it is written in a block of `C`. -/
theorem expoP_of_append {pre C mv : List LinstrRM} {keep : List String}
    {τ : String → String} {y : String}
    (h : ExpoP (pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ)) y)
    (hfix : ∀ y0, τ y0 = y → y0 = y)
    (hpre : ∀ i ∈ pre, y ∉ Haxc.regReads i.1)
    (hmv : ∀ i ∈ mv, ∀ n ∈ Haxc.regReads i.1, n ∈ keep) :
    y ∈ keep ∨ ExpoP C y := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := h
  have hpp : pre.length ≤ p := by
    by_contra hc
    rw [List.getElem?_append_left (by omega)] at hp
    exact hpre i (List.mem_of_getElem? hp) hr
  rw [List.getElem?_append_right hpp, List.getElem?_map] at hp
  obtain ⟨i0, hi0, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨y0, hy0, hτ⟩ := mem_regReads_renRM hr
  obtain rfl := hfix y0 hτ
  by_cases hq : p - pre.length < C.length
  · right
    rw [List.getElem?_append_left hq] at hi0
    refine ⟨s - pre.length, p - pre.length, i0, by omega, hi0, hy0, ?_, ?_⟩
    · intro q j hq1 hq2 hj hyj
      have hL : (pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ))[q + pre.length]?
          = some (JasminLsemExportTransfer.renRM τ j) := by
        rw [List.getElem?_append_right (by omega), List.getElem?_map, Nat.add_sub_cancel,
          List.getElem?_append_left (by omega), hj]
        rfl
      exact hw (q + pre.length) _ (by omega) (by omega) hL (hτ ▸ mem_regWrites_renRM hyj)
    · by_cases hs0 : s ≤ pre.length
      · left
        omega
      right
      rcases hs with hs | ⟨j, hj, hnl⟩
      · omega
      rw [List.getElem?_append_right (by omega), List.getElem?_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [List.getElem?_append_left (by omega)] at hj0
      exact ⟨j0, by rwa [show s - pre.length - 1 = s - 1 - pre.length by omega],
        fun hl => hnl (isLopn_renRM hl)⟩
  · left
    rw [List.getElem?_append_right (by omega)] at hi0
    exact hmv i0 (List.mem_of_getElem? hi0) y0 hy0

/-- **Leaf K.** A name of `crossNames` of the reference that the pairs fix is read after the
    code or is no name `localNames keep` renames. -/
theorem not_localOkK_of_mem_crossNames {pre C mv : List LinstrRM} {keep : List String}
    {τ : String → String} {y : String}
    (hy : y ∈ crossNames (pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ)))
    (hfix : ∀ y0, τ y0 = y → y0 = y)
    (hpre : ∀ i ∈ pre, ∀ n ∈ Haxc.regReads i.1, regIdx? n = none)
    (hmv : ∀ i ∈ mv, ∀ n ∈ Haxc.regReads i.1, n ∈ keep)
    (hcall : ∀ i ∈ pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ),
      LprogIsa.shadowCall? i.1 = none) :
    localOkK keep (carrySplit (backEdgePins (pinSelfMoves C))) y = false := by
  by_cases hidx : regIdx? y = none
  · simp [localOkK, localOk, hidx]
  have hlp : y ≠ "%livepin" := by
    rintro rfl
    simp [regIdx?] at hidx
  rcases expoP_of_append (expoP_of_mem_crossNames hy hcall) hfix
    (fun i hi hy => hidx (hpre i hi y hy)) hmv with hk | hE
  · simp [localOkK, hk]
  · have h3 := mem_exposedNames_of_expoP
      (expoP_carrySplit (expoP_backEdgePins hlp (expoP_pinSelfMoves hlp hE)))
    simp [localOkK, localOk, h3]

/-- An argument name is no body register name. -/
theorem regIdx?_argName (j : Nat) : regIdx? (argName j) = none := by
  simp [regIdx?, argName]

/-- A frame-array name is no body register name. -/
theorem regIdx?_of_faB {q : String} (h : faB q = true) : regIdx? q = none := by
  simp only [faB, faParts?] at h
  split_ifs at h with hp
  · simp only [hasPrefix, List.isPrefixOf_iff_prefix] at hp
    obtain ⟨rest, hr⟩ := hp
    have hq : q = String.ofList ('f' :: 'a' :: '.' :: rest) := by
      rw [← String.ofList_toList (s := q), ← hr]
      rfl
    subst hq
    simp [regIdx?]
  · simp at h

/-- Renaming the operands of an instruction keeps it from being a call shadow. -/
theorem shadowCall?_renRM_none (τ : String → String) {i : LinstrRM}
    (h : LprogIsa.shadowCall? i.1 = none) :
    LprogIsa.shadowCall? (JasminLsemExportTransfer.renRM τ i).1 = none := by
  obtain ⟨i1, m⟩ := i
  cases i1 with
  | Lopn ds o ss =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR] at h ⊢
    rcases ds with _ | ⟨d, _ | ⟨d', ds'⟩⟩
    · simp [LprogIsa.shadowCall?]
    · cases d <;> simp_all [LprogIsa.shadowCall?, JasminLsemExportTransfer.renOperand]
    · simp [LprogIsa.shadowCall?, List.map]
  | _ => simp_all [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      LprogIsa.shadowCall?]

/-! ### The hull and the cover condition -/

/-- **The hull of a live name and a written name over the allocation-input passes**: the
    statement of `liveAt_hull` with the body holding `allocPrep keep (backEdgePins P)`, for two
    names the passes do not rename and a touch of `y` strictly before `k`. -/
theorem liveAt_hull_prep {B Pre : Lcmd} {P : List LinstrRM} {O keep : List String} {k : Nat}
    {i : LinstrRM} {x y : String}
    (hB : ∀ q, q < (allocPrep keep (backEdgePins P)).length →
      B[Pre.length + q]?
        = ((allocPrep keep (backEdgePins P))[q]?).map fun j => (⟨0, j.1⟩ : Linstr))
    (hi : P[k]? = some i) (hx : TouchW x i.1) (hy : PLiveR P O (k + 1) y)
    (hO : ∀ z ∈ O, ∃ q li, Pre.length + (allocPrep keep (backEdgePins P)).length ≤ q
      ∧ B[q]? = some li ∧ TouchW z li.li_i)
    (hyb : ∃ q iq, q < k ∧ P[q]? = some iq ∧ TouchW y iq.1)
    (hkx : localOkK keep (carrySplit (backEdgePins P)) x = false)
    (hky : localOkK keep (carrySplit (backEdgePins P)) y = false) :
    ∃ pos, LiveAt (bodyTraceOut B []) pos (nameSlot B y)
      ∧ LiveAt (bodyTraceOut B []) pos (nameSlot B x) := by
  obtain ⟨lo, hmono, hlen, hT⟩ := touches_allocPrep keep (backEdgePins P)
  have hac : backEdgePins P = insBefore (bePre (liveRegTab P []) P) P 0 :=
    backEdgePins_eq_insBefore P
  have hbl : (backEdgePins P).length = bp P P.length := by
    rw [hac, bp, insPos_length]
  have hle : ∀ j j', j ≤ j' → j' ≤ (backEdgePins P).length → lo j ≤ lo j' := by
    intro j j' h h'
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact (hmono j j' h h').le
    · exact le_rfl
  -- the image in `B` of a touch at the position `j` of `backEdgePins P`
  have himg : ∀ j iA n, (backEdgePins P)[j]? = some iA → TouchW n iA.1 →
      localOkK keep (carrySplit (backEdgePins P)) n = false →
      ∃ q l, lo j ≤ q ∧ q < lo (j + 1) ∧ B[Pre.length + q]? = some l ∧ TouchW n l.li_i := by
    intro j iA n hj ht hk
    have hjl : j < (backEdgePins P).length := (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨q, i', hq1, hq2, hq, ht'⟩ := hT j iA n hj ht hk
    have hql : q < (allocPrep keep (backEdgePins P)).length := by
      have := hle (j + 1) (backEdgePins P).length (by omega) le_rfl
      omega
    refine ⟨q, ⟨0, i'.1⟩, hq1, hq2, ?_, ht'⟩
    rw [hB q hql, hq]
    rfl
  have hkl : k < P.length := (List.getElem?_eq_some_iff.mp hi).1
  have hbk : bp P k < (backEdgePins P).length := by
    rw [hbl]
    exact insPos_lt P 0 hkl le_rfl
  have hPk : ∀ j iP, P[j]? = some iP → (backEdgePins P)[bp P j]? = some iP := by
    intro j iP hj
    rw [hac, getElem?_insPos P 0 j (List.getElem?_eq_some_iff.mp hj).1, hj]
  have hxB : ∃ q l, lo (bp P k) ≤ q ∧ q < lo (bp P k + 1) ∧ B[Pre.length + q]? = some l
      ∧ TouchW x l.li_i := himg _ _ _ (hPk k i hi) hx hkx
  have hyB : ∃ q l, q < lo (bp P k) ∧ B[Pre.length + q]? = some l ∧ TouchW y l.li_i := by
    obtain ⟨q, iq, hqk, hq, htq⟩ := hyb
    obtain ⟨q', l, -, hq2, hl, htl⟩ := himg _ _ _ (hPk q iq hq) htq hky
    have h1 : bp P q < bp P k := insPos_lt P 0 hqk hkl.le
    have := hle (bp P q + 1) (bp P k) (by omega) hbk.le
    exact ⟨q', l, by omega, hl, htl⟩
  have hfwd : ∃ q l, Pre.length + lo (bp P k + 1) ≤ q ∧ B[q]? = some l ∧ TouchW y l.li_i := by
    have hlast := hle (bp P k + 1) (backEdgePins P).length (by omega) le_rfl
    rcases fwd_touch_backEdgePins hy with h | ⟨jA, iA, hjA, hA, htA⟩
    · obtain ⟨q, li, hq, hqB, ht⟩ := hO y h
      exact ⟨q, li, by omega, hqB, ht⟩
    · have hjl : jA < (backEdgePins P).length := (List.getElem?_eq_some_iff.mp hA).1
      obtain ⟨q, l, hq1, -, hl, htl⟩ := himg _ _ _ hA htA hky
      have := hle (bp P k + 1) jA (by omega) hjl.le
      exact ⟨Pre.length + q, l, by omega, hl, htl⟩
  obtain ⟨qx, lx, hx1, hx2, hlx, hlxt⟩ := hxB
  obtain ⟨qy, ly, hy1, hly, hlyt⟩ := hyB
  obtain ⟨q2, l2, hq2, hl2, hl2t⟩ := hfwd
  have h1 : Pre.length + qy ≤ Pre.length + qx := by omega
  have h2 : Pre.length + qx ≤ q2 := by omega
  exact liveAt_of_touchW hly hlyt hlx hlxt hl2 hl2t h1 h2

/-- **The cover condition of the merge** (`hcov_regionCoParts`): at the certificate of the
    certified body `B`, a name live after a write in the renamed code of the parts and the
    written name, distinct and both kept by the merge, are live at one trace position of `B`.
    The hypotheses are the result register condition, the agreement of the result copies of
    the parts and of the allocation (`hout`, `hcopy`), the shapes of the export, that `B`
    holds `allocPrep (allocOuts t r.res)` of the back-edge pins of the pinned coalesced code
    behind a prefix and is followed by a suffix that touches every name read after the code
    (`hsplit`, from `regionAllocBody_split_prep`), that the parameter registers of the layout
    name no body register (`hargs`), that the coalesced code has no call shadow (`hcallC`),
    that `B` has no call and its allocation names no vector register, and that the merge fixes
    the names live at the first position of the renamed code. -/
theorem hcov_regionCoParts (σ : AbiLayout) (nm : String → String) (a : AbiNames)
    (r : ExportRegions.Exported) (body : Lcmd) (t : JasminTy) (B : Lcmd)
    (hRA : ∀ RA, σ.result = .reg RA → isHwRegName (nm RA) = true)
    (hout : ∀ D n, regionResBuf σ nm = some (D, n) → a.outArg = D)
    (hcopy : ∀ c, resCopyOf a.outArg t r.code r.res = some c →
      regionCopy σ nm t none r.code r.res = some c)
    (hrr : resAliasOf none ((regionResBuf σ nm).map Prod.fst) [t] r.res
      = resAliasOf none (some a.outArg) [t] r.res)
    (hco : ∀ i ∈ r.code, CoShape i)
    (hsplit : ∃ Pre Suf : Lcmd, B = Pre
      ++ (allocPrep (allocOuts t r.res)
        (backEdgePins (pinSelfMoves (allocCo a t r.code r.res)))).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ Suf
      ∧ ∀ z ∈ allocOuts t r.res, ∃ li ∈ Suf, TouchW z li.li_i)
    (hargs : ∀ A ∈ σ.args, regIdx? (srcOf (nm A.reg)) = none)
    (hcallC : ∀ i ∈ allocCo a t r.code r.res, LprogIsa.shadowCall? i.1 = none)
    (hcall : bodyHasCall B = false)
    (hvec : ∀ n, allocName B (regionAllocTbl [t] B) n ∉ vectorRegNames)
    (hent : ∀ x ∈ tabAt (regionCoParts σ nm body t r.code r.res
        (allocCertOf B (regionAllocTbl [t] B)) none).live
        (regionCoParts σ nm body t r.code r.res
          (allocCertOf B (regionAllocTbl [t] B)) none).pre.length,
      JasminLsemRenameLoop.renOf (regionCoParts σ nm body t r.code r.res
        (allocCertOf B (regionAllocTbl [t] B)) none).tau x = x) :
    let d := regionCoParts σ nm body t r.code r.res (allocCertOf B (regionAllocTbl [t] B)) none
    let K : String → Prop := fun n => n ∈ allocCertNames B
      ∧ certMergeKeep σ d.arrs (crossNames (d.pre ++ d.ren)) n = true
    ∀ (k : Nat) (i : LinstrRM), d.pre.length ≤ k → (d.pre ++ d.ren)[k]? = some i →
      ∀ y ∈ tabAt d.live (k + 1), ∀ x ∈ regDefs i, y ≠ x → K y → K x →
        ∃ pos, LiveAt (bodyTraceOut B []) pos (nameSlot B y)
          ∧ LiveAt (bodyTraceOut B []) pos (nameSlot B x) := by
  intro d K k i hk hi y hy x hx hyx hKy hKx
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
  have hB := regionCoBody_eq_allocCo σ nm t r.code r.res a hout hcopy hrr
  have hren : d.ren = (allocCo a t r.code r.res
      ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t r.res).toList).map
        (JasminLsemExportTransfer.renRM (JasminLsemRenameLoop.renOf d.ps)) := by
    change (regionCoBody σ nm t r.code r.res none).map _ = _
    rw [hB]
    rfl
  have hgetL : ∀ q, (d.pre ++ d.ren)[d.pre.length + q]? = d.ren[q]? := by
    intro q
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hi0 := hi
  have hx1 := hx
  rw [hgetL] at hi
  have hCo : ∀ j ∈ allocCo a t r.code r.res, CoShape j := by
    intro j hj
    obtain ⟨j0, hj0, rfl⟩ := List.mem_map.mp hj
    refine coShape_renArr _ ?_
    rcases List.mem_append.mp hj0 with hj0 | hj0
    · exact hco j0 hj0
    · have h' : j0 ∈ (match resCopyOf a.outArg t r.code r.res with
          | some (src, D, m) => resCopyCode src D m
          | none => []) := hj0
      split at h'
      · exact coShape_resCopyCode _ _ _ j0 h'
      · cases h'
  have hfix : ∀ y0 z, JasminLsemRenameLoop.renOf d.ps y0 = z → K z → y0 = z :=
    fun y0 z h hz => eq_of_renOf_certArgs_keep_of_noVec h hz.2 hvec
  -- the names the merge keeps are names the passes do not rename
  have hK0 : ∀ z, K z → localOkK (allocOuts t r.res)
      (carrySplit (backEdgePins (pinSelfMoves (allocCo a t r.code r.res)))) z = false := by
    intro z hz
    have hzX : z ∈ crossNames (d.pre ++ (allocCo a t r.code r.res
        ++ JasminLsemRenameLoop.movesOf (regionRet σ nm t r.res).toList).map
          (JasminLsemExportTransfer.renRM (JasminLsemRenameLoop.renOf d.ps))) := by
      rw [← hren]
      have h2 := hz.2
      simp only [certMergeKeep, Bool.and_eq_true, List.contains_iff_mem] at h2
      exact h2.1.1.1.1.1
    refine not_localOkK_of_mem_crossNames hzX (fun y0 h => hfix y0 z h hz) ?_ ?_ ?_
    · intro i hi n hn
      have hi' : i ∈ argBind σ nm ++ JasminLsemRenameLoop.movesOf
          (certArgs σ (allocCertOf B (regionAllocTbl [t] B))) := hi
      rcases List.mem_append.mp hi' with h | h
      · unfold argBind JasminLsemRenameLoop.movesOf at h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        simp only [JasminLsemExportLower.movWire, Haxc.regReads,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_singleton] at hn
        subst hn
        unfold argPairs at hp
        obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hp
        exact hargs _ (List.getElem_mem hj)
      · unfold JasminLsemRenameLoop.movesOf at h
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        simp only [JasminLsemExportLower.movWire, Haxc.regReads,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_singleton] at hn
        subst hn
        have hp2 := (List.mem_filter.mp hp).2
        rcases Bool.or_eq_true_iff.mp hp2 with h1 | h1
        · obtain ⟨j, -, hj⟩ := List.any_eq_true.mp h1
          have := beq_iff_eq.mp hj
          rw [← this]
          exact regIdx?_argName j
        · exact regIdx?_of_faB h1
    · intro i hi n hn
      cases hr : regionRet σ nm t r.res with
      | none => rw [hr] at hi; simp [JasminLsemRenameLoop.movesOf] at hi
      | some sr =>
        obtain ⟨s, R⟩ := sr
        rw [hr, Option.toList_some] at hi
        obtain ⟨w, RA, op, rfl, -, hres, rfl, -⟩ := regionRet_some hr
        unfold JasminLsemRenameLoop.movesOf at hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
        simp only [List.mem_singleton] at hp
        subst hp
        simp only [JasminLsemExportLower.movWire, Haxc.regReads,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.mem_singleton] at hn
        subst hn
        simp [allocOuts, hres]
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · have hi' : i ∈ argBind σ nm ++ JasminLsemRenameLoop.movesOf
            (certArgs σ (allocCertOf B (regionAllocTbl [t] B))) := h
        rcases List.mem_append.mp hi' with h | h
        · unfold argBind JasminLsemRenameLoop.movesOf at h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          simp [JasminLsemExportLower.movWire, LprogIsa.shadowCall?]
        · unfold JasminLsemRenameLoop.movesOf at h
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
          simp [JasminLsemExportLower.movWire, LprogIsa.shadowCall?]
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
        rcases List.mem_append.mp hj with hj | hj
        · exact shadowCall?_renRM_none _ (hcallC j hj)
        · unfold JasminLsemRenameLoop.movesOf at hj
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
          simp [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
            JasminLsemExportTransfer.renOperand, JasminLsemExportLower.movWire,
            LprogIsa.shadowCall?]
  by_cases hkl : k' < (allocCo a t r.code r.res).length
  swap
  · -- the copy into the result register writes a hardware register name
    exfalso
    rw [hren, List.getElem?_map, List.getElem?_append_right (by omega)] at hi
    obtain ⟨mv, hmv, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hmvm := List.mem_of_getElem? hmv
    rw [RegionAllocMapLive.regDefs_renRM] at hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    have hx0d : x0 ∈ defNames mv.1 := by
      unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hx0
      split_ifs at hx0 <;> first | exact hx0 | simp at hx0
    obtain ⟨p, hp, rfl⟩ := RegionAllocMapLive.mem_defNames_movesOf hmvm hx0d
    obtain ⟨s, R⟩ := p
    cases hr : regionRet σ nm t r.res with
    | none => rw [hr] at hp; cases hp
    | some sr =>
      rw [hr, Option.toList_some, List.mem_singleton] at hp
      subst hp
      obtain ⟨w, RA, op, -, hRA', -, -, hR⟩ := regionRet_some hr
      have hhw : isHwRegName R = true := hR ▸ hRA RA hRA'
      have hKx2 := hKx.2
      have hfR : JasminLsemRenameLoop.renOf d.ps R = R := renOf_certArgs_of_hw hhw
      change certMergeKeep _ _ _ (JasminLsemRenameLoop.renOf d.ps R) = true at hKx2
      rw [hfR] at hKx2
      simp [certMergeKeep, hhw] at hKx2
  -- a position of the coalesced code of the allocation
  have hgetR : ∀ q, q < (allocCo a t r.code r.res).length →
      d.ren[q]? = ((allocCo a t r.code r.res)[q]?).map
        (JasminLsemExportTransfer.renRM (JasminLsemRenameLoop.renOf d.ps)) := by
    intro q hq
    rw [hren, List.getElem?_map, List.getElem?_append_left hq]
  set C := allocCo a t r.code r.res with hCdef
  set P := pinSelfMoves C with hPdef
  have hPlen : P.length = C.length := length_pinSelfMoves C
  obtain ⟨j, hj⟩ : ∃ j, C[k']? = some j := ⟨_, List.getElem?_eq_getElem hkl⟩
  obtain ⟨iP, hiP⟩ : ∃ iP, P[k']? = some iP :=
    ⟨_, List.getElem?_eq_getElem (by rw [hPlen]; exact hkl)⟩
  rw [hgetR k' hkl, hj] at hi
  obtain rfl := (Option.some.inj hi).symm
  -- the written name
  rw [RegionAllocMapLive.regDefs_renRM] at hx
  obtain ⟨x0, hx0, hx0e⟩ := List.mem_map.mp hx
  obtain rfl := hfix x0 x hx0e hKx
  have hxT : TouchW x0 iP.1 :=
    touchW_pinSelfMoves hj hiP (touchW_of_regDefs (hCo j (List.mem_of_getElem? hj)) hx0)
  -- the live name
  obtain ⟨y0, hy0, hyl⟩ := pLiveR_parts_allocCo σ nm body t r.code r.res _ a hRA hout hcopy hrr
    (k := k' + 1) (by rw [← hCdef]; omega) (by simpa [Nat.add_assoc] using hy)
  obtain rfl := hfix y0 y hy0 hKy
  have hyP : PLiveR P (allocOuts t r.res) (k' + 1) y0 :=
    pLiveR_pinSelfMoves (ne_livepin_of_keep hKy.2) hyl
  -- the certified body
  obtain ⟨Pre, Suf, hBeq, hSuf⟩ := hsplit
  have hBq : ∀ q, q < (allocPrep (allocOuts t r.res) (backEdgePins P)).length →
      B[Pre.length + q]? = ((allocPrep (allocOuts t r.res) (backEdgePins P))[q]?).map
        fun j => (⟨0, j.1⟩ : Linstr) := by
    intro q hq
    rw [hBeq, List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [List.length_map]; exact hq),
      List.getElem?_map]
  have hO : ∀ z ∈ allocOuts t r.res, ∃ q li,
      Pre.length + (allocPrep (allocOuts t r.res) (backEdgePins P)).length ≤ q
      ∧ B[q]? = some li ∧ TouchW z li.li_i := by
    intro z hz
    obtain ⟨li, hli, ht⟩ := hSuf z hz
    obtain ⟨s, hs⟩ := List.mem_iff_getElem?.mp hli
    refine ⟨Pre.length + (allocPrep (allocOuts t r.res) (backEdgePins P)).length + s, li,
      by omega, ?_, ht⟩
    rw [hBeq, List.getElem?_append_right (by simp)]
    simpa using hs
  -- a touch of the live name strictly before the write
  have hyb : ∃ q iq, q < k' ∧ P[q]? = some iq ∧ TouchW y0 iq.1 := by
    have hL : ∀ q, q < k' + 1 →
        ∃ i, (d.pre ++ d.ren)[d.pre.length + q]? = some i ∧ CoShape i := by
      intro q hq
      obtain ⟨jq, hjq⟩ : ∃ jq, C[q]? = some jq := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      refine ⟨_, by rw [hgetL, hgetR q (by omega), hjq]; rfl,
        coShape_renRM _ (hCo jq (List.mem_of_getElem? hjq))⟩
    rcases touch_lt_or_live hL hi0 hx1 hyx (mem_liveRegTab_iff.mp hy) with
      ⟨q, i', hq, hi', ht⟩ | h0
    · rw [hgetL, hgetR q (by omega)] at hi'
      obtain ⟨jq, hjq, rfl⟩ := Option.map_eq_some_iff.mp hi'
      obtain ⟨y1, hy1, ht1⟩ := touchW_renRM ht
      obtain rfl := hfix y1 y0 hy1 hKy
      obtain ⟨iq, hiq⟩ : ∃ iq, P[q]? = some iq :=
        ⟨_, List.getElem?_eq_getElem (by rw [hPlen]; omega)⟩
      exact ⟨q, iq, hq, hiq, touchW_pinSelfMoves hjq hiq ht1⟩
    · exfalso
      have hfx := hent y0 (mem_liveRegTab_iff.mpr h0)
      have hm : JasminLsemRenameLoop.renOf d.tau y0
          = if y0 ∈ allocCertNames B ∧ certMergeKeep σ d.arrs (crossNames (d.pre ++ d.ren)) y0
              = true then allocName B (regionAllocTbl [t] B) y0 else y0 :=
        renOf_certMerge_allocCertOf _ _ _ _ _ _ y0
      change JasminLsemRenameLoop.renOf d.tau y0 = y0 at hfx
      rw [hm, ite_eq_left hKy] at hfx
      exact allocName_ne_self_of_keep hcall (hvec y0) hKy.2 hfx
  exact liveAt_hull_prep hBq hiP hxT hyP hO hyb (hK0 x0 hKx) (hK0 y0 hKy)

end CoverKeep

/-! ## 5. The result copy and the store-thread canonicalization -/

/-- **The length of the result buffer from the result check**: when `regionResultB` passes at
    an array result type `.stackArr 64 m`, the result buffer of the layout has length `m`. -/
theorem regionResBuf_len_of_regionResultB {σ : AbiLayout} {nm : String → String}
    {body : Lcmd} {t : JasminTy} {res : List LOperand}
    (h : regionResultB σ nm body t res = true) :
    ∀ D n m, regionResBuf σ nm = some (D, n) → t = .stackArr 64 m → m = n := by
  intro D n m hb ht
  subst ht
  simp only [regionResultB] at h
  unfold regionResBuf at hb
  split at h
  · rename_i RA k op heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [heq] at hb
    simp only at hb
    rw [h.2] at hb
    cases hb
    rfl
  · cases h

/-- **The result copies of the allocation and of the parts agree at the export names of the
    direct route** (`resCopyOf_nfAbiNames`): under `layoutOkB σ`, when the result buffer of
    the layout has the length of every array result of type `t`, every result copy of the
    allocation into the output array of `nfAbiNames fname σ` is the result copy of the parts.
    Without a result buffer the output array is the empty name and the allocation copies
    nothing. -/
theorem resCopyOf_nfAbiNames {σ : AbiLayout} (hσ : RegionAllocMapDom.layoutOkB σ = true)
    (fname : String) {t : JasminTy} {code : List LinstrRM} {res : List LOperand}
    (hlen : ∀ D n m, regionResBuf σ exportReg = some (D, n) → t = .stackArr 64 m → m = n) :
    ∀ c, resCopyOf (nfAbiNames fname σ).outArg t code res = some c →
      regionCopy σ exportReg t none code res = some c := by
  intro c hc
  rcases hb : regionResBuf σ exportReg with _ | ⟨D, n⟩
  · exfalso
    have hO : (nfAbiNames fname σ).outArg = "" := by
      simp_all [RegionAllocMapDom.layoutOkB, nfAbiNames]
    rw [hO] at hc
    unfold resCopyOf at hc
    split at hc
    · simp at hc
    · cases hc
  · have hD := (RegionAllocMapDom.layoutOkB_sound hσ).2.2 fname D n hb
    rw [← hD] at hc
    have hc' := hc
    unfold resCopyOf at hc'
    split at hc'
    · rename_i _ _ w m op
      split_ifs at hc' with hif
      obtain rfl := (Option.some.inj hc').symm
      simp only [Bool.and_eq_true, beq_iff_eq] at hif
      have hmn := hlen D n m hb (by rw [hif.1.1.1.1])
      subst hmn
      unfold regionCopy
      rw [hb]
      simp [hc]
    · cases hc'

/-- An instruction wire whose memory stores write their own base: at
    `.Lopn [.reg dst] opn (.arrIdx base _ _ :: _)` with `isMemStore opn`, `dst = base`. -/
def StoreOwnBase (w : LinstrR) : Prop :=
  ∀ dst opn base x s rest, w = .Lopn [.reg dst] opn (.arrIdx base x s :: rest) →
    isMemStore opn = true → dst = base

/-- **The store-thread canonicalization fixes a body whose memory stores write their own
    base** (`canonicalizeMemrefThread_of_storeOwnBase`): the alias map `arrChainAlias` then
    sends every name to itself. -/
theorem canonicalizeMemrefThread_of_storeOwnBase {body : Lcmd}
    (h : ∀ i ∈ body, StoreOwnBase i.li_i) : canonicalizeMemrefThread body = body := by
  have key : ∀ (L : Lcmd) (l : List (String × String)), (∀ i ∈ L, StoreOwnBase i.li_i) →
      (∀ x, (l.lookup x).getD x = x) →
        ∀ x, ((L.foldl X86Backend.PhysAbiShape.aliasStepL l).lookup x).getD x = x := by
    intro L
    induction L with
    | nil => exact fun _ _ hl => hl
    | cons i L ih =>
      intro l hL hl
      rw [List.foldl_cons]
      refine ih _ (fun j hj => hL j (List.mem_cons_of_mem _ hj)) ?_
      have hn := hL i List.mem_cons_self
      unfold X86Backend.PhysAbiShape.aliasStepL
      split
      · next dst opn base _ _ rest heq =>
        split_ifs with hs
        · obtain rfl := hn dst opn base _ _ rest heq hs
          intro x
          by_cases hx : x = dst
          · subst hx
            simpa using hl x
          · have hb : (x == dst) = false := by simp [hx]
            simp only [List.lookup, hb]
            exact hl x
        · exact hl
      · exact hl
  have hid : ∀ x, canonMemrefName (arrChainAlias body) x = x := by
    intro x
    unfold canonMemrefName
    rw [(X86Backend.PhysAbiShape.arrChainAlias_spec body).1 x]
    exact key body [] h (fun y => by simp) x
  have hop : ∀ o, canonMemrefOperand (arrChainAlias body) o = o := by
    intro o
    cases o <;> simp [canonMemrefOperand, hid]
  unfold canonicalizeMemrefThread
  dsimp only
  split
  · rfl
  · conv_rhs => rw [← List.map_id body]
    refine List.map_congr_left fun i _ => ?_
    split
    · rename_i ds o ss heq
      obtain ⟨ii, w⟩ := i
      simp only at heq
      subst heq
      rw [show canonMemrefOperand (arrChainAlias body) = id from funext hop]
      simp
    · rfl

/-- A liveness instruction `LIVEPIN` is no memory store. -/
theorem storeOwnBase_livepin (ds ss : List LOperand) : StoreOwnBase (.Lopn ds "LIVEPIN" ss) := by
  intro dst opn base x s rest he hs
  simp only [LinstrR.Lopn.injEq] at he
  obtain ⟨-, rfl, -⟩ := he
  exact absurd hs (by decide)

/-- **The pins keep the memory stores that write their own base**
    (`storeOwnBase_backEdgePins`): the self-move pins `pinSelfMoves` and the back-edge pins
    `backEdgePins` add only liveness instructions. -/
theorem storeOwnBase_backEdgePins {C : List LinstrRM} (h : ∀ i ∈ C, StoreOwnBase i.1) :
    ∀ i ∈ backEdgePins (pinSelfMoves C), StoreOwnBase i.1 := by
  have hP : ∀ i ∈ pinSelfMoves C, StoreOwnBase i.1 := by
    intro i hi
    rcases mem_pinSelfMoves hi with hi | ⟨t, a, z, sc, w, n, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact h i hi
    · exact storeOwnBase_livepin _ _
    · exact storeOwnBase_livepin _ _
  have hpin : ∀ T k l, ∀ i ∈ backEdgePin T (pinSelfMoves C) k l, StoreOwnBase i.1 := by
    intro T k l i hi
    unfold backEdgePin at hi
    dsimp only at hi
    split at hi
    · split at hi
      · rw [List.mem_singleton.mp hi]
        exact storeOwnBase_livepin _ _
      · cases hi
    · cases hi
  intro i hi
  obtain ⟨⟨j, k⟩, hjk, hi⟩ := List.mem_flatMap.mp hi
  have hj : j ∈ pinSelfMoves C := List.fst_mem_of_mem_zipIdx hjk
  dsimp only at hi
  split at hi
  all_goals first
    | (rw [List.mem_singleton.mp hi]; exact hP j hj)
    | (rcases List.mem_append.mp hi with hi | hi
       · exact hpin _ _ _ i hi
       · rw [List.mem_singleton.mp hi]; exact hP j hj)

/-! ### The passes `allocPrep` and the stores that write their own base -/

section AllocPrepStoreOwn

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat

/-- **`StoreOwnBase` is closed under the carry split.** -/
theorem storeOwnBase_closed_carry (x : String) (ss : List LOperand) (m : Nat) :
    StoreOwnBase (.Lopn [.reg (bodyName m)] "ADCXHI:64" ss) ∧
      StoreOwnBase (carryMov x (bodyName m)).1 := by
  refine ⟨fun dst opn base x' s rest he hs => ?_, fun dst opn base x' s rest he hs => ?_⟩
  · simp only [LinstrR.Lopn.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact absurd hs (by decide)
  · simp [carryMov] at he

/-- **`StoreOwnBase` is closed under the renaming of `localNames`**: a store keeps its base as
    its destination. -/
theorem storeOwnBase_closed_ren {i j : LinstrRM} (hr : LocalRen i j) (h : StoreOwnBase i.1) :
    StoreOwnBase j.1 := by
  by_cases hl : ∃ ds o ss, i.1 = .Lopn ds o ss
  · obtain ⟨ds, o0, ss, hi⟩ := hl
    obtain ⟨ds1, ss1, hje, h1, h2⟩ := instrRen_lopn hr.1 hi
    intro dst opn base x s rest he hs
    rw [hje] at he
    simp only [LinstrR.Lopn.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h2 with
    | cons ho _ =>
      cases ho with
      | arrIdx hb hy =>
        obtain ⟨ds2, y, rest2, hje2, hd⟩ := localRen_arrIdx_head hr hi
        rw [hje] at hje2
        simp only [Prod.mk.injEq, LinstrR.Lopn.injEq, List.cons.injEq,
          LOperand.arrIdx.injEq] at hje2
        obtain ⟨⟨hd2, -, ⟨hb2, -, -⟩, -⟩, -⟩ := hje2
        cases h1 with
        | cons ho hn =>
          cases hn
          cases ho with
          | reg _ =>
            rename_i d0 _
            have hown := h d0 o0 _ _ _ _ hi hs
            subst hown
            grind
  · rw [instrRen_nonLopn hr.1 fun ds o ss e => hl ⟨ds, o, ss, e⟩]
    exact h

/-- **`StoreOwnBase` is closed under the replacement of the destination of an immediate
    move.** -/
theorem storeOwnBase_closed_dst {d : LinstrRM} (y : String) (hI : (immMovDst? d.1).isSome)
    (h : StoreOwnBase d.1) : StoreOwnBase (renameDst y d).1 := by
  obtain ⟨x0, opn0, c, hform⟩ := immMovDst_form hI
  rcases renameDst_cases y d with ⟨x, opn, srcs, hd, he⟩ | he
  · rw [he]
    rw [hd] at hform
    simp only [LinstrR.Lopn.injEq] at hform
    obtain ⟨-, -, rfl⟩ := hform
    intro dst o base x' s rest e hs
    simp at e
  · rw [he]; exact h

/-- **`StoreOwnBase` is closed under the replacement of the index register of an indexed
    access.** -/
theorem storeOwnBase_closed_idx {w : LinstrR} (y : String) (h : StoreOwnBase w) :
    StoreOwnBase (withIdxReg y w) := by
  rcases withIdxReg_cases y w with ⟨ds, opn, b, x0, s, rest, hj, he⟩ | he
  · rw [he]
    intro dst o base x' s' rest' e hs
    simp only [LinstrR.Lopn.injEq, List.cons.injEq, LOperand.arrIdx.injEq] at e
    obtain ⟨hd, rfl, ⟨rfl, -, rfl⟩, rfl⟩ := e
    exact h dst opn b x0 s rest (by rw [hj, hd]) hs
  · rw [he]; exact h

/-- **The code given to the allocation has the stores that
    write their own base** when the code `allocPrep` is applied to has them. -/
theorem storeOwnBase_allocPrep {keep : List String} {C : List LinstrRM}
    (h : ∀ i ∈ C, StoreOwnBase i.1) : ∀ i ∈ allocPrep keep C, StoreOwnBase i.1 :=
  forall_allocPrep' (P := fun i => StoreOwnBase i.1) h
    (fun x ss _ m _ => storeOwnBase_closed_carry x ss m)
    (fun _ _ hr hP => storeOwnBase_closed_ren hr hP)
    (fun _ _ hP hI => storeOwnBase_closed_dst _ hI hP)
    (fun _ _ _ hP _ => storeOwnBase_closed_idx _ hP)
    (fun _ _ _ _ _ => storeOwnBase_livepin _ _)

end AllocPrepStoreOwn

/-- **The stores of the code `C` agree with the roots of their bases**: the coalescing
    renaming `canonMemrefName (aliasTab [] C)` sends the destination and the base of every
    store-tagged `STOREIDX` of `C` to one name. -/
def StoreRootAgree (C : List LinstrRM) : Prop :=
  ∀ i ∈ C, ∀ d b y s v w n,
    i = (.Lopn [.reg d] "STOREIDX" [.arrIdx b y s, .reg v], .store w n) →
      canonMemrefName (X86Backend.ImageStraightRoute.aliasTab [] C) d
        = canonMemrefName (X86Backend.ImageStraightRoute.aliasTab [] C) b

/-- **Names with one root under the coalescing renaming have one root at every result alias**:
    the renaming with the result alias is the coalescing renaming followed by the renaming of
    the result root to the result buffer. -/
theorem resAliasTab_congr {outs : List (String × Nat)} {C : List LinstrRM}
    (rr : Option (String × String)) {x y : String}
    (h : canonMemrefName (X86Backend.ImageStraightRoute.aliasTab outs C) x
      = canonMemrefName (X86Backend.ImageStraightRoute.aliasTab outs C) y) :
    canonMemrefName (resAliasTab outs rr C) x = canonMemrefName (resAliasTab outs rr C) y := by
  cases rr with
  | none => exact h
  | some p =>
    obtain ⟨D, src⟩ := p
    show X86Backend.ImageStraightRoute.chainAliasRes outs D src C x
      = X86Backend.ImageStraightRoute.chainAliasRes outs D src C y
    have h' : X86Backend.ImageStraightRoute.chainAliasO outs C x
        = X86Backend.ImageStraightRoute.chainAliasO outs C y := h
    rw [X86Backend.ImageStraightRoute.chainAliasRes_apply,
      X86Backend.ImageStraightRoute.chainAliasRes_apply, h']

/-- **The renamed code writes the base of every memory store** (`storeOwnBase_renArr`): when
    every instruction of `C` has the access form `AccCode` and the stores of `C` agree with the
    roots of their bases, every instruction of `C` renamed at its array positions by
    `canonMemrefName (resAliasTab [] rr C)`, at every result alias `rr`, has `StoreOwnBase`. -/
theorem storeOwnBase_renArr {C : List LinstrRM} {rr : Option (String × String)}
    (hC : ∀ i ∈ C, RegionPhysImgArg.AccCode i) (h : StoreRootAgree C) :
    ∀ i ∈ C.map (X86Backend.ImageCoalesceCfg.renArr
      (canonMemrefName (resAliasTab [] rr C))), StoreOwnBase i.1 := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  intro dst opn base x s rest he hs
  obtain ⟨ds, ss, hj1, hm⟩ := RegionPhysImgArg.renArr_lopn _ he
  by_cases hS : opn = "STOREIDX"
  · subst hS
    obtain ⟨d, b, y, v, w, n, rfl⟩ := (hC j hj).2.1 ds ss hj1
    have hr := resAliasTab_congr rr (h _ hj d b y 8 v w n rfl)
    simp only [X86Backend.ImageCoalesceCfg.renArr, X86Backend.ImageCoalesceCfg.renStore,
      ite_true, LinstrR.Lopn.injEq, List.cons.injEq, LOperand.reg.injEq,
      LOperand.arrIdx.injEq] at he
    obtain ⟨⟨rfl, -⟩, -, ⟨rfl, -, -⟩, -⟩ := he
    exact hr
  · by_cases hL : opn = "LOADIDX"
    · subst hL
      exact absurd hs (by decide)
    · obtain ⟨b0, hb0⟩ := hm base x s (by simp)
      exact absurd hb0 ((hC j hj).2.2 ds opn ss hj1 hL hS b0 x s)

/-! ## 6. The merge conditions for programs without `call` -/

/-- **The merge conditions at the allocation of a program without `call`, with the cover
    condition discharged** (`mergeSep_regionLprogC_complete`): `mergeSep_regionLprogC_layout`
    at the export names `nfAbiNames fname σ` of the direct route, the names `compileA` passes
    to `regionBack`, with its hypothesis `hcov` proved by `hcov_regionCoParts`. The
    hypotheses left are the absence of a frame root (`NoFrameRootsC`) and of a frame-array name
    among the certified names, the result types `[t]`, the size bound, that the result buffer of the
    layout has the length of an array result of type `t` (`hlen`, a consequence of the result
    check `regionResultB` of the gate, `regionResBuf_len_of_regionResultB`), that the stores
    of the exported code followed by its result copy agree with the roots of their bases
    (`StoreRootAgree`; with the access form of the export at `64`-bit word arrays `arrW64B`,
    every memory store of the coalesced code `allocCo` then writes its own base, and
    `canonicalizeMemrefThread` leaves the virtual body unchanged), and the condition `hnp` on
    the names live after a write that are not plain. -/
theorem mergeSep_regionLprogC_complete (fname : String) (σ : AbiLayout) {ts : List JasminTy}
    (p : NFProg jasminDialect (nfCtx σ) ts) (hp : regionExportableB p = true)
    (hcf : p.callFree = true) (hw : RegionPhysImgArg.arrW64B p = true) (ex : List String)
    {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC (nfAbiNames fname σ) p none ex = some (P, cert))
    (hσ : RegionAllocMapDom.layoutOkB σ = true)
    (hnil : NoFrameRootsC (nfAbiNames fname σ) p ex) :
    ∃ r0 r, exportR (nfCtx σ).length fname p (nfCtx σ).length 0 x86Data = some r0
      ∧ r = regionWebsAt ex none r0
      ∧ ∀ (body : Lcmd) (t : JasminTy),
        let B := regionAllocBody (nfAbiNames fname σ) (nfCtx σ).length ts r
        let d := regionCoParts σ exportReg body t r.code r.res cert none
        let K : String → Prop := fun n => n ∈ allocCertNames B
          ∧ certMergeKeep σ d.arrs (crossNames (d.pre ++ d.ren)) n = true
        (∀ n ∈ allocCertNames B, faB n = false) →
        ts = [t] →
        numGPRegs + (bodyNames B).length + 1 ≤ vectorBase →
        (∀ D n m, regionResBuf σ exportReg = some (D, n) → t = .stackArr 64 m → m = n) →
        StoreRootAgree (r.code ++ regionLprogCopy (nfAbiNames fname σ) none [t] r.code r.res) →
        (∀ (k : Nat) (i : LinstrRM), d.pre.length ≤ k → (d.pre ++ d.ren)[k]? = some i →
          ∀ y ∈ tabAt d.live (k + 1), ∀ x ∈ regDefs i, ¬ PlainName y → K x →
            y ≠ allocName B (regionAllocTbl ts B) x) →
        MergeSep d := by
  obtain ⟨r, w, hr, rfl, hM⟩ :=
    RegionAllocMapDom.mergeSep_regionLprogC_layout (nfAbiNames fname σ) σ p hp hcf ex hP hσ hnil
  obtain ⟨r1, w1, hr1, rfl, hcert⟩ := regionLprogC_cert (nfAbiNames fname σ) p ex hP hnil
  obtain ⟨r2, w2, hr2, rfl, hE⟩ :=
    RegionAllocMapLive.entry_regionLprogC (nfAbiNames fname σ) p hp hcf ex hP hnil
  obtain rfl : r1 = r := Option.some.inj (hr1.symm.trans hr)
  obtain rfl : r2 = r1 := Option.some.inj (hr2.symm.trans hr1)
  refine ⟨r2, _, hr, rfl, ?_⟩
  have hX : RegionExp fname p ex (regionWebsAt ex none r2) := regionExp_webs ex hr
  generalize regionWebsAt ex none r2 = r2 at hX hE hcert hM ⊢
  intro body t
  intro B d K hfa hts hsize hlen hal hnp
  subst hts
  subst hcert
  have hst : ∀ i ∈ allocCo (nfAbiNames fname σ) t r2.code r2.res, StoreOwnBase i.1 :=
    storeOwnBase_renArr
      (hX.accCode_copy (nfAbiNames fname σ) hcf hw) hal
  obtain ⟨hRA, hArg, hbuf⟩ := RegionAllocMapDom.layoutOkB_sound hσ
  have hout : ∀ D n, regionResBuf σ exportReg = some (D, n) → (nfAbiNames fname σ).outArg = D :=
    fun D n h => (hbuf fname D n h).symm
  have hcopy := resCopyOf_nfAbiNames hσ fname (code := r2.code) (res := r2.res) hlen
  have hrr : resAliasOf none ((regionResBuf σ exportReg).map Prod.fst) [t] r2.res
      = resAliasOf none (some (nfAbiNames fname σ).outArg) [t] r2.res := by
    rcases hb : regionResBuf σ exportReg with _ | ⟨D, n⟩
    · have hO : (nfAbiNames fname σ).outArg = "" := by
        clear * - hσ hb
        simp_all [RegionAllocMapDom.layoutOkB, nfAbiNames]
      rw [hO]
      clear * -
      unfold resAliasOf
      split <;> split <;> simp_all
    · rw [hout D n hb]
      rfl
  have hcanon : ∀ Pre : Lcmd,
      (Pre = [] ∨ Pre = arrBasePins (nfAbiNames fname σ)
        (regionAllocCode (allocKeep [t] r2.res) (r2.code ++ regionLprogCopy (nfAbiNames fname σ)
            none [t] r2.code r2.res)
          [] (resAliasOf none (some (nfAbiNames fname σ).outArg) [t] r2.res))) →
      canonicalizeMemrefThread (Pre
        ++ ((regionAllocCode (allocKeep [t] r2.res)
            (r2.code ++ regionLprogCopy (nfAbiNames fname σ) none [t] r2.code r2.res) []
            (resAliasOf none (some (nfAbiNames fname σ).outArg) [t] r2.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩]))
      = Pre ++ ((regionAllocCode (allocKeep [t] r2.res)
            (r2.code ++ regionLprogCopy (nfAbiNames fname σ) none [t] r2.code r2.res) []
            (resAliasOf none (some (nfAbiNames fname σ).outArg) [t] r2.res)).map
          (fun i => (⟨0, i.1⟩ : Linstr)) ++ [⟨0, .Lret⟩]) := by
    intro Pre hPre
    refine canonicalizeMemrefThread_of_storeOwnBase fun i hi => ?_
    rcases List.mem_append.mp hi with hi | hi
    · rcases hPre with rfl | rfl
      · cases hi
      · unfold arrBasePins at hi
        dsimp only at hi
        split at hi
        · cases hi
        · rw [List.mem_singleton.mp hi]
          exact storeOwnBase_livepin _ _
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
        exact storeOwnBase_allocPrep (storeOwnBase_backEdgePins hst) j hj
      · rw [List.mem_singleton.mp hi]
        intro dst opn base x s rest he
        cases he
  have hshape : ∀ i ∈ r2.code, RegionAllocMapDom.ShapeB i.1 := fun i hi =>
    (hX.mnemDom hp hcf i hi).2.2
  have hco : ∀ i ∈ r2.code, CoShape i := by
    obtain ⟨r0, h0, he | he⟩ := hX <;> subst r2
    · exact exportR_coShape _ _ p _ _ r0 h0
    · exact forall_mem_regionWebs (P := CoShape) (fun σ i hi => coShape_renArr σ hi) ex r0 _ _
        (exportR_coShape _ _ p _ _ r0 h0)
  have hcall : bodyHasCall (regionAllocBody (nfAbiNames fname σ) (nfCtx σ).length [t] r2)
      = false :=
    RegionAllocMapDom.bodyHasCall_of_shapeB
      (RegionAllocMapDom.shapeB_regionAllocBody (nfAbiNames fname σ) _ [t] r2 hshape)
  have hvec :=
    ((RegionAllocMapDom.regionAllocBody_dom (nfAbiNames fname σ) p hp hcf hX).2.2 hsize).1
  have hent := hE σ exportReg body t hRA hArg (RegionAllocMapDom.nfCtx_length σ).le
    (fun n _ => hvec n) hfa (fun i hi => (hX.mnemDom hp hcf i hi).1)
    (fun i hi => (hX.mnemDom hp hcf i hi).2.1) rfl
  exact hM body t hfa rfl hsize
    (hcov_regionCoParts σ exportReg (nfAbiNames fname σ) r2 body t
      (regionAllocBody (nfAbiNames fname σ) (nfCtx σ).length [t] r2) hRA hout hcopy hrr hco
      (regionAllocBody_split_prep _ _ t r2 hshape hcanon)
      (fun A hA => regIdx?_srcOf_of_hw (hArg A hA))
      (shadowCall?_allocCo_of_shapeB hshape) hcall hvec hent) hnp

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal
