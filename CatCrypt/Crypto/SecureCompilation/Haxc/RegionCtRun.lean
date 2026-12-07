/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionGate

/-!
# Constant time of the gate at a code given by its virtual body

The constant-time theorem of the gate `regionCtB` at an exported code `r` of `RegionExp`,
`regionWide_bytes_ct_of_regionExp`, reads of `r` only one fact: the virtual body
`argBind σ nm ++ regionCoCodeN σ nm t r.code r.res` is constant time on the traced flag machine
between the entry states of `RegionVirtPub`, and has a terminating traced run from each of
them, at every frame map and every map of array names that fixes the argument names. This
file names that fact `RegionVirtCT` at an arbitrary code `code` and returned operands `res`,
states the theorems of the gate from the fused code to the decoded bytes under it
(`regionFused_memFCT_of_virtCT`, `regionRef_memFCT_of_virtCT`, `regionImgPub_tvPub_of_virtCT`,
`regionImage_memFCT_of_virtCT`, `regionWide_bytes_ct_of_virtCT`), proves `RegionVirtCT` at an
exported code (`regionVirtCT_of_regionExp`), and derives the theorem at an exported code from
them (`regionWide_bytes_ct_of_regionExp`).

## Main definitions

* `RegionVirtCT`: the virtual body of a code is constant time and has terminating traced runs
  between the public entry states.

## Main results

* `regionVirtCT_of_regionExp`: an exported code of `RegionExp` satisfies `RegionVirtCT`.
* `regionWide_bytes_ct_of_virtCT`: the decoded bytes of a body that passes the gate and the
  event check at a code with `RegionVirtCT` are constant-time.
* `regionWide_bytes_ct_of_regionExp`: the same at an exported code of `RegionExp` that passes
  `RegionWebsLeak`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionCtRun

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (lsemFuelMemF LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf_isLopn movesOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (virtImg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes (encodeLfundefBytes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (printedAddrWB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx (imgGateCW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.IdxInvCheck (runIdxOk_of_idxInvCheckB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCellFold (Slots)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCells (cellIdx frameC
  frameMarkC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (baseR)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CellFoldLReg (cellFoldLR)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (baseRF slotArrR_cases mem_faSlotsOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagPrefix (CtlOK)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemFuseMulHi (fuseMulHiRM)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHiAbi (e64_of_abiEntryM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFLeak (FRun MemFCT fRun_unique
  lsemFuelMemFLeak instrLeakB)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAllocLeak (SimPub EntryAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeak (movesOf_quiet)
open CatCrypt.Crypto.SecureCompilation.CT (CTLeak)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAllocLeak (fRun_coalesce_prefix
  memFCT_coalesce_prefix fRun_renameLoop memFCT_renameLoop fRun_live_prefix memFCT_live_prefix
  memFCT_of_fRun_map RenStart)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeak (NoCArr
  fuseMulHi_lsemFuelMemFLeak_pre)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemFuseMulHi (E64)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedTVLeak (ownedCheckML
  memFCT_of_ownedCheckML TVPub)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageLoopWLeak (GTr foldG gTr_eq)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem (LstateA)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (lsemFuelMemFk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (ImgRel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeakPhys (AddrPub ARun)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCellsLeak (SafeHaltW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (frameP)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (frameRsp)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (Params RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT (RunL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin (JInstr)
open CatCrypt.Crypto.SecureCompilation.CT (ConstantTimeRel)
open CatCrypt.Crypto.SecureCompilation.Haxc

/-! ## 1. The virtual body of the code given to the gate -/

/-- **Constant time of the virtual body of a code given to the gate.** The virtual body
    `argBind σ nm ++ regionCoCodeN σ nm t code res` of the code `code` and the returned operands
    `res` is constant time on the traced flag machine between the entry states of
    `RegionVirtPub` of `p` at the frame map `fr` and the map `un` of array names, and has a
    terminating traced run from each of them, at every `fr` and every `un` that fixes the
    argument names. -/
def RegionVirtCT (σ : AbiLayout) (nm : String → String) (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} (p : NFProg jasminDialect Γ ts)
    (L : Labels Γ) (Pre : AState → Prop) (t : JasminTy) (code : List LinstrRM)
    (res : List LOperand) : Prop :=
  ∀ (fr : AState → String → Option (BitVec 64)) (un : String → String),
    (∀ j, j < σ.args.length → un (argName j) = argName j) →
    MemFCT (singletonProgM fn (argBind σ nm ++ regionCoCodeN σ nm t code res))
        (RegionVirtPub σ nm fn fuel p L Pre fr un)
      ∧ HasRuns (singletonProgM fn (argBind σ nm ++ regionCoCodeN σ nm t code res))
        (RegionVirtPub σ nm fn fuel p L Pre fr un)

/-- **The virtual body of an exported code is constant time.** For a program of
    `RegionExportable` without a `call` that is constant time at the source events, an
    exported code `r` of `RegionExp fn p (regionWebsEx σ nm) r` that passes the event check
    `RegionWebsLeak` satisfies `RegionVirtCT` at its code and returned operands: without a
    result copy by `regionVirt_memFCT_of_regionExp` and `regionVirtPub_simPub_of_regionExp`,
    with one by their copy forms. -/
theorem regionVirtCT_of_regionExp (Pj : JLeakParams) {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) (hc : p.callFree = true) {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {r : Exported} (hr : RegionExp fn p (regionWebsEx σ nm) r)
    (hx : RegionWebsLeak fn p (regionWebsEx σ nm) r) :
    RegionVirtCT σ nm fn fuel p L Pre t r.code r.res := by
  intro fr un hU
  cases hcp : regionCopy σ nm t none r.code r.res with
  | none =>
      have e0 : argBind σ nm ++ regionCoCodeN σ nm t r.code r.res
          = argBind σ nm ++ r.code ++ movesOf (regionRet σ nm t r.res).toList := by
        simp only [regionCoCodeN, hcp, regionCoCode, List.append_assoc]
      rw [e0]
      exact ⟨regionVirt_memFCT_of_regionExp Pj σ nm fn fuel hp hc hct hr hx _ _ _ hU,
        fun s₁ s₂ h =>
          (regionVirtPub_simPub_of_regionExp Pj σ nm fn fuel hp hct hr _ _ _ hU h).2.2.2⟩
  | some c =>
      obtain ⟨src, D, m⟩ := c
      obtain ⟨-, ht, ⟨op, hop, hsrc⟩, hD, hm, hfr⟩ := regionCopy_some hcp
      subst ht
      have e0 : argBind σ nm ++ regionCoCodeN σ nm (.stackArr 64 m) r.code r.res
          = argBind σ nm ++ r.code ++ resCopyCode src D m := by
        simp only [regionCoCodeN, hcp, regionCoCode, regionRet, Option.toList, movesOf,
          List.map_nil, List.append_nil, List.append_assoc]
      have hsrc' : ∀ op', r.res = [op'] → operandName op' = src := fun op' h => by
        rw [hop] at h; obtain rfl := (List.cons.inj h).1; exact hsrc
      rw [e0]
      have hDex := regionCopy_mem_regionWebsEx hcp
      exact ⟨regionVirt_memFCT_copy_of_regionExp Pj σ nm fn fuel hp hc hct hr hx _ _ hU hsrc'
          hD hDex hm hfr,
        fun s₁ s₂ h => (regionVirtPub_simPub_copy_of_regionExp Pj σ nm fn fuel hp hct hr _ _
          hU hsrc' hD hDex hm hfr h).2.2.2⟩

/-! ## 2. The gate under `RegionVirtCT` -/

/-- **Constant time of the fused code of the gate at a code given by its virtual body.**
    Let the code `code` and the returned operands `res` pass the gate `regionCoB` and the check
    of the events `regionLeakB` against the printed body `body`, and let their virtual body
    satisfy `RegionVirtCT`. The code `d.fused` of the parts `d := regionCoParts` is constant
    time on the traced flag machine between the entry states of `RegionVirtPub` at the frame of
    `body` and the map `unren d.ps` of array names, and it has a terminating traced run from
    each of them. The steps are those of the gate: the coalescing (`memFCT_coalesce_prefix`),
    the pairs (`memFCT_renameLoop`), the register merge (`memFCT_live_prefix`), the array
    self-moves (`selfNop_memFCT`) and the multiplication fusion
    (`fuseMulHi_lsemFuelMemFLeak_pre`). -/
theorem regionFused_memFCT_of_virtCT {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {L : Labels Γ} {Pre : AState → Prop} {code : List LinstrRM} {res : List LOperand}
    (hV : RegionVirtCT σ nm fn fuel p L Pre t code res) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (hlk : regionLeakB σ nm body t code res cert = true) :
    MemFCT (singletonProgM fn (regionCoParts σ nm body t code res cert).fused)
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body)
          (unren (regionCoParts σ nm body t code res cert).ps))
      ∧ HasRuns (singletonProgM fn (regionCoParts σ nm body t code res cert).fused)
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body)
          (unren (regionCoParts σ nm body t code res cert).ps)) := by
  rw [regionCoB_none] at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hcl, hco⟩, hfix⟩, ⟨⟨⟨⟨⟨⟨⟨⟨hren, -⟩, -⟩, -⟩, hmg⟩, hnop⟩, hsite⟩, -⟩, -⟩⟩ := hg
  simp only [regionLeakB, Bool.and_eq_true] at hlk
  obtain ⟨⟨⟨⟨hlfix, hna⟩, hl1⟩, hl2⟩, -⟩ := hlk
  generalize hd : regionCoParts σ nm body t code res cert = d
    at hren hmg hnop hsite hl1 hl2 ⊢
  have hnopE : d.nop = selfNop d.pre.length
      (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) := by
    rw [← hd]; rfl
  have href : d.fused
      = if d.sites then d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length) else d.nop := by
    rw [← hd]; rfl
  have hpre : d.pre = argBind σ nm ++ movesOf d.ps := by rw [← hd]; rfl
  have hren' : d.ren = (regionCoBody σ nm t code res).map (renRM (renOf d.ps)) := by
    rw [← hd]; rfl
  have hmerged : d.merged = d.ren.map (renRM (renOf d.tau)) := by rw [← hd]; rfl
  have RF := renB_spec hren
  have hU : ∀ j, j < σ.args.length → unren d.ps (argName j) = argName j :=
    fun j hj => (RF.unr j hj).1
  have hlopA : ∀ i ∈ argBind σ nm, IsLopn i := movesOf_isLopn _
  have hqA : ∀ i ∈ argBind σ nm, ∀ x, instrLeakB x i = [] := movesOf_quiet _
  have hlop : ∀ i ∈ d.pre, IsLopn i := fun i hi => by
    rw [hpre] at hi
    exact (List.mem_append.mp hi).elim (movesOf_isLopn _ i) (movesOf_isLopn _ i)
  have hq : ∀ i ∈ d.pre, ∀ x, instrLeakB x i = [] := fun i hi => by
    rw [hpre] at hi
    exact (List.mem_append.mp hi).elim (movesOf_quiet _ i) (movesOf_quiet _ i)
  have hE : ∀ s, RegionVirtEntry σ nm fn (frameE body) (unren d.ps) s →
      (EntryAt fn s ∧ RenStart (argBind σ nm) d.ps
          (· ∈ loopNames (regionCoBody σ nm t code res)) s)
        ∧ E64 (fuseRegs σ nm) s.prog.base := by
    rintro _ ⟨sa, E, hS, rfl⟩
    have habi := entryV_abiEntry (sa := sa) (un := unren d.ps) E.argF E.argG hU
    refine ⟨⟨⟨rfl, habi.pc⟩, renStart_entryV fn (frameE body sa) RF sa⟩, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact e64_of_abiEntryM habi x hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact congrArg (·.1) (entryV_srcOf (un := unren d.ps) hS ha)
  have hG : ∀ s₁ s₂, RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps) s₁ s₂ →
      EntryAt fn s₁ ∧ EntryAt fn s₂ := fun s₁ s₂ h =>
    ⟨(hE _ (regionVirtPub_entry h).1).1.1, (hE _ (regionVirtPub_entry h).2).1.1⟩
  have h0 := hV (frameE body) (unren d.ps) hU
  have hcls : ∀ i ∈ regionCoCodeN σ nm t code res, CtlOK i := fun i hi =>
    (clsB_ctl_cond (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcl i hi)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcl i hi)).2).1
  have hfix' : ∀ x ∈ tabAt (liveArrTab (regionCoCodeN σ nm t code res)
      (regionCoObs t (regionOutN σ nm t code res))) 0,
      regionAliasN σ nm t res (regionCoCodeN σ nm t code res) x = x :=
    fun x hx => by simpa using List.all_eq_true.mp hfix x hx
  have h1 : MemFCT (singletonProgM fn (argBind σ nm ++ regionCoBody σ nm t code res))
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps))
      ∧ HasRuns (singletonProgM fn (argBind σ nm ++ regionCoBody σ nm t code res))
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps)) :=
    memFCT_step (G := EntryAt fn) hG
      (fun s hs hrun => by
        obtain ⟨⟨b0, lfn⟩, zf⟩ := s
        obtain ⟨rfl, h0'⟩ := hs
        obtain ⟨ℓ, hℓ⟩ := hrun
        obtain ⟨T, -, hT⟩ := fRun_coalesce_prefix hlopA hcls hco hlfix hfix' b0 zf h0' hℓ
        exact ⟨_, hT⟩)
      (memFCT_coalesce_prefix hlopA hqA hcls hco hlfix hfix') h0
  have hNA : ∀ i ∈ regionCoBody σ nm t code res, NoCArr i.1 := fun i hi =>
    noCArr_of_constArrFreeB (List.all_eq_true.mp hna i hi)
  have h2 : MemFCT (singletonProgM fn (d.pre ++ d.ren))
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps))
      ∧ HasRuns (singletonProgM fn (d.pre ++ d.ren))
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps)) := by
    rw [hpre, hren']
    exact memFCT_step
      (G := fun s => EntryAt fn s ∧ RenStart (argBind σ nm) d.ps
        (· ∈ loopNames (regionCoBody σ nm t code res)) s)
      (fun s₁ s₂ h => ⟨(hE _ (regionVirtPub_entry h).1).1, (hE _ (regionVirtPub_entry h).2).1⟩)
      (fun s hs hrun => by
        obtain ⟨ℓ, hℓ⟩ := hrun
        exact ⟨_, fRun_renameLoop fn _ _ d.ps _ hlopA hqA RF.ctl RF.cond RF.ren RF.names RF.nd
          RF.ts RF.tgt RF.fresh hNA hs.1 hs.2 hℓ⟩)
      (memFCT_renameLoop fn _ _ d.ps _ hlopA hqA RF.ctl RF.cond RF.ren RF.names RF.nd RF.ts
        RF.tgt RF.fresh hNA) h1
  have h3 : MemFCT (singletonProgM fn (d.pre ++ d.merged))
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps))
      ∧ HasRuns (singletonProgM fn (d.pre ++ d.merged))
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps)) := by
    simp only [regionMergeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmg
    by_cases hnil : d.tau = []
    · rw [hmerged, hnil, map_renRM_renOf_nil]
      exact h2
    · have hck := (hmg.resolve_left hnil).1
      have hl1' : regLeakB (renOf d.tau) d.pre d.ren (tabAt d.live) = true := by
        rcases Bool.or_eq_true_iff.mp hl1 with h | h
        · exact absurd (beq_iff_eq.mp h) hnil
        · exact h
      have hC := liveCert_of_regCoB fn hlop hck
      have hX := leakCert_of_regLeakB fn hl1'
      have hck' := hck
      simp only [regCoB, Bool.and_eq_true, beq_iff_eq] at hck'
      obtain ⟨⟨⟨-, hAN⟩, hentL⟩, -⟩ := hck'
      have hr' : ∀ x, x ∈ liveAt (tabAt d.live) (d.pre ++ d.ren).length d.pre.length →
          renOf d.tau x = x := fun x hx => by simpa using List.all_eq_true.mp hentL x hx
      have ha' : ∀ x, x ∈ d.arrs → renOf d.tau x = x := fun x hx => by
        simpa using List.all_eq_true.mp hAN x hx
      rw [hmerged]
      exact memFCT_step (G := EntryAt fn) hG
        (fun s hs hrun => by
          obtain ⟨⟨b0, lfn⟩, zf⟩ := s
          obtain ⟨rfl, h0'⟩ := hs
          obtain ⟨ℓ, hℓ⟩ := hrun
          obtain ⟨T, -, hT⟩ := fRun_live_prefix hlop hC hX hr' ha' b0 zf h0' hℓ
          exact ⟨_, hT⟩)
        (memFCT_live_prefix hlop hq hC hX hr' ha') h2
  simp only [regionNopB, Bool.and_eq_true] at hnop
  have h4 : MemFCT (singletonProgM fn d.nop)
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps))
      ∧ HasRuns (singletonProgM fn d.nop)
        (RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps)) := by
    rw [hnopE]
    exact memFCT_step (G := EntryAt fn) hG
      (fun s hs hrun => by
        obtain ⟨⟨b0, lfn⟩, zf⟩ := s
        obtain ⟨rfl, h0'⟩ := hs
        obtain ⟨ℓ, hℓ⟩ := hrun
        obtain ⟨k, t', hk⟩ := lsemFuelMemF_of_fRun hℓ
        obtain ⟨t'', ht'', -⟩ := selfNop_run (fn := lfn) hlop hnop.1 b0 h0' zf k t' hk
        exact fRun_of_lsemFuelMemF ht'')
      (selfNop_memFCT hlop hq hnop.1 (leakCert_of_regLeakB fn hl2)) h3
  rw [href]
  cases hS : d.sites with
  | false => exact h4
  | true =>
      simp only [regionSitesB, hS, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsite
      obtain ⟨⟨hfuse, -⟩, -⟩ := hsite
      have hsplit : d.nop = d.pre ++ d.nop.drop d.pre.length := by
        conv_lhs => rw [← List.take_append_drop d.pre.length d.nop]
        rw [hnopE, selfNop_take, List.take_left']
        rfl
      rw [hsplit] at h4
      exact memFCT_step (G := fun s => EntryAt fn s ∧ E64 (fuseRegs σ nm) s.prog.base)
        (fun s₁ s₂ h => ⟨⟨(hE _ (regionVirtPub_entry h).1).1.1, (hE _ (regionVirtPub_entry h).1).2⟩,
          ⟨(hE _ (regionVirtPub_entry h).2).1.1, (hE _ (regionVirtPub_entry h).2).2⟩⟩)
        (fun s hs hrun => by
          obtain ⟨ℓ, k, t', hk⟩ := hrun
          obtain ⟨k', t'', h'⟩ :=
            fuseMulHi_lsemFuelMemFLeak_pre hfuse fn s hs.1.2 hs.2 k _ hk
          exact ⟨_, k', t'', h'⟩)
        (memFCT_of_fRun_map id fun s ℓ hs hrun => by
          obtain ⟨k, t', hk⟩ := hrun
          obtain ⟨k', t'', h'⟩ :=
            fuseMulHi_lsemFuelMemFLeak_pre hfuse fn s hs.1.2 hs.2 k _ hk
          exact ⟨k', t'', h'⟩) h4

/-- **Constant time of the reference of the gate at a code given by its virtual body.**
    Under the hypotheses of `regionFused_memFCT_of_virtCT`, the reference `d.ref` of the parts
    `d := regionCoParts` is constant time on the traced flag machine between the entry states
    of `RegionImgPub` at the pairs `d.ps` and the cell arrays `d.cells`, and it has a
    terminating traced run from each of them. Without a cell array the reference is the code
    `d.fused`; with cell arrays its trace is computed along the run of the code of `d.fused`
    behind the prefix (`prefixFold_gtr`), and two traces computed along runs with equal events
    are equal (`ImageLoopWLeak.gTr_eq`). -/
theorem regionRef_memFCT_of_virtCT {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {L : Labels Γ} {Pre : AState → Prop} {code : List LinstrRM} {res : List LOperand}
    (hV : RegionVirtCT σ nm fn fuel p L Pre t code res) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (hlk : regionLeakB σ nm body t code res cert = true) :
    MemFCT (singletonProgM fn (regionCoParts σ nm body t code res cert).ref)
        (RegionImgPub σ nm fn fuel p L Pre body (regionCoParts σ nm body t code res cert).ps
          (regionCoParts σ nm body t code res cert).cells)
      ∧ HasRuns (singletonProgM fn (regionCoParts σ nm body t code res cert).ref)
        (RegionImgPub σ nm fn fuel p L Pre body (regionCoParts σ nm body t code res cert).ps
          (regionCoParts σ nm body t code res cert).cells) := by
  obtain ⟨hFct, hFruns⟩ := regionFused_memFCT_of_virtCT fn fuel hV hg hlk
  rw [regionCoB_none] at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨hren, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hfold⟩, himg⟩⟩ := hg
  have hcellsSub := regionCoParts_cells_sub σ nm body t code res cert none
  generalize hd : regionCoParts σ nm body t code res cert = d
    at hFct hFruns hren hfold himg hcellsSub ⊢
  have hrefE : d.ref = if d.cells.isEmpty then d.fused
      else d.pre ++ (cellFoldLR d.cells [] (d.fused.drop d.pre.length)).getD
        (d.fused.drop d.pre.length) := by
    rw [← hd]; rfl
  have hV' : ∀ s₁ s₂, RegionImgPub σ nm fn fuel p L Pre body d.ps d.cells s₁ s₂ →
      ∃ sa₁ sa₂, RegionVirtPub σ nm fn fuel p L Pre (frameE body) (unren d.ps)
          { prog := { base := entryV σ (frameE body sa₁) sa₁ (unren d.ps), lfn := fn },
            zf := false }
          { prog := { base := entryV σ (frameE body sa₂) sa₂ (unren d.ps), lfn := fn },
            zf := false }
        ∧ EntryFacts σ nm (frameE body sa₁) ∧ EntryFacts σ nm (frameE body sa₂)
        ∧ ArgSrc σ nm (frameE body sa₁) sa₁ ∧ ArgSrc σ nm (frameE body sa₂) sa₂
        ∧ s₁ =
          { prog := { base := emptiedEntry σ d.ps d.cells body sa₁, lfn := fn }, zf := false }
        ∧ s₂ =
          { prog := { base := emptiedEntry σ d.ps d.cells body sa₂, lfn := fn }, zf := false } := by
    rintro s₁ s₂ ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, R₁, R₂, P₁, P₂, h₁, h₂, hden⟩
    have S₁ := E₁.argSrc R₁.stackIn
    have S₂ := E₂.argSrc R₂.stackIn
    exact ⟨sa₁, sa₂, ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, S₁, S₂, R₁, R₂, P₁, P₂, rfl, rfl,
      hden⟩, E₁, E₂, S₁, S₂, h₁, h₂⟩
  by_cases hce : d.cells = []
  · have hrefF : d.ref = d.fused := by
      rw [hrefE, hce]
      rfl
    have hent : ∀ sa, emptiedEntry σ d.ps d.cells body sa
        = entryV σ (frameE body sa) sa (unren d.ps) := by
      intro sa
      rw [hce]
      rfl
    rw [hrefF]
    refine ⟨fun s₁ s₂ ℓ₁ ℓ₂ h => ?_, fun s₁ s₂ h => ?_⟩
    · obtain ⟨sa₁, sa₂, hv, -, -, -, -, rfl, rfl⟩ := hV' s₁ s₂ h
      rw [hent, hent]
      exact hFct _ _ ℓ₁ ℓ₂ hv
    · obtain ⟨sa₁, sa₂, hv, -, -, -, -, rfl, rfl⟩ := hV' s₁ s₂ h
      rw [hent, hent]
      exact hFruns _ _ hv
  · have hne : d.cells.isEmpty = false := by
      cases hc : d.cells with
      | nil => exact absurd hc hce
      | cons _ _ => rfl
    simp only [regionFoldB, hne, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hfold
    obtain ⟨hfS, hpsC⟩ := hfold
    obtain ⟨L2, hL2⟩ := Option.isSome_iff_exists.mp hfS
    have hrefC : d.ref = d.pre ++ L2 := by
      rw [hrefE, hne, hL2]
      rfl
    have hpre : d.pre = argBind σ nm ++ movesOf d.ps := by rw [← hd]; rfl
    have hnopE : d.nop = selfNop d.pre.length
        (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) := by
      rw [← hd]; rfl
    have hfusedE : d.fused
        = if d.sites then d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length) else d.nop := by
      rw [← hd]; rfl
    have hsplit : d.nop = d.pre ++ d.nop.drop d.pre.length := by
      conv_lhs => rw [← List.take_append_drop d.pre.length d.nop]
      rw [hnopE, selfNop_take, List.take_left']
      rfl
    have hsplitF : d.fused = d.pre ++ d.fused.drop d.pre.length := by
      rw [hfusedE]
      cases d.sites with
      | true =>
          change d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length)
            = d.pre ++ (d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length)).drop d.pre.length
          rw [List.drop_left']
          rfl
      | false => exact hsplit
    have hI := himg
    simp only [renImageB, Bool.and_eq_true] at hI
    have N := X86Backend.ImageAddrRouteW.cellNamesRB_spec (cellsFrameB_spec hI.1.2).1
    have RF := renB_spec hren
    have hlop : ∀ i ∈ d.pre, IsLopn i := fun i hi => by
      rw [hpre] at hi
      exact (List.mem_append.mp hi).elim (movesOf_isLopn _ i) (movesOf_isLopn _ i)
    have hq : ∀ i ∈ d.pre, ∀ x, instrLeakB x i = [] := fun i hi => by
      rw [hpre] at hi
      exact (List.mem_append.mp hi).elim (movesOf_quiet _ i) (movesOf_quiet _ i)
    have key : ∀ sa, EntryFacts σ nm (frameE body sa) → ArgSrc σ nm (frameE body sa) sa →
        ∀ (f : Nat) (tF : LstateMF) (ℓ : List CTLeak),
        lsemFuelMemFLeak (singletonProgM fn d.fused) f
          { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn },
            zf := false } = some (tF, ℓ) →
        ∃ (sX : LstateMF) (g : List CTLeak), sX.prog.lfn = fn ∧ sX.prog.base.lpc = 0
          ∧ FRun (singletonProgM fn (d.fused.drop d.pre.length)) sX ℓ
          ∧ GTr (foldG L2) (singletonProgM fn (d.fused.drop d.pre.length)) sX g
          ∧ FRun (singletonProgM fn d.ref)
            { prog := { base := emptiedEntry σ d.ps d.cells body sa, lfn := fn },
              zf := false } g := by
      intro sa E hS f tF ℓ h
      rw [hsplitF] at h
      rw [hrefC]
      refine prefixFold_gtr N.slots N.dist hlop hq hL2 fn rfl rfl (fun b1 z1 hb1 => ?_) h
      obtain ⟨b1C, hb1C, hC1⟩ := X86Backend.ImageAddrRouteW.subCells_prefix (nm := nm)
        (seeds := []) hcellsSub E hS N (fun j hj => (RF.unr j hj).2) rfl hpsC
        (by rw [List.append_nil, ← hpre]; exact hb1)
      rw [List.append_nil, ← hpre] at hb1C
      exact ⟨b1C, hb1C, hC1⟩
    refine ⟨fun s₁ s₂ ℓ₁ ℓ₂ h hr₁ hr₂ => ?_, fun s₁ s₂ h => ?_⟩
    · obtain ⟨sa₁, sa₂, hv, E₁, E₂, S₁, S₂, rfl, rfl⟩ := hV' s₁ s₂ h
      obtain ⟨⟨ℓF₁, fF₁, tF₁, hF₁⟩, ⟨ℓF₂, fF₂, tF₂, hF₂⟩⟩ := hFruns _ _ hv
      obtain rfl : ℓF₁ = ℓF₂ := hFct _ _ _ _ hv ⟨fF₁, tF₁, hF₁⟩ ⟨fF₂, tF₂, hF₂⟩
      obtain ⟨sX₁, g₁, hfn₁, hpc₁, ⟨fX₁, tX₁, hX₁⟩, hG₁, hR₁⟩ := key sa₁ E₁ S₁ _ _ _ hF₁
      obtain ⟨sX₂, g₂, hfn₂, hpc₂, ⟨fX₂, tX₂, hX₂⟩, hG₂, hR₂⟩ := key sa₂ E₂ S₂ _ _ _ hF₂
      rw [fRun_unique hr₁ hR₁, fRun_unique hr₂ hR₂]
      exact gTr_eq _ fn _ fX₁ sX₁ tX₁ _ hX₁ fX₂ sX₂ tX₂ hX₂ hfn₁ hfn₂
        (hpc₁.trans hpc₂.symm) g₁ g₂ hG₁ hG₂
    · obtain ⟨sa₁, sa₂, hv, E₁, E₂, S₁, S₂, rfl, rfl⟩ := hV' s₁ s₂ h
      obtain ⟨⟨ℓF₁, fF₁, tF₁, hF₁⟩, ⟨ℓF₂, fF₂, tF₂, hF₂⟩⟩ := hFruns _ _ hv
      obtain ⟨-, g₁, -, -, -, -, hR₁⟩ := key sa₁ E₁ S₁ _ _ _ hF₁
      obtain ⟨-, g₂, -, -, -, -, hR₂⟩ := key sa₂ E₂ S₂ _ _ _ hF₂
      exact ⟨⟨g₁, hR₁⟩, ⟨g₂, hR₂⟩⟩

/-- **The states `RegionImgPub` relates are public-equal entry states of the reference with
    halting checked runs**, under the hypotheses of `regionFused_memFCT_of_virtCT`: the run of
    the reference from an entry state of a machine state in `σ.Regions` is in bounds by the
    bounds invariant of the gate (`idxInvCheckB`). -/
theorem regionImgPub_tvPub_of_virtCT {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {L : Labels Γ} {Pre : AState → Prop} {code : List LinstrRM} {res : List LOperand}
    (hV : RegionVirtCT σ nm fn fuel p L Pre t code res) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (hlk : regionLeakB σ nm body t code res cert = true)
    {s₁ s₂ : LstateMF}
    (h : RegionImgPub σ nm fn fuel p L Pre body (regionCoParts σ nm body t code res cert).ps
      (regionCoParts σ nm body t code res cert).cells s₁ s₂) :
    TVPub fn (regionCoParts σ nm body t code res cert).ref
      (RegionImgPub σ nm fn fuel p L Pre body (regionCoParts σ nm body t code res cert).ps
        (regionCoParts σ nm body t code res cert).cells) s₁ s₂ := by
  obtain ⟨-, hruns⟩ := regionRef_memFCT_of_virtCT fn fuel hV hg hlk
  rw [regionCoB_none] at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, ⟨-, himg⟩⟩ := hg
  generalize regionCoParts σ nm body t code res cert = d at hruns himg h ⊢
  simp only [renImageB, Bool.and_eq_true] at himg
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hidx⟩, -⟩, -⟩, -⟩, -⟩, hN⟩, -⟩ := himg
  have N := X86Backend.ImageAddrRouteW.cellNamesRB_spec (cellsFrameB_spec hN).1
  have hgpN : ∀ x, gpOk x = true → cellIdx d.cells x = none := by
    intro x hx
    cases hcx : cellIdx d.cells x with
    | none => rfl
    | some _ =>
        have := N.gp x (by rw [hcx]; rfl)
        rw [hx] at this
        cases this
  have hck : ∀ sa, EntryFacts σ nm (frameE body sa) → σ.Regions sa →
      (∃ ℓ, FRun (singletonProgM fn d.ref)
        { prog := { base := emptiedEntry σ d.ps d.cells body sa, lfn := fn }, zf := false }
        ℓ) →
      ∃ f u, JasminLsemMemChecked.lsemFuelMemFk true (singletonProgM fn d.ref) f
        { prog := { base := emptiedEntry σ d.ps d.cells body sa, lfn := fn }, zf := false }
          = some u := by
    rintro sa E hreg ⟨ℓ, hℓ⟩
    obtain ⟨k, u, hk⟩ := lsemFuelMemF_of_fRun hℓ
    have hents := boundFacts_entryV (nm := nm)
      (fr := frameC (baseR σ sa d.ps) d.cells (frameE body sa)) (un := unren d.ps) hreg
      fun b hb => by
        obtain ⟨h1, h2, h3⟩ := E.bnds b hb
        refine ⟨h1, h2, ?_⟩
        simp only [frameC, hgpN _ h1]
        exact h3
    exact ⟨k, u, JasminLsemMemChecked.lsemFuelMemFk_of_runIdxOk true _ k _ u hk
      (runIdxOk_of_idxInvCheckB hidx fn _ u rfl rfl (hents _) k hk)⟩
  have h' := h
  obtain ⟨sa₁, sa₂, -, -, -, -, -, E₁, E₂, hR₁, hR₂, -, -, rfl, rfl, -⟩ := h'
  exact ⟨h, rfl, rfl, rfl, rfl, hck sa₁ E₁ hR₁ (hruns _ _ h).1, hck sa₂ E₂ hR₂ (hruns _ _ h).2⟩

/-- **Constant time of the image of the cell body at a code given by its virtual body.**
    Under the hypotheses of `regionFused_memFCT_of_virtCT`, the image of the cell body of the
    printed body `body` at the slot map `regionSl σ nm body d` of the parts `d` is constant
    time on the traced flag machine between the entry states of `RegionImgPub`: the check on
    traced runs `ownedCheckML` of `regionLeakB` carries the constant time of the reference to
    the image (`OwnedTVLeak.memFCT_of_ownedCheckML`). -/
theorem regionImage_memFCT_of_virtCT {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {L : Labels Γ} {Pre : AState → Prop} {code : List LinstrRM} {res : List LOperand}
    (hV : RegionVirtCT σ nm fn fuel p L Pre t code res) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (hlk : regionLeakB σ nm body t code res cert = true) :
    MemFCT (singletonProgM fn
        (virtImg (regionSl σ nm body (regionCoParts σ nm body t code res cert))
          (cellBody (regionSl σ nm body (regionCoParts σ nm body t code res cert)) body)))
      (RegionImgPub σ nm fn fuel p L Pre body (regionCoParts σ nm body t code res cert).ps
        (regionCoParts σ nm body t code res cert).cells) := by
  have hml : ownedCheckML (regionCoParts σ nm body t code res cert).outs
      (regionCoParts σ nm body t code res cert).ref
      (virtImg (regionSl σ nm body (regionCoParts σ nm body t code res cert))
        (cellBody (regionSl σ nm body (regionCoParts σ nm body t code res cert)) body))
      = true := by
    have h := hlk
    simp only [regionLeakB, Bool.and_eq_true] at h
    exact h.2
  exact memFCT_mono
    (fun s₁ s₂ h => regionImgPub_tvPub_of_virtCT fn fuel hV hg hlk h)
    (memFCT_of_ownedCheckML hml fn (regionRef_memFCT_of_virtCT fn fuel hV hg hlk).1)

/-! ## 3. The decoded bytes -/

/-- **Constant time of the decoded bytes of a printed body that passes the gate with carry
    chains, at a code given by its virtual body.** Let the code `code` and the returned
    operands `res` pass the gate `regionCoB` and the check of the events `regionLeakB` against
    the printed body `body`, let their virtual body satisfy `RegionVirtCT`, let `body` be in
    the class `printedAddrWB`, and let its cell body at the slot map `regionSl σ nm body d` of
    the parts `d` pass the gate `imgGateCW` at the frame marks with the cells of `d.cells`.
    Every decoding of the function bytes of `body` is constant time under the regime `doitm`
    and any side condition between machine states related by `RegionBytePub`. The image of the
    cell body is constant time by `regionImage_memFCT_of_virtCT`; the address machine by
    `ImageLoopWLeak.cell_image_addr_ctCW'`; the decoded bytes by
    `ImageStraightCellsCT.bytesTraceW_of_printedAddrWB`. -/
theorem regionWide_bytes_ct_of_virtCT {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {L : Labels Γ} {Pre : AState → Prop} {code : List LinstrRM} {res : List LOperand}
    (hV : RegionVirtCT σ nm fn fuel p L Pre t code res) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (hlk : regionLeakB σ nm body t code res cert = true)
    (hprW : printedAddrWB body = true)
    (hgW : imgGateCW (frameMarkC (regionCoParts σ nm body t code res cert).cells body)
      (regionSl σ nm body (regionCoParts σ nm body t code res cert))
      (cellBody (regionSl σ nm body (regionCoParts σ nm body t code res cert)) body) = true)
    (ok : AState → JInstr 64 → Prop) {prog : List RInstr}
    (hdec : decodeLprog (encodeLfundefBytes body) = some prog) :
    ConstantTimeRel (RegionBytePub σ fuel p L Pre)
      (fun sa u => ∃ sa', RunL .doitm ok prog 0 sa u sa') := by
  have himgCT := regionImage_memFCT_of_virtCT fn fuel hV hg hlk
  have htv : ∀ s₁ s₂, RegionImgPub σ nm fn fuel p L Pre body
      (regionCoParts σ nm body t code res cert).ps
      (regionCoParts σ nm body t code res cert).cells s₁ s₂ → _ :=
    fun s₁ s₂ h => regionImgPub_tvPub_of_virtCT fn fuel hV hg hlk h
  have hcellsSub := regionCoParts_cells_sub σ nm body t code res cert none
  rw [regionCoB_none] at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨hren, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, himg⟩⟩ := hg
  generalize regionCoParts σ nm body t code res cert = d
    at himgCT htv hren himg hgW hcellsSub
  have RF := renB_spec hren
  have hUR : ∀ j, j < σ.args.length → unren d.ps (renOf d.ps (argName j)) = argName j :=
    fun j hj => (RF.unr j hj).2
  have hI := himg
  simp only [renImageB, calleeImgT_none, Bool.and_eq_true] at hI
  obtain ⟨⟨⟨⟨⟨⟨⟨hck, -⟩, hphys⟩, -⟩, -⟩, hent⟩, hCF⟩, -⟩ := hI
  obtain ⟨-, -, hUfa, -⟩ := cellsFrameB_spec hCF
  rintro sa₁ sa₂ u₁ u₂ ⟨V₁, V₂, hpub, hV₁, hV₂, hreg₁, hreg₂, hP₁, hP₂, hrspE, hbases, hden⟩
    ⟨sa₁', hb₁⟩ ⟨sa₂', hb₂⟩
  have E₁ := entryB_spec hent sa₁
  have E₂ := entryB_spec hent sa₂
  obtain ⟨hsep, hN, hF, hgate, hfr, hrel₁⟩ := regionCell_entry himg hUR hgW sa₁ hreg₁ fn
  obtain ⟨-, -, -, -, -, hrel₂⟩ := regionCell_entry himg hUR hgW sa₂ hreg₂ fn
  have hrsp : frameRsp body sa₂ = frameRsp body sa₁ := by
    unfold frameRsp
    rw [hrspE]
  have hfrE : frameE body sa₂ = frameE body sa₁ := by
    unfold frameE
    rw [hrsp]
  have hbJ : ∀ j a, σ.args[j]? = some a → ∀ n, a.kind = .words n →
      baseRF σ sa₂ d.ps body (renOf d.ps (argName j))
        = baseRF σ sa₁ d.ps body (renOf d.ps (argName j)) := by
    intro j a hj n hk
    simp only [baseRF]
    rw [hUR j (List.getElem?_eq_some_iff.mp hj).1, entryBase_argName, entryBase_argName,
      abiBase_argName hj, abiBase_argName hj]
    exact (hbases a (List.mem_of_getElem? hj) n hk).symm
  have hbA : ∀ q ∈ d.cells, baseRF σ sa₂ d.ps body q.1 = baseRF σ sa₁ d.ps body q.1 := by
    intro q hq
    obtain ⟨j, a, hj, hk, he⟩ := X86Backend.ImageAddrRouteW.cellArrsR_mem (hcellsSub q hq)
    rw [he]
    exact hbJ j a hj q.2 hk
  have hfrC : frameC (baseRF σ sa₂ d.ps body) d.cells (frameE body sa₂)
      = frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁) := by
    funext q
    unfold frameC
    cases hcq : cellIdx d.cells q with
    | none =>
        simp only
        rw [hfrE]
    | some Aj =>
        obtain ⟨A, j⟩ := Aj
        obtain ⟨n, hn, -, -⟩ := X86Backend.ImageStraightCells.cellIdx_spec hcq
        simp only
        rw [hbA _ hn]
  have hbase : ∀ q A n, regionSl σ nm body d q = some (A, n) →
      baseRF σ sa₂ d.ps body A = baseRF σ sa₁ d.ps body A := by
    intro q A n hq
    obtain ⟨m', hq', -⟩ := X86Backend.ImageStraightCells.slotArrC_some hq
    obtain ⟨A0, hA0, rfl⟩ := slotRen_some hq'
    rcases slotArrR_cases hA0 with ⟨h0, -⟩ | ⟨rfl, hqb, o, hp⟩
    · obtain ⟨j, a0, hj, hkind, rfl, -⟩ := slotArrOf_some h0
      exact hbJ j a0 hj _ hkind
    · obtain ⟨a, ha⟩ := FrameSlotMap.frameE_fa sa₁ hqb hp
      have ha2 : frameE body sa₂ A0 = some a := by
        rw [hfrE]
        exact ha
      simp only [baseRF]
      rw [hUfa _ (mem_faSlotsOf hqb hp), FrameSlotMap.entryBase_of_fa hp ha,
        FrameSlotMap.entryBase_of_fa hp ha2]
  have hrel₂' : ImgRel (frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁))
      (regionSl σ nm body d)
      (baseRF σ sa₁ d.ps body) (cellBody (regionSl σ nm body d) body)
      { prog := { base := emptiedEntry σ d.ps d.cells body sa₂, lfn := fn }, zf := false }
      (entryA σ sa₂) false := by
    have key : ∀ fr : String → Option (BitVec 64),
        fr = frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁) →
        ImgRel fr (regionSl σ nm body d) (baseRF σ sa₁ d.ps body)
          (cellBody (regionSl σ nm body d) body)
          { prog := { base := emptiedEntry σ d.ps d.cells body sa₂, lfn := fn }, zf := false }
          (entryA σ sa₂) false →
        ImgRel (frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁)) (regionSl σ nm body d)
          (baseRF σ sa₁ d.ps body) (cellBody (regionSl σ nm body d) body)
          { prog := { base := emptiedEntry σ d.ps d.cells body sa₂, lfn := fn }, zf := false }
          (entryA σ sa₂) false := by
      rintro _ rfl h
      exact h
    exact key _ hfrC (X86Backend.ImageStraightLeak.imgRel_of_base_eq hbase hrel₂)
  have hpubS : RegionImgPub σ nm fn fuel p L Pre body d.ps d.cells
      { prog := { base := emptiedEntry σ d.ps d.cells body sa₁, lfn := fn }, zf := false }
      { prog := { base := emptiedEntry σ d.ps d.cells body sa₂, lfn := fn }, zf := false } :=
    ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, hreg₁, hreg₂, hP₁, hP₂, rfl, rfl, hden⟩
  obtain ⟨-, -, -, -, -, ⟨f₁, t₁, hk₁⟩, ⟨f₂, t₂, hk₂⟩⟩ := htv _ _ hpubS
  obtain ⟨g₁, w₁, hi₁, -⟩ :=
    X86Backend.OwnedLprogTVChecked.ownedCheckMC_sound hck fn _ t₁ rfl rfl f₁ hk₁
  obtain ⟨g₂, w₂, hi₂, -⟩ :=
    X86Backend.OwnedLprogTVChecked.ownedCheckMC_sound hck fn _ t₂ rfl rfl f₂ hk₂
  have hA := X86Backend.ImageLoopWLeak.cell_image_addr_ctCW' hsep hphys hgate hN hF fn himgCT
  have hsafe : ∀ (s u : LstateMF) (a : LstateA) (f : Nat), s.prog.lfn = fn →
      ImgRel (frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁)) (regionSl σ nm body d)
        (baseRF σ sa₁ d.ps body) (cellBody (regionSl σ nm body d) body) s a false →
      X86Backend.ImageAddrCidx.CidxInv (regionSl σ nm body d) (baseRF σ sa₁ d.ps body)
        (cellBody (regionSl σ nm body d) body) s →
      lsemFuelMemFk true (singletonProgM fn
        (virtImg (regionSl σ nm body d) (cellBody (regionSl σ nm body d) body))) f s = some u →
      SafeHaltW (frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁)) (frameRsp body sa₁)
        body (a, false) := by
    intro s u a f hfn hrl hinv hk
    obtain ⟨fA, sA, zA, h1, -, -, h3⟩ :=
      X86Backend.ImageAddrCellsLoop.image_addr_simCW' (body := body) hsep hphys hgate hN hF fn
        (X86Backend.ImageAddrCellsLoop.imgStepWCond_of_gateCW _ hphys hgate fn) f s u a false hfn
        (X86Backend.ImageAddrSimW.imgRelW_of hrl) hinv hk
    exact ⟨fA, _, h1, h3⟩
  have hinv₁ : X86Backend.ImageAddrCidx.CidxInv (regionSl σ nm body d) (baseRF σ sa₁ d.ps body)
      (cellBody (regionSl σ nm body d) body)
      { prog := { base := emptiedEntry σ d.ps d.cells body sa₁, lfn := fn }, zf := false } :=
    X86Backend.ImageAddrCidx.CidxInv.of_lpc_zero (by rw [← hrel₁.pc]; rfl)
  have hinv₂ : X86Backend.ImageAddrCidx.CidxInv (regionSl σ nm body d) (baseRF σ sa₁ d.ps body)
      (cellBody (regionSl σ nm body d) body)
      { prog := { base := emptiedEntry σ d.ps d.cells body sa₂, lfn := fn }, zf := false } :=
    X86Backend.ImageAddrCidx.CidxInv.of_lpc_zero (by rw [← hrel₂'.pc]; rfl)
  obtain ⟨m₁, r₁, hrA₁, hs₁⟩ := hsafe _ w₁ _ g₁ rfl hrel₁ hinv₁ hi₁
  obtain ⟨m₂, r₂, hrA₂, hs₂⟩ := hsafe _ w₂ _ g₂ rfl hrel₂' hinv₂ hi₂
  rw [X86Backend.ImageAddrFrame.runA_congr hfr] at hrA₁ hrA₂
  rw [X86Backend.ImageAddrFrame.runSafe_congr hfr] at hs₁ hs₂
  have hentA : ∀ sa : AState, X86Backend.DecodePrintedAddrLeak.Entry sa (entryA σ sa) :=
    fun sa => ⟨rfl, fun R hR => by
      have hl : (entryA σ sa).reg.lvm R = ⟨64, sa.regs (phys R)⟩ := by
        simp only [entryA, hR, ite_true]
      unfold LstateN.getW
      rw [hl]
      simp, rfl⟩
  have hAP : X86Backend.ImageLoopWLeak.AddrPubC
      (frameC (baseRF σ sa₁ d.ps body) d.cells (frameE body sa₁)) (regionSl σ nm body d)
      (baseRF σ sa₁ d.ps body) (cellBody (regionSl σ nm body d) body) fn
      (RegionImgPub σ nm fn fuel p L Pre body d.ps d.cells)
      (entryA σ sa₁, false) (entryA σ sa₂, false) :=
    ⟨_, _, hpubS, rfl, rfl, rfl, hrel₁, hrel₂', hinv₁, hinv₂, ⟨g₁, w₁, hi₁⟩, ⟨g₂, w₂, hi₂⟩⟩
  exact X86Backend.ImageStraightCellsCT.bytesTraceW_of_printedAddrWB hprW prog hdec
    (frameRsp body sa₁) sa₁ sa₂ rfl hrsp (entryA σ sa₁, false) (entryA σ sa₂, false)
    (hentA sa₁) (hentA sa₂) ⟨m₁, r₁, hrA₁, hs₁⟩ ⟨m₂, r₂, hrA₂, hs₂⟩
    (fun ℓ₁ ℓ₂ h₁ h₂ => hA _ _ ℓ₁ ℓ₂ hAP
      (by simpa only [ARun, X86Backend.DecodePrintedAddrLeak.runALeak_congr hfr] using h₁)
      (by simpa only [ARun, X86Backend.DecodePrintedAddrLeak.runALeak_congr hfr] using h₂))
    ok ok u₁ u₂ sa₁' sa₂' hb₁ hb₂

/-- **Constant time of the decoded bytes at an exported code**: for a program of
    `RegionExportable` without a `call`, constant time at the source events, with an exported
    code `r` of `RegionExp` that passes `RegionWebsLeak`, and a printed body that passes
    `regionCoB`, the event check `regionLeakB`, the printed class `printedAddrWB` and the image
    gate `imgGateCW` at `r`, the decoded bytes of the body are constant time between the
    states of `RegionBytePub`. It is `regionWide_bytes_ct_of_virtCT` at the code and the
    returned operands of `r`, whose virtual body satisfies `RegionVirtCT` by
    `regionVirtCT_of_regionExp`. -/
theorem regionWide_bytes_ct_of_regionExp (Pj : JLeakParams) {σ : AbiLayout}
    {nm : String → String} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) (hc : p.callFree = true) {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {r : Exported} (hr : RegionExp fn p (regionWebsEx σ nm) r)
    (hx : RegionWebsLeak fn p (regionWebsEx σ nm) r) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t r.code r.res cert = true)
    (hlk : regionLeakB σ nm body t r.code r.res cert = true)
    (hprW : printedAddrWB body = true)
    (hgW : imgGateCW (frameMarkC (regionCoParts σ nm body t r.code r.res cert).cells body)
      (regionSl σ nm body (regionCoParts σ nm body t r.code r.res cert))
      (cellBody (regionSl σ nm body (regionCoParts σ nm body t r.code r.res cert)) body) = true)
    (ok : AState → JInstr 64 → Prop) {prog : List RInstr}
    (hdec : decodeLprog (encodeLfundefBytes body) = some prog) :
    ConstantTimeRel (RegionBytePub σ fuel p L Pre)
      (fun sa u => ∃ sa', RunL .doitm ok prog 0 sa u sa') :=
  regionWide_bytes_ct_of_virtCT fn fuel (regionVirtCT_of_regionExp Pj fn fuel hp hc hct hr hx)
    hg hlk hprW hgW ok hdec

end RegionCtRun

end CatCrypt.Crypto.SecureCompilation.Haxc
