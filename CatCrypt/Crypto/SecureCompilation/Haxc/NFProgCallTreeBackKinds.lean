/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleAns
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeArgsArr
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefBackAns

/-!
# The back events at linked kernels with array parameters

`NFProgCallTreeRefBack.BackRE T` relates a call event of `jasminDialect` to a linked call event of
the target when the argument words of the event are the registers of the arguments of the callee
at the entry state; it holds only at callees without array parameters. At a linked kernel with
array parameters the argument words of the event are the summary input `readIns c.ins` of the
entry state: one word per scalar parameter, the words of the array at the address in the register
of an array parameter. The relation `BackREK lf T` says this and that the resources of a call of
the linked function `lf ev.name` hold at the entry state (`LinkedFn.Room`).

## Main definitions

* `BackREK`: the relation of a call event and a linked call event at the summary input of the
  parameters of the callee, with the resources of the call at the entry state.

## Main results

* `eventArgs_entry_kinds`: the argument words of an event at a call site whose parameters are
  passed by the site arguments (`ParamAt`) are the summary input of the parameters at the entry of
  the callee.
* `ruttF_regionRef_kindsR`: the calling body against the target trees at the kinds of linked
  kernels, at the event relation `BackREK` and the answer relation `BackRAR` at the result
  readers `resReadK`.
* `contractREG_of_backREK`: a source call at the source values of the words of a call event
  related by `BackREK` to a target call event of the linked reader is related to it by
  `contractREG`.
* `contractREG_of_compK`: the composed event relation of the front, the chain and `BackREK`
  implies `contractREG`, at linked kernels whose parameters are words, integers or word arrays.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeBackKinds

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport hiding regName
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck (shadowAt siteMap siteMapL
  segOutsAt calleeSegB regsOf regsOf_map_reg mem_wordRegs argsRead_wordRegs_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (Obs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe (entryOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall (CallerSep)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallArrChain (read_insLayout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnCallee (ParamAt readIns readIns_entry
  read_outLayout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (holds_entryAt)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (goto)
open CatCrypt.Crypto.Hax.NFToCat (wordArrTy)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn insVals)
open CatCrypt.Crypto.SecureCompilation.Haxc (linkedKinds)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (NFCall)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeChain (CompRE)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRegion (ChainRE)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvent (IsCallEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeContract (contractREG)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTyped (FrontRET)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (CalleeRun CalleeSpec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind CallAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (nfCallSig treeAt pureReader
  eventEnv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeExt (OutRel)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (AllEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (EvOK)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR baseRF)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefBackAns (BackRAR)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsSiteAns (FrameKind frameSigK
  resReadK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOracle (RuttFA)
open _root_.Hax

/-! ## 1. The back events at the summary input -/

/-- **The relation of a call event and a linked call event at the summary input**: the linked
    call names the symbol of the event, the argument words of the event are the summary input
    `readIns c.ins` of the entry state at the parameters of the callee `c` of the symbol in `T`,
    and the resources of a call of the linked function `lf ev.name` hold at the entry state. -/
def BackREK (lf : String → LinkedFn) (T : CalleeTab) (ev : NFCall jasminDialect)
    (e₂ : (kSig AState).Event) : Prop :=
  e₂.call.name = ev.name ∧ ∃ c, T.lookup ev.name = some c
    ∧ wordsOf ev.args = readIns c.ins e₂.entry ∧ (lf ev.name).Room e₂.entry

/-- **The argument words of an event at an image call are the summary input at the entry of the
    callee.** In the setting of `NFProgCallTreeRefArgs.eventArgs_entry`, at a call site of an
    event `ev` whose array positions are those of the parameter kinds of `ins` and include the
    positions that `arr` marks at the symbol of `ev`, where the site
    arguments pass the parameters `ins` (`ParamAt`) and the caller is separated (`CallerSep`), the
    argument words of `ev` are the summary input `readIns ins` of the entry state of the callee
    from `sA`. -/
theorem eventArgs_entry_kinds {PT : LprogIsa.ProcTable} {fn : String} {fin : LLabel}
    {ins : Option Nat → List String} {outs : List String} {ref : List LinstrRM}
    {sl : String → Option (String × Nat)} {site : Nat → String × List String} {b : Lcmd}
    {arr : String → Nat → Bool}
    (hseg : calleeSegB PT arr fn fin ins outs ref
      (X86Backend.ImageAddrCall.callImg sl site b) = true)
    (hcs : X86Backend.ImageAddrCall.callSitesB sl b = true)
    {sig : String → X86Backend.Callee.CalleeSig} {out : String → Bool} {E : Nat → List String}
    (hdead : X86Backend.ImageAddrCall.callDeadSymB sig out site E b = true)
    {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
    {base : String → BitVec 64} {rsp : BitVec 64}
    (hsep : X86Backend.ImageAddrSim.ImgSep frame slotArr base rsp) {G : Nat}
    (hS : CallerSep frame slotArr base rsp G) {fn' : String}
    {ev : NFCall jasminDialect} {u : LstateMF} {p : Nat}
    (hsi : NFProgCallTreeExport.CallSite (singletonProgM fn' ref) ev u)
    (hat : Ascent.IsaCfg.atPc (singletonProgM fn' ref) p u)
    {pins : List (String × ArgKind)}
    (hw : arrArgsOf ev.argTys = CatCrypt.Crypto.Hax.insArrArgs (pins.map (·.2)))
    (harr : ∀ i, arr ev.name i = true → CatCrypt.Crypto.Hax.insArrArgs (pins.map (·.2)) i ≠ none)
    {u' : LstateMF} (hO : Obs (segOutsAt arr ref ins outs (some p)) u u')
    {q : Nat} (hq : siteMap PT ref (X86Backend.ImageAddrCall.callImg sl site b) (some p) = some q)
    {sa₁ : JasminLsemAddrMem.LstateA} {sA : AState}
    (hrel : X86Backend.ImageAddrCall.ImgRelF frame slotArr base b (E q) (goto u' q) sa₁)
    (hpar : List.Forall₂ (ParamAt slotArr base sa₁) pins (site q).2)
    (hc : X86Backend.DecodePrintedAddr.ACorr rsp sA sa₁) (ret : Nat) :
    wordsOf ev.args = readIns pins (entryOf ret sA) := by
  obtain ⟨dst, srcs, tag, k, hat', hf, -, hrd⟩ := hsi
  obtain rfl : k = p := hat'.2.symm.trans hat.2
  have hp : ref[k]? = some (LprogIsa.callShadow dst ev.name srcs, tag) := hf
  simp only [calleeSegB, Bool.and_eq_true, beq_iff_eq] at hseg
  obtain ⟨⟨hmap, -⟩, -⟩ := hseg
  have hsh : shadowAt ref k = some (dst, ev.name, srcs) := by
    simp only [shadowAt, hp, Option.bind_some, LprogIsa.shadowCall?_callShadow]
  have himg := NFProgCallTreeRefArgs.siteMapL_shadow hmap hq
  rw [hsh] at himg
  obtain ⟨i, hi, hsi⟩ : ∃ i, (X86Backend.ImageAddrCall.callImg sl site b)[q]? = some i
      ∧ LprogIsa.shadowCall? i.fst = some (dst, ev.name, srcs) := by
    unfold shadowAt at himg
    cases hr : (X86Backend.ImageAddrCall.callImg sl site b)[q]? with
    | none => simp [hr] at himg
    | some i =>
        simp only [hr, Option.bind_some] at himg
        exact ⟨i, rfl, himg⟩
  obtain ⟨⟨bi, ra, l, hb, hbi⟩, hx⟩ := RegionLinkCompose.shadowCall?_callImg site hcs hi hsi
  simp only [Prod.mk.injEq] at hx
  obtain ⟨-, -, hsrcs⟩ := hx
  have halive := (X86Backend.ImageAddrCall.callDeadSymB_spec hdead hb hbi).1
  obtain ⟨s', zf, hag, hR⟩ := hrel
  have hrd' : LprogIsa.argsRead (CatCrypt.Crypto.Hax.insArrArgs (pins.map (·.2))) s'.prog.base 0
      ((site q).2.map LOperand.reg) = some (wordsOf ev.args) := by
    rw [← hw, ← hrd, hsrcs]
    refine argsRead_wordRegs_congr _ (hw ▸ harr) (hag.arr.symm.trans hO.2.1) 0 _ fun x hx => ?_
    have hmem : x ∈ segOutsAt arr ref ins outs (some k) := by
      simp only [segOutsAt, hsh]
      rw [hsrcs, regsOf_map_reg]
      exact List.mem_append_left _ hx
    exact (hag.regs x (halive x (mem_wordRegs hx))).symm.trans (hO.1 x hmem)
  exact (readIns_entry hsep hS hR hc ret hpar hrd').symm

/-- **The calling body against the target trees at a table of linked kernels, at the answers of
    the callees.** Let each function `c` of `T` meet the top hypotheses of its kind `kind c.name`,
    which is the kind `kernelKind (lf c.name) c` of a linked kernel (`.ins` at a register result,
    `.outC` at an out result), and let the run relation `X c.name` meet the interface of the
    frame contract at that kind (`frameSigK`). The call tree of the program is related by
    `RuttFA` at every skip predicate to the target trees at the event relation `BackREK lf T` and
    the answer relation `BackRAR` at the result reader `resReadK` of the kinds: the word of the
    result register, or the words of the destination array at the entry value of its
    register. -/
theorem ruttF_regionRef_kindsR {σ : AbiLayout} {a : AbiNames} {T : CalleeTab} {b : Lcmd}
    {bytes : List (BitVec 8)} {t : JasminTy} {r : Exported} {cert : List (String × String)}
    (hbs : calleeBytes (some T) b = some bytes)
    (hg : regionCoB σ exportReg b t r.code r.res cert (some T) a.fname = true)
    {d : CoParts}
    (hd : regionCoParts σ exportReg b t (calleeCodeT (some T) r.code) r.res cert
      (some T) = d)
    (kind : String → CalleeKind) (lf : String → LinkedFn) (X : String → CalleeRun)
    (hK : ∀ c ∈ T.fns, (kind c.name).Top c ∧ kind c.name = kernelKind (lf c.name) c
      ∧ CalleeSpec (X c.name) (frameSigK (kind c.name)))
    {PT : LprogIsa.ProcTable} (hTc : ∀ c ∈ T.fns, PT c.name = some (kind c.name).summary)
    (sa : AState) (hreg : σ.Regions sa)
    {Γ : Ctxt jasminDialect} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 w : Exported}
    (hr : exportR Γ.length a.fname p Γ.length 0 = some r0) {ex : List String}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = w)
    (hok : RegionFrameCode.regionFrameOkBT σ a T t w = true)
    (hgx : RegionFrameCode.regionGateExp a (some T) t w = r)
    {G : NFCall jasminDialect → Prop} (hGT : ∀ e, G e → EvOK T e)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (fuel : Nat)
    (hG : AllEv G (treeAt pureReader eventEnv fuel p V)) :
    ∃ (pc : List RInstr) (ds : List X86Backend.PhysAbiShape.DShape),
      calleeProg T b = some pc
      ∧ X86Backend.DecodeGen.shapesOf (X86Backend.LprogBytesDecode.Params.ofBody b) b = some ds
      ∧ ∀ (Sk : (e : (nfCallSig jasminDialect).Event) → (nfCallSig jasminDialect).Resp e → Prop)
        (sym : Nat → String) (rd : String → AState → List _root_.Hax.Value),
        (∀ f ∈ T.names, sym (pc.length + T.entryIdx (T.symPos f)) = f) →
        RuttFA Sk (BackREK lf T) (BackRAR (fun f => resReadK (kind f)) X)
          (OutRel fun v sA =>
            σ.ResultOf sa sA (denVal t
              (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t)
                .here v)))
          (fun o => o = none) (treeAt pureReader eventEnv fuel p V)
          fun n => targetTree aMachine pc sym rd n 0 sa := by
  have hK' : ∀ c ∈ T.fns, (kind c.name).Top c ∧ FrameKind (kind c.name)
      ∧ CalleeSpec (X c.name) (frameSigK (kind c.name))
      ∧ (fun f => resReadK (kind f)) c.name = resReadK (kind c.name) := by
    intro c hc
    obtain ⟨hT, hk, hX⟩ := hK c hc
    refine ⟨hT, ?_, hX, rfl⟩
    rw [hk]
    unfold kernelKind
    split <;> trivial
  obtain ⟨pc, ds, hpc, hds, hR⟩ := NFProgCallTreeRefBackAns.ruttF_regionRef_backA hbs hg hd kind
    X (fun f => resReadK (kind f)) hK' hTc sa hreg hp hr hw hok hgx hGT V hV fuel hG
  refine ⟨pc, ds, hpc, hds, fun Sk sym rd hsym => hR Sk (BackREK lf T) sym rd ?_⟩
  -- The checks of the calling body and the entry facts of the image.
  have hg' := hg
  simp only [regionCoB, regionCopy_some_callee, regionOut, Option.all, Bool.and_eq_true] at hg'
  rw [hd] at hg'
  obtain ⟨⟨⟨⟨⟨⟨-, hcs⟩, -⟩, -⟩, -⟩, -⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hce⟩, hren⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, himg⟩⟩ := hg'
  obtain ⟨codeC, hcode⟩ := Option.isSome_iff_exists.mp hcs
  have hcc : calleeCodeT (some T) r.code = codeC := by
    simp only [calleeCodeT, hcode, Option.getD_some]
  rw [hcc] at hd hren
  have hcells : d.cells = [] := List.isEmpty_iff.mp hce
  have hcellOuts : d.cellOuts = [] := by
    have h1 : d.cellOuts = d.cells.flatMap fun p =>
        if d.obs.contains p.1 then X86Backend.ImageAddrRouteW.outCells p.1 p.2 else [] := by
      rw [← hd]; rfl
    rw [h1, hcells]
    rfl
  rw [hcells, hcellOuts, List.append_nil] at himg
  have himg0 := himg
  have RF := renB_spec hren
  have hU : ∀ j, j < σ.args.length → unren d.ps (renOf d.ps (argName j)) = argName j :=
    fun j hj => (RF.unr j hj).2
  obtain ⟨hsep, -⟩ := renImage_entry_nil himg0 hU sa hreg a.fname []
  simp only [renImageB, X86Backend.ImageAddrRouteW.slotArrC_nil, Bool.and_eq_true] at himg
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, himgT⟩, hfr⟩, hent⟩, hCF⟩, -⟩ := himg
  obtain ⟨-, -, -, hgate⟩ := calleeImgBT_some himgT
  obtain ⟨-, -, hUfa, hspan⟩ := cellsFrameB_spec hCF
  have hcb0 : cellBody (slotRen (slotArrR σ exportReg b) (renOf d.ps)) b = b :=
    cellBody_of_cellAccB_nil (calleeImgBT_cellAccB himgT)
  have hfm : X86Backend.ImageStraightCells.frameMarkC [] b
      = X86Backend.ImageAddrFrame.frameMark (X86Backend.ImageAddrFrame.frameNames b) := rfl
  rw [hcb0, hfm] at hgate
  have hok := calleeBodyBT_spec.mp hcb
  have hT' : ∀ f c, T.lookup f = some c → ∃ pr, PT f = some pr ∧ pr.arity = c.args.length := by
    intro f c hc
    obtain ⟨hcm, rfl⟩ := CalleeTab.lookup_spec hc
    obtain ⟨har, -⟩ := (hK c hcm).1.facts
    exact ⟨_, hTc c hcm, har⟩
  have hsymB : X86Backend.ImageAddrCall.bodyCallSymsB (fun g => T.names.contains g) b
      = true := by
    have h1 := bodyCallSymsB_of_decodeSites hok.decode
    rwa [CalleeTab.lookup_isSome] at h1
  have hsi := callSymsB_callImg
    (siteFn T.lookup (slotRen (slotArrR σ exportReg b) (renOf d.ps)) b)
    hok.callSites hsymB
  have hseg := (X86Backend.CallTableCongr.calleeSegB_congr (calleeTab_domEqT hT' hok.symsRef)
    (calleeTab_domEqT hT' hsi)).symm.trans hok.seg
  have hdead := hok.dead
  simp only [calleeDeadBT, Bool.and_eq_true] at hdead
  obtain ⟨hdo, hparB⟩ := hdead
  -- The caller separation at the renamed slot map.
  have E := X86Backend.ImageAddrRoute.entryB_spec hent sa
  obtain ⟨S1, S2, S3⟩ := FrameSlotMap.slotArrR_sepHyps (nm := exportReg) hent sa
  have hun : ∀ q A n, slotArrR σ exportReg b q = some (A, n) →
      X86Backend.ImageAddrRoute.unren d.ps (renOf d.ps A) = A := by
    intro q A n hq
    rcases FrameSlotMap.slotArrR_cases hq with ⟨h0, -⟩ | ⟨rfl, hqb, o, hp⟩
    · obtain ⟨j, a, hj, -, rfl, -⟩ := slotArrOf_some h0
      exact (RF.unr j (List.getElem?_eq_some_iff.mp hj).1).2
    · exact hUfa _ (FrameSlotMap.mem_faSlotsOf hqb hp)
  have hS0 := X86Backend.CalleeStackRoomFrame.callerSep_of_frameOk E.rs hreg hspan
    hok.stackRoom hok.frameNonneg hfr (slotArr := slotArrR σ exportReg b)
    (base := X86Backend.ImageAddrRoute.entryBase σ (X86Backend.ImageAddrRoute.frameE b sa) sa)
    (fun q A n hq hf => ⟨(S1 q A n hq hf).1, (S1 q A n hq hf).2.2⟩)
    (fun q A n hq hf => by
      obtain ⟨hA, hp, hb⟩ := S3 q A n hq hf
      obtain ⟨a, ha⟩ := S2 q A n hq
      exact ⟨hA, hp, a, ha, hb a ha⟩)
  have hS : CallerSep (X86Backend.ImageAddrRoute.frameE b sa)
      (slotRen (slotArrR σ exportReg b) (renOf d.ps)) (baseRF σ sa d.ps b)
      (X86Backend.DecodePrintedCFG.frameRsp b sa) T.frame := by
    refine ⟨hS0.frames, fun q A' n j hq hj x hx => ?_⟩
    obtain ⟨A, hA, rfl⟩ := X86Backend.ImageAddrRoute.slotRen_some hq
    have hb : baseRF σ sa d.ps b (renOf d.ps A)
        = X86Backend.ImageAddrRoute.entryBase σ (X86Backend.ImageAddrRoute.frameE b sa) sa
          A := by
      simp only [baseRF, hun q A n hA]
    rw [hb] at hx
    exact hS0.cells q A n j hA hj x hx
  have hgateW :=
    (imgGateCBW_frameMark b (X86Backend.DecodePrintedCFG.frameRsp b sa) _).trans hgate
  have hgateI := X86Backend.ImageAddrCallW.imgGateW_of_imgGateCBW hgateW
  intro ev u p hev hcs' hat u' q hO hfn hq bi ra f l hb hbi sa₁ sA hrel hac hpcq
  obtain ⟨dst, srcs, tag, k, hat', hf, hlen, hrd⟩ := id hcs'
  obtain rfl : k = p := hat'.2.symm.trans hat.2
  obtain rfl := NFProgCallTreeRefArgs.callSym_eq hseg hok.callSites hf hq hb hbi
  -- The callee of the symbol and the hypotheses of its calls.
  have hfT : T.names.contains ev.name = true := by
    have hm := List.all_eq_true.mp hok.symsRef _ (List.mem_of_getElem? hf)
    simpa [LprogIsa.shadowCall?_callShadow] using hm
  have hs : (T.lookup ev.name).isSome = true := by
    have h1 := congrFun T.lookup_isSome ev.name
    rw [h1]
    exact hfT
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hcm, hcn⟩ := CalleeTab.lookup_spec hc
  obtain ⟨htop, hkind, -⟩ := hK c hcm
  have hOk := htop.ok hsep hgateI hS hparB hok.code hc (CalleeTab.frame_le hcm)
  have hfacts := htop.facts
  have hcall : CallAt b ev.name sa₁.reg.lpc := by
    rw [hpcq]
    exact ⟨bi, ra, l, hb, hbi⟩
  have hcallq : CallAt b ev.name q := hpcq ▸ hcall
  obtain ⟨s', zf, -, hR⟩ := id hrel
  have hmem : ev.name ∈ T.names := by simpa using hfT
  have hwT : arrArgsOf ev.argTys = c.arrArgs := by
    rw [(hGT ev hev).1]
    simp only [calleeAAT, Option.bind_some, hc]
  cases hcr : c.res with
  | reg r1 =>
    have hk' : kind c.name = .ins (lf c.name) c.ins c.resReg := by
      rw [hkind]
      simp only [kernelKind, hcr]
    rw [hk'] at hOk htop hfacts
    obtain ⟨-, hL, -, -, -, hnd, hfb⟩ := htop
    obtain ⟨-, -, -, hfG, hF2, -⟩ := hOk
    have hpar := hF2 s' sa₁ zf sA hR hac hcall
    rw [hpcq] at hpar
    have hw' : arrArgsOf ev.argTys
        = CatCrypt.Crypto.Hax.insArrArgs (c.ins.map (·.2)) :=
      hwT.trans hfacts.2.1.symm
    have hargs := eventArgs_entry_kinds hseg hok.callSites hdo hsep (hS.mono le_rfl) hcs' hat
      hw' (fun i h => by
        rw [← hw', hwT]
        simpa [CalleeTab.arrPos, hc, Option.isSome_iff_ne_none] using h)
      hO hq hrel hpar hac (X86Backend.DecodePrintedCFG.posOf ds q + 1)
    have hroom := X86Backend.ImageAddrCallMeets.entryAt_at_call hsep hL.args hnd hfb
      (hS.mono hfG) hac hpar (fun r n hr => by rw [hL.result] at hr; cases hr)
      (X86Backend.DecodePrintedCFG.posOf ds q + 1)
    refine ⟨hsym ev.name hmem, c, hc, hargs, ?_⟩
    rw [← hcn]
    exact ⟨_, hroom⟩
  | out n kd =>
    have hk' : kind c.name = .outC (lf c.name) c.ins (c.ins.getD kd ("", .scalar)).1 n := by
      rw [hkind]
      simp only [kernelKind, hcr]
    rw [hk'] at hOk htop hfacts
    obtain ⟨-, hL, -, -, hnd, hfb⟩ := htop
    obtain ⟨-, -, -, hfG, -, -, hF2, hdst⟩ := hOk
    have hpar := hF2 s' sa₁ zf sA hR hac hcall
    rw [hpcq] at hpar
    have hw' : arrArgsOf ev.argTys
        = CatCrypt.Crypto.Hax.insArrArgs (c.ins.map (·.2)) :=
      hwT.trans hfacts.2.1.symm
    have hargs := eventArgs_entry_kinds hseg hok.callSites hdo hsep (hS.mono le_rfl) hcs' hat
      hw' (fun i h => by
        rw [← hw', hwT]
        simpa [CalleeTab.arrPos, hc, Option.isSome_iff_ne_none] using h)
      hO hq hrel hpar hac (X86Backend.DecodePrintedCFG.posOf ds q + 1)
    have hroom := X86Backend.ImageAddrCallMeets.entryAt_at_call hsep hL.args hnd hfb
      (hS.mono hfG) hac hpar (hdst q hcallq)
      (X86Backend.DecodePrintedCFG.posOf ds q + 1)
    refine ⟨hsym ev.name hmem, c, hc, hargs, ?_⟩
    rw [← hcn]
    exact ⟨_, hroom⟩

/-! ## 2. The contract event relation -/

/-- **A source call at the words of a call event related by `BackREK`.** Let the callee `c` of
    the symbol of a call event `ev` in the table `T` be the data of a linked kernel `l` of `m`
    found at that symbol, with `lf ev.name = l`, and let a target event of the linked reader
    `linkRead m` at the symbol of `ev` at the entry state `s` be related to `ev` by
    `BackREK lf T`. The source call of the symbol at the source values `insVals` of the argument
    words of `ev` at the parameter kinds of `c` is related to the target event by
    `contractREG`. -/
theorem contractREG_of_backREK {m : HaxModule} {T : CalleeTab} {lf : String → LinkedFn}
    {ev : NFCall jasminDialect} {l : LinkedFn} {c : CalleeData}
    (K : LinkedKernel l) (hl : m.linked.find? (·.name == ev.name) = some l)
    (hlf : lf ev.name = l) (hlc : l.calleeData = some c) (hc : T.lookup ev.name = some c)
    (s : AState)
    (h : BackREK lf T ev (⟨⟨ev.name, linkRead m ev.name s⟩, s⟩ : KCall AState)) :
    contractREG m ⟨ev.name, insVals (c.ins.map (·.2)) (wordsOf ev.args)⟩
      (⟨⟨ev.name, linkRead m ev.name s⟩, s⟩ : KCall AState) := by
  obtain ⟨-, c', hc', hw, a, ha⟩ := h
  rw [hc] at hc'
  obtain rfl := Option.some.inj hc'
  rw [hlf] at ha
  have hread : l.layout.args.map (·.read s) = insVals (c.ins.map (·.2)) (readIns c.ins s) := by
    rcases (K.code c hlc).1 with ⟨hL, -⟩ | ⟨po, n, hL, -⟩
    · exact read_insLayout hL s
    · exact read_outLayout hL s
  have hrd : linkRead m ev.name s = l.layout.args.map (·.read s) := by
    simp only [linkRead, hl]
  have hargs : insVals (c.ins.map (·.2)) (wordsOf ev.args) = linkRead m ev.name s := by
    rw [hrd, hread, hw]
  refine ⟨?_, l, hl, fun hd => ?_, ?_⟩
  · change (⟨ev.name, linkRead m ev.name s⟩ : LinkCall) = _
    rw [hargs]
  · have hv := (holds_entryAt ha).2.2.1
    refine K.callSite a s ha ?_
    rw [← hv, ← hrd, ← hargs]
    exact hd
  · change insVals (c.ins.map (·.2)) (wordsOf ev.args) = _
    rw [hargs, hrd]

/-! ## 3. The arguments along the chain -/

/-- **The composed event relation at `BackREK` implies `contractREG`.** Let the linked functions
    of `m` have distinct names, each be a linked kernel with parameters of `wordArrTy` and a
    result of `linkResOk`, the functions of the table `T` be among their data, and `lf` send the
    name of each linked function of `m` to it. A source call related to a target call event of
    the linked reader by the composition of the event relations of the front, the chain and
    `BackREK lf T` is related to it by `contractREG`. -/
theorem contractREG_of_compK {m : HaxModule} {T : CalleeTab} {lf : String → LinkedFn}
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hsub : T.fns.Sublist (m.linked.filterMap LinkedFn.calleeData))
    (hlf : ∀ f l, m.linked.find? (·.name == f) = some l → lf f = l)
    (hparA : ∀ l ∈ m.linked, (∀ p ∈ l.params, wordArrTy p.2 = true) ∧ linkResOk l.res = true)
    {e₀ : linkSig.Event} {e₅ : (kSig AState).Event}
    (h : CompRE (FrontRET m) (CompRE ChainRE
      (fun e₄ e₅ => BackREK lf T e₄ e₅ ∧ IsCallEv (linkRead m) e₅)) e₀ e₅) :
    contractREG m e₀ e₅ := by
  refine NFProgCallTreeArgsArr.contractREG_of_compK_back hparA (fun ev e₅ l hl hB hcall => ?_) h
  obtain ⟨hn5, c, hc, -⟩ := id hB
  obtain ⟨hcm, hcn⟩ := CalleeTab.lookup_spec hc
  obtain ⟨l', hl'm, hlc⟩ := List.mem_filterMap.mp (hsub.subset hcm)
  have hn' := (CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1
  have hll : l' = l := by
    have h1 := find?_name_of_nodup hnd hl'm
    rw [← hn', hcn, hl] at h1
    exact (Option.some.inj h1).symm
  subst hll
  have K := hk l' hl'm
  rw [NFProgCallTreeArgsArr.LinkedKernel.linkedKinds_eq_ins K hlc]
  obtain ⟨-, -, -, hcall⟩ := hcall
  obtain ⟨⟨cn, cargs⟩, entry⟩ := e₅
  dsimp only at hn5 hcall
  simp only [LinkCall.mk.injEq] at hcall
  obtain ⟨-, rfl⟩ := hcall
  subst hn5
  exact contractREG_of_backREK K hl (hlf _ _ hl) hlc hc entry hB

end CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeBackKinds
