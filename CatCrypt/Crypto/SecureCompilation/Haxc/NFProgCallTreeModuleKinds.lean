/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeBackKinds
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3EvKinds

/-!
# The statement at the separation contracts for a module of linked kernels with array parameters

`NFProgCallTreeModuleAns.r3FA_of_front` relates the call trees of a module at the separation
contracts when every parameter of a linked function is a word or an integer, every function of
the table of callees has no array argument (`hword`), and every event of the narrowed program
meets `EvOK` at every sub-table (`hev`). This module gives the same statement at linked kernels
whose parameters are words, integers or arrays of `64`-bit words and whose result is a `64`-bit
word or an array of `64`-bit words (`hparA`), with neither `hword` nor `hev`:

* the back half is `ruttF_regionRef_kindsR`, at the event relation `BackREK`, whose argument
  words are the summary input `readIns` of the parameters, and at the answer relation `BackRAR`
  at the result reader `resReadK` of the kind `kernelKind` of each kernel: the word of the result
  register at a kind `.ins`, the words of the destination array at a kind `.outC`;
* the answers of the chain at a word-array result are the transported arrays
  (`compRA_extMap_arr`, `chainRA_arr`), and the answers of the separation contracts at an array
  result decode the words of the destination array (`compRA_of_contractRACK`);
* every call of the narrowed program names an inner head or a symbol of the table `T` the back
  half computes (`callsAll_of_callsToAny`, from `callsToAny_of_regionCallee`), which is the
  coverage condition of `NFCallTreeR3EvKinds.allEv_evOK_of_kernels`, and so the events of the
  narrowed program meet `EvOK T`.

## Main results

* `ruttF_regionBack_targetK`: the back half at a result of `regionBack`, at `BackREK`.
* `ruttF_extChain_targetK`, `ruttF_front_targetDK`: the chain and the front composed with it,
  with the coverage of the calls of the narrowed program by `T`.
* `compRA_of_contractRACK`: the answers of the separation contracts at an answer predicate are
  related by the composed answer relation at `BackREK`.
* `ruttF_contracts_targetDK`: the composed call trees at `contractREG` and `contractRACA`.
* `r3FA_of_frontK`: the relation of the call trees of a module of linked kernels with array
  parameters and word or word-array results at `contractRACA`, from the front.
* `chainSA_typedK`, `r3FA_typedK`: the chain and the module statement at the typed skip
  predicate.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleKinds

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.BlockLoweringExtend (transArgs)
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminComCorrect (ctMapValD)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminComCorrect (ctTransTy)
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgCatToJasmin (catToJasmin)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (CalleeRun CalleeSpec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (regionProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState read64)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (cellAt)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.CT (CTLeak)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (tableOf entryCtx EntryVals enc dec)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry OutTy)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (TreeCallEnv nfCallSig NFCall treeAt
  pureReader eventEnv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeExt (leafSig leafHandler linkReader
  OutRel)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeChain (CompRE CompRA ExtEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeMont (mfTree innerHead)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (AllEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvent (IsCallEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (EvOK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefBackAns (BackRAR)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsSiteAns (FrameKind frameSigK
  resReadK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSA (RuttSA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSAComp (RuttSA.trans_ruttFA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOracle (RuttFA AnsPred contractRACA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCompose (answerOut FrontRA FrontRR)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRegion (ChainRE ChainRA ChainRR
  eq_none_of_outRel mfTree_castProg)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTarget (symOf symOf_entry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeR3 (keepL)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeContract (contractREG)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTyped (FrontRET)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsLinked (contractRun)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnFrame (calleeSpec_contractRun_frame)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleAns (ChainSA RuttFA.answerOut
  RuttFA.and_target dec_word_int_toNat)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeBackKinds (BackREK
  contractREG_of_compK)
open CatCrypt.Crypto.SecureCompilation.Haxc.ChainTotal (callsAll)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
open _root_.Hax

/-! ## 1. The calls of the narrowed program and the data of kernels with a word result

`LinkedKernel.res_reg_of_word` gives the register result of a kernel with a word result, used at
the word branch of `compRA_of_contractRACK`. -/

/-- `callsToAny` does not see a cast of the context. -/
theorem callsToAny_castProg (fs : List String) {Γ Γ' : Ctxt jasminDialect} {ts : List JasminTy}
    (h : Γ = Γ') (q : NFProg jasminDialect Γ ts) :
    callsToAny fs (NarrowWords.castProg h rfl q) = callsToAny fs q := by
  subst h
  rfl

/-- **Every call of a program of `callsToAny fs` names an inner head or a symbol of `fs`.** -/
theorem callsAll_of_callsToAny (fs : List String) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (h : callsToAny fs p = true) :
    callsAll (fun f _ _ => innerHead f || fs.contains f) p = true := by
  induction p <;> simp_all [callsAll, callsToAny]

/-- **The data of a linked kernel with a word result has a register result.** -/
theorem LinkedKernel.res_reg_of_word {l : LinkedFn} (K : LinkedKernel l) {c : CalleeData}
    (hc : l.calleeData = some c) (hr : l.res = .word 64) : ∃ r, c.res = .reg r := by
  obtain ⟨-, hcr⟩ := R3UKinds.LinkedKernel.calleeData_kinds K hc
  rw [hr] at hcr
  cases hc' : c.res with
  | reg r => exact ⟨r, rfl⟩
  | out n k => simp [hc', arrLen?] at hcr

/-! ## 2. The back half at a result of `regionBack` -/

section BackKinds

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck (shadowAt siteMap siteMapL
  segOutsAt calleeSegB regsOf regsOf_map_reg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (Obs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall (CallerSep)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CallAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (goto)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR baseRF)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeBackKinds (eventArgs_entry_kinds)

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
    (hp : RegionExportable p) {r0 : Exported}
    (hr : exportR Γ.length a.fname p Γ.length 0 = some r0) {ex : List String}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = r)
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
    X (fun f => resReadK (kind f)) hK' hTc sa hreg hp hr hw hGT V hV fuel hG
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
      hw' hO hq hrel hpar hac (X86Backend.DecodePrintedCFG.posOf ds q + 1)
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
      hw' hO hq hrel hpar hac (X86Backend.DecodePrintedCFG.posOf ds q + 1)
    have hroom := X86Backend.ImageAddrCallMeets.entryAt_at_call hsep hL.args hnd hfb
      (hS.mono hfG) hac hpar (hdst q hcallq)
      (X86Backend.DecodePrintedCFG.posOf ds q + 1)
    refine ⟨hsym ev.name hmem, c, hc, hargs, ?_⟩
    rw [← hcn]
    exact ⟨_, hroom⟩

end BackKinds

/-- **The back half at a result of `regionBack`, with the decoding of the bytes, at linked
    kernels.** As `NFProgCallTreeModuleAns.ruttF_regionBack_targetA` without the hypothesis that
    the functions of the table `T` have no array argument, at the kinds `kernelKind` of linked
    kernels with word or word-array results, the event relation `BackREK lf T` and the answer
    relation `BackRAR` at the result readers `resReadK` of `ruttF_regionRef_kindsR`. Every call
    of the program names a symbol of `T` (`callsToAny`). -/
theorem ruttF_regionBack_targetK {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBack σ a p linked = some (P, bytes))
    (hcf : p.callFree = false) :
    ∃ (T : CalleeTab) (b : Lcmd) (pc : List RInstr),
      T.fns.Sublist linked ∧ calleeBytes (some T) b = some bytes ∧ calleeProg T b = some pc
      ∧ callsToAny T.names p = true ∧ T.names.Nodup ∧ T.fns ≠ []
      ∧ (∀ q : CalleeData → List RInstr, (∀ c ∈ T.fns, decodeLprog c.bytes = some (q c)) →
        decodeLprog bytes = some (pc ++ shiftProg pc.length (regionProg (T.regionEntries q)))
        ∧ ∀ f ∈ T.names, symOf T pc.length (pc.length + T.entryIdx (T.symPos f)) = f)
      ∧ ∀ (kind : String → CalleeKind) (lf : String → LinkedFn) (X : String → CalleeRun),
        (∀ c ∈ T.fns, (kind c.name).Top c ∧ kind c.name = kernelKind (lf c.name) c
          ∧ CalleeSpec (X c.name) (frameSigK (kind c.name))) →
        ∀ {PT : LprogIsa.ProcTable}, (∀ c ∈ T.fns, PT c.name = some (kind c.name).summary) →
        ∀ (sa : AState), σ.Regions sa → ∀ (V : Ctxt.Valuation Γ), AbiValOf σ sa V →
        ∀ (fuel : Nat) {G : NFCall jasminDialect → Prop}, (∀ e, G e → EvOK T e) →
        AllEv G (treeAt pureReader eventEnv fuel p V) →
        ∀ (Sk : (e : (nfCallSig jasminDialect).Event) → (nfCallSig jasminDialect).Resp e → Prop)
          (sym : Nat → String) (rd : String → AState → List _root_.Hax.Value),
        (∀ f ∈ T.names, sym (pc.length + T.entryIdx (T.symPos f)) = f) →
        RuttFA Sk (BackREK lf T) (BackRAR (fun f => resReadK (kind f)) X)
          (OutRel fun v sA =>
            σ.ResultOf sa sA (denVal t
              (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)))
          (fun o => o = none) (treeAt pureReader eventEnv fuel p V)
          fun n => targetTree aMachine pc sym rd n 0 sa := by
  obtain ⟨T, r0, hr0, hcT, hB, r, b, cert, hwb, hbs, hg, -, -⟩ :=
    regionBack_spec_tab h hcf
  have hp : RegionExportable p := regionExportableB_sound hB
  obtain ⟨-, hneB, ds, pc, -, -, -, hpc, -⟩ := calleeBytes_tab hbs
  have hnd : T.names.Nodup := by
    have hg' := hg
    simp only [regionCoB, Option.all, Bool.and_eq_true] at hg'
    obtain ⟨⟨⟨⟨⟨⟨hnd0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hg'
    exact of_decide_eq_true hnd0
  obtain ⟨hpr, hnoc⟩ := regionCoB_callee hg
  have hrs : ∀ i ∈ b, ∀ f, X86Backend.LprogBytes.remoteSym i.li_i = some f → f ∈ T.names := by
    have hg' := hg
    simp only [regionCoB, renImageB, Option.all_some, Bool.and_eq_true] at hg'
    obtain ⟨-, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩⟩ := hg'
    exact remoteSym_mem_names hpr (calleeBodyBT_spec.mp hb).decode
  have hne := regionCallee_fns_ne_nil hcT
  refine ⟨T, b, pc, regionCallee_sublist hcT, hbs, hpc, callsToAny_of_regionCallee hr0 hcT, hnd,
    hne, fun q hdecq => ?_,
    fun kind lf X hK PT hTc sa hreg V hV fuel G hGT hG Sk sym rd hsym => ?_⟩
  · have hnoq : ∀ c ∈ T.fns, ∀ tg, RInstr.call tg ∉ q c := fun c hc => hnoc c hc _ (hdecq c hc)
    have hR := T.regionBlocks hne q hdecq hneB hnoq T.names (fun _ h => h)
    obtain ⟨pr', hp', hd⟩ := calleeBytes_decode hbs hpr hrs hR.decode
    rw [hpc, Option.some.injEq] at hp'
    subst hp'
    exact ⟨hd, symOf_entry hnd hneB hR.decode pc.length⟩
  · obtain ⟨pc', ds', hpc', -, hR⟩ := ruttF_regionRef_kindsR (a := a) hbs hg rfl kind lf X hK
      hTc sa hreg hp hr0 hwb hGT V hV fuel hG
    rw [hpc] at hpc'
    obtain rfl := Option.some.inj hpc'
    exact hR Sk sym rd hsym

/-! ## 3. The chain and the front composed with the back half -/

/-- **The chain composed with the back half at kernels with array parameters.** As
    `NFProgCallTreeModuleAns.ruttF_extChain_targetA` at the back half of
    `ruttF_regionBack_targetK`: no hypothesis on the array arguments of the functions of `T`,
    the event relation `BackREK lf T`, the answer relation `BackRAR` at the result readers
    `resReadK`, and every call of the narrowed program names an inner head or a symbol of `T`. -/
theorem ruttF_extChain_targetK (tE : TreeCallEnv leafSig nfDialect)
    (Sk₁ : (e : leafSig.Event) → leafSig.Resp e → Prop)
    (hhC : ∀ e₁ e₂, ChainRE e₁ e₂ → ExtEv e₁ → ∀ a₁, Sk₁ e₁ a₁ → ∃ a₂, ChainRA e₁ e₂ a₁ a₂)
    {σ : AbiLayout} {t : NfTy} {p0 : NFProg nfDialect (entryCtx (abiEntry σ)) [t]}
    {p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy t)]}
    (hchain : ChainSA Sk₁ tE p0 p) {a : AbiNames} {linked : List CalleeData}
    {P : Lprog} {bytes : List (BitVec 8)} (h1 : compileRegion σ a p linked = some (P, bytes))
    (hcf : p.callFree = false) :
    ∃ (q : NFProg jasminDialect ((nfCtx σ).map NarrowWords.wideTy)
        ([mapTy (catTy t)].map NarrowWords.wideTy)) (T : CalleeTab) (b : Lcmd) (pc : List RInstr),
      NarrowWords.narrowPrep p = some q
      ∧ callsAll (fun f _ _ => innerHead f || T.names.contains f) q = true
      ∧ T.fns.Sublist linked ∧ calleeBytes (some T) b = some bytes ∧ calleeProg T b = some pc
      ∧ T.names.Nodup ∧ T.fns ≠ []
      ∧ (∀ qb : CalleeData → List RInstr, (∀ c ∈ T.fns, decodeLprog c.bytes = some (qb c)) →
        decodeLprog bytes = some (pc ++ shiftProg pc.length (regionProg (T.regionEntries qb)))
        ∧ ∀ f ∈ T.names, symOf T pc.length (pc.length + T.entryIdx (T.symPos f)) = f)
      ∧ ∀ (kind : String → CalleeKind) (lf : String → LinkedFn) (X : String → CalleeRun),
        (∀ c ∈ T.fns, (kind c.name).Top c ∧ kind c.name = kernelKind (lf c.name) c
          ∧ CalleeSpec (X c.name) (frameSigK (kind c.name))) →
        ∀ {PT : LprogIsa.ProcTable}, (∀ c ∈ T.fns, PT c.name = some (kind c.name).summary) →
        (∀ f ∈ T.names, innerHead f = false) →
        ∀ (sa : AState), σ.Regions sa → ∀ (env : _root_.Hax.Env), σ.EnvOf sa env →
        ∀ (V : Ctxt.Valuation (entryCtx (abiEntry σ))), EntryVals env (abiEntry σ) V →
        ∀ (tf fuel : Nat), tf ≤ fuel → ∀ {G : NFCall jasminDialect → Prop},
        (∀ e, G e → EvOK T e) →
        AllEv G (mfTree fuel q (NarrowWords.mapVal (ctMapValD (mapVal V)))) →
        ∀ (sym : Nat → String) (rd : String → AState → List _root_.Hax.Value),
        (∀ f ∈ T.names, sym (pc.length + T.entryIdx (T.symPos f)) = f) →
        RuttFA Sk₁ (CompRE ChainRE (BackREK lf T))
          (CompRA ChainRE (BackREK lf T) ChainRA (BackRAR (fun f => resReadK (kind f)) X))
          (Relation.Comp (ChainRR t) (OutRel fun v sA =>
            σ.ResultOf sa sA (denVal (NarrowWords.wideTy (mapTy (catTy t)))
              (Ctxt.Var.lookup (d := jasminDialect) (Γ := [NarrowWords.wideTy (mapTy (catTy t))])
                (t := NarrowWords.wideTy (mapTy (catTy t))) .here v))))
          (fun o => o = none) (treeAt linkReader tE tf p0 V)
          fun n => targetTree aMachine pc sym rd n 0 sa := by
  obtain ⟨hB, q, hq, hb, hcfq, -⟩ := compileRegion_ctx (nfCtx_wide σ) h1
  have hcf' := hcfq.trans hcf
  obtain ⟨T, b, pc, hsub, hbs, hpc, hcalls, hnd, hne, hdec, hR⟩ :=
    ruttF_regionBack_targetK hb hcf'
  have hcov : callsAll (fun f _ _ => innerHead f || T.names.contains f) q = true := by
    rw [callsToAny_castProg] at hcalls
    exact callsAll_of_callsToAny _ q hcalls
  refine ⟨q, T, b, pc, hq, hcov, hsub, hbs, hpc, hnd, hne, hdec,
    fun kind lf X hK PT hTc hin sa hreg env henv V hV
    tf fuel hle G hGT hG sym rd hsym => ?_⟩
  have hW : NarrowWords.mapVal (ctMapValD (mapVal V)) ≍ ctMapValD (mapVal V) :=
    NarrowWords.mapVal_heq_of_wide (nfCtx_wide σ) _
  have hmf : mfTree fuel q (NarrowWords.mapVal (ctMapValD (mapVal V)))
      = treeAt pureReader eventEnv fuel (NarrowWords.castProg (nfCtx_wide σ) rfl q)
        (ctMapValD (mapVal V)) := by
    rw [← mfTree_castProg fuel (nfCtx_wide σ) q _ _ hW.symm]
    exact NFProgCallTreeRefRutt.mfTree_eq_treeAt hin fuel _ hcalls _
  have hch := hchain hB q hq V (NFToRoute.inRange_entry henv V hV) tf fuel hle
  have hback := hR kind lf X hK hTc sa hreg (ctMapValD (mapVal V))
    (NFToRoute.abiValOf_mapVal henv V hV) fuel hGT (hmf ▸ hG) (fun _ _ => True) sym rd hsym
  refine NFProgCallTreeOracle.RuttFA.imp
    (RE := CompRE (fun e₀ e => ChainRE e₀ e ∧ ExtEv e₀) (BackREK lf T))
    (RA := CompRA (fun e₀ e => ChainRE e₀ e ∧ ExtEv e₀) (BackREK lf T) ChainRA
      (BackRAR (fun f => resReadK (kind f)) X))
    (fun _ _ h => h) (fun _ _ ⟨e₁, h, h'⟩ => ⟨e₁, h.1, h'⟩)
    (fun _ _ _ _ _ h e₁ he₁ he₂ => h e₁ he₁.1 he₂) (fun _ _ h => h) (fun _ h => h) ?_
  refine RuttSA.trans_ruttFA (fun e₁ e₂ he a₁ ha₁ => ?_) (fun r₀ r₁ hr hf => ?_)
    (hmf ▸ hch) hback
  · obtain ⟨a₂, ha₂⟩ := hhC e₁ e₂ he.1 he.2 a₁ ha₁
    exact ⟨a₂, trivial, ha₂⟩
  · obtain ⟨m₁, ⟨m₀, h1, h2⟩, h3⟩ := hr
    subst hf
    exact eq_none_of_outRel h1 (eq_none_of_outRel h2 (eq_none_of_outRel h3 rfl))

/-- **The front composed with the chain and the back half at kernels with array parameters.**
    As `NFProgCallTreeModuleAns.ruttF_front_targetDA` at the back half of
    `ruttF_extChain_targetK`: no hypothesis on the array arguments of the functions of `T`, the
    event relation `BackREK lf T`, the answer relation `BackRAR` at the result readers `resReadK`,
    and every call of the narrowed program names an inner head or a symbol of `T`. -/
theorem ruttF_front_targetDK {m : HaxModule} {σ : AbiLayout}
    {q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]}
    {p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)]}
    {a : AbiNames} {linked : List CalleeData} {P : Lprog} {bytes : List (BitVec 8)}
    (h1 : compileRegion σ a p linked = some (P, bytes)) (hcf : p.callFree = false)
    (tE : TreeCallEnv leafSig nfDialect) (Sk₁ : (e : leafSig.Event) → leafSig.Resp e → Prop)
    (hchain : ChainSA Sk₁ tE q.2 p)
    (hhC : ∀ e₁ e₂, ChainRE e₁ e₂ → ExtEv e₁ → ∀ a₁, Sk₁ e₁ a₁ → ∃ a₂, ChainRA e₁ e₂ a₁ a₂)
    (hS : ∀ e, keepL m e = false →
      Sk₁ e (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e))
    (Sk₀ : (e : linkSig.Event) → linkSig.Resp e → Prop)
    (hhF : ∀ e₀ e₁, FrontRET m e₀ e₁ → ∀ a₀, Sk₀ e₀ a₀ → ∃ a₁, Sk₁ e₁ a₁ ∧ FrontRA e₀ e₁ a₀ a₁)
    (hlinked : linked = m.linked.filterMap LinkedFn.calleeData) :
    ∃ (q' : NFProg jasminDialect ((nfCtx σ).map NarrowWords.wideTy)
        ([mapTy (catTy q.1)].map NarrowWords.wideTy)) (T : CalleeTab) (b : Lcmd)
        (pc : List RInstr),
      NarrowWords.narrowPrep p = some q'
      ∧ callsAll (fun f _ _ => innerHead f || T.names.contains f) q' = true
      ∧ T.fns.Sublist linked ∧ calleeBytes (some T) b = some bytes ∧ calleeProg T b = some pc
      ∧ T.names.Nodup ∧ T.fns ≠ []
      ∧ (∀ qb : CalleeData → List RInstr, (∀ c ∈ T.fns, decodeLprog c.bytes = some (qb c)) →
        decodeLprog bytes = some (pc ++ shiftProg pc.length (regionProg (T.regionEntries qb)))
        ∧ ∀ f ∈ T.names, symOf T pc.length (pc.length + T.entryIdx (T.symPos f)) = f)
      ∧ ∀ (kind : String → CalleeKind) (lf : String → LinkedFn) (X : String → CalleeRun),
        (∀ c ∈ T.fns, (kind c.name).Top c ∧ kind c.name = kernelKind (lf c.name) c
          ∧ CalleeSpec (X c.name) (frameSigK (kind c.name))) →
        ∀ {PT : LprogIsa.ProcTable}, (∀ c ∈ T.fns, PT c.name = some (kind c.name).summary) →
        (∀ f ∈ T.names, innerHead f = false) →
        ∀ (sa : AState), σ.Regions sa → ∀ (env : Env), σ.EnvOf sa env →
        ∀ (V : Ctxt.Valuation (entryCtx (abiEntry σ))), EntryVals env (abiEntry σ) V →
        ∀ (tf : Nat) {G : NFCall jasminDialect → Prop}, (∀ e, G e → EvOK T e) →
        AllEv G (mfTree tf q' (NarrowWords.mapVal (ctMapValD (mapVal V)))) →
        ∀ (sym : Nat → String) (rd : String → AState → List Value),
        (∀ f ∈ T.names, sym (pc.length + T.entryIdx (T.symPos f)) = f) →
        ∀ (t₀ : CallTree linkSig (Outcome × Env)),
        RuttSA Sk₀ (FrontRET m) FrontRA (FrontRR q.1) srcFail t₀
          (answerOut (keepL m) (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)))
            (treeAt linkReader tE tf q.2 V)) →
        RuttFA Sk₀ (CompRE (FrontRET m) (CompRE ChainRE (BackREK lf T)))
          (CompRA (FrontRET m) (CompRE ChainRE (BackREK lf T)) FrontRA
            (CompRA ChainRE (BackREK lf T) ChainRA (BackRAR (fun f => resReadK (kind f)) X)))
          (Relation.Comp (FrontRR q.1) (Relation.Comp (ChainRR q.1) (OutRel fun v sA =>
            σ.ResultOf sa sA (denVal (NarrowWords.wideTy (mapTy (catTy q.1)))
              (Ctxt.Var.lookup (d := jasminDialect)
                (Γ := [NarrowWords.wideTy (mapTy (catTy q.1))])
                (t := NarrowWords.wideTy (mapTy (catTy q.1))) .here v)))))
          srcFail t₀ fun n => targetTree aMachine pc sym rd n 0 sa := by
  obtain ⟨q', T, b, pc, hq', hcov, hsub, hbs, hpc, hnd, hne, hdec, hR⟩ :=
    ruttF_extChain_targetK tE Sk₁ hhC hchain h1 hcf
  refine ⟨q', T, b, pc, hq', hcov, hsub, hbs, hpc, hnd, hne, hdec,
    fun kind lf X hK PT hTc hin sa hreg env
    henv V hV tf G hGT hG sym rd hsym t₀ hfront => ?_⟩
  have hback := hR kind lf X hK hTc hin sa hreg env henv V hV tf tf le_rfl hGT hG sym rd hsym
  refine RuttSA.trans_ruttFA hhF
    (fun r₀ r₁ hr hf => by subst hf; exact NFProgCallTreeCompose.srcFail_of_frontRR hr)
    hfront (RuttFA.answerOut (keepL m) (fun e₁ e₂ he => ?_) hS hback)
  obtain ⟨e₄, hC, -, c, hc, -⟩ := he
  obtain ⟨hcm, hcn⟩ := CalleeTab.lookup_spec hc
  rw [hlinked] at hsub
  obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hcm)
  have hn : l.name = e₁.name := by
    rw [← (CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1, hcn,
      NFProgCallTreeModule.chainRE_name hC]
  exact List.any_eq_true.mpr ⟨l, hl, by simp [hn]⟩

/-! ## 4. The separation contracts at an answer predicate -/

/-- **The answers of the separation contracts at an answer predicate at `BackREK`.** As
    `NFProgCallTreeModuleAns.compRA_of_contractRACA`, at linked kernels whose parameters are
    words, integers or word arrays and whose result is a `64`-bit word or an array of `64`-bit
    words (`hparA`), without the hypothesis that the functions of `T` have no array argument, at
    the event relation `BackREK lf T` and the kinds `kernelKind` of the linked kernels. Answers
    related by `contractRACA A m` are related by the composition of the answer relations of the
    front, the chain and the back half at `BackRAR` at the result readers `resReadK` of the kinds
    (the word of the result register, or the words of the destination array at the entry value
    of its register) and the run relations of the frame contracts. -/
theorem compRA_of_contractRACK {A : AnsPred} {m : HaxModule} {T : CalleeTab}
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hsub : T.fns.Sublist (m.linked.filterMap LinkedFn.calleeData))
    (hparA : ∀ l ∈ m.linked, (∀ p ∈ l.params, wordArrTy p.2 = true) ∧ linkResOk l.res = true)
    (kind : String → CalleeKind) (lf : String → LinkedFn)
    (hlf : ∀ c ∈ T.fns, ∀ l ∈ m.linked, l.calleeData = some c →
      lf c.name = l ∧ kind c.name = kernelKind l c)
    (tr₀ : List CTLeak)
    {e₀ : linkSig.Event} {e₅ : (kSig AState).Event} {a₀ : linkSig.Resp e₀}
    {a₅ : (kSig AState).Resp e₅} (hc : contractRACA A m e₀ e₅ a₀ a₅) :
    CompRA (FrontRET m)
      (CompRE ChainRE (fun e₄ e₅ => BackREK lf T e₄ e₅ ∧ IsCallEv (linkRead m) e₅))
      FrontRA (CompRA ChainRE (fun e₄ e₅ => BackREK lf T e₄ e₅ ∧ IsCallEv (linkRead m) e₅)
        ChainRA (BackRAR (fun f => resReadK (kind f))
          (fun f => contractRun (lf f).frameContract tr₀))) e₀ e₅ a₀ a₅ := by
  intro e₁ hFT hCB
  obtain ⟨l, hl, -, hall⟩ := id hc
  have hret : e₁.ret = l.res := by
    obtain ⟨⟨-, -, l', hl', hr⟩, -⟩ := hFT
    rw [hl] at hl'
    obtain rfl := Option.some.inj hl'
    exact hr
  have hn1 : e₁.name = LinkCall.name e₀ := hFT.1.1
  -- The callee of the call in `T`, and its linked kernel.
  obtain ⟨e₄₀, hC₀, ⟨-, c, hc5, -⟩, -⟩ := hCB
  have hn₄ : e₄₀.name = LinkCall.name e₀ := (NFProgCallTreeModule.chainRE_name hC₀).trans hn1
  rw [hn₄] at hc5
  obtain ⟨hcm, hcn⟩ := CalleeTab.lookup_spec hc5
  obtain ⟨l', hl'm, hlc⟩ := List.mem_filterMap.mp (hsub.subset hcm)
  have hll : l' = l := by
    have h1 := find?_name_of_nodup hnd hl'm
    rw [← (CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1, hcn, hl] at h1
    exact (Option.some.inj h1).symm
  subst hll
  obtain ⟨hlf1, hlf2⟩ := hlf c hcm l' hl'm hlc
  obtain ⟨htop, -, -, -⟩ := (hk l' hl'm).kind_facts hlc
  rcases ((hk l' hl'm).code c hlc).1 with ⟨-, hres0⟩ | ⟨po, n, hL, hres0⟩
  swap
  · -- An out result: the words of the destination array.
    have hw : l'.res = .arr n (.word 64) := by
      rcases linkResOk_iff.mp (hparA l' hl'm).2 with h | ⟨n', h⟩
      · rw [h] at hres0
        cases hres0
      · rw [h] at hres0 ⊢
        cases hres0
        rfl
    obtain ⟨kd, hcr, hdk, -⟩ := outCallee_facts hlc hL rfl
    have hkind : kernelKind l' c = .outC l' c.ins po n := by
      simp [kernelKind, hcr, List.getD_eq_getElem?_getD, hdk]
    rw [hkind] at hlf2
    have hval : ∀ v, (a₀ : Option Value) = some v → ∃ s', (a₅ : Option AState) = some s'
        ∧ v = .array (wordsAt s'.mem ((KCall.entry e₅).regs (phys po)) n)
        ∧ contractRun l'.frameContract () (KCall.entry e₅) () s' := by
      intro v hv
      obtain ⟨s', hs', hres', hrun, -⟩ := hall v hv
      refine ⟨s', hs', ?_, hrun⟩
      simpa [AbiLayout.ResultOf, hL.result, ResultKind.read] using hres'
    obtain ⟨n₁, as₁, r₁, xs₁⟩ := e₁
    dsimp only at hret hn1
    rw [hw] at hret
    subst hret
    refine ⟨(a₀ : Option Value).bind (dec (.arr n (.word 64))), ?_, ?_⟩
    · -- The source answer is the encoding of the answer of the leaf call.
      change (a₀ : Option Value)
        = ((a₀ : Option Value).bind (dec (.arr n (.word 64)))).map (enc (.arr n (.word 64)))
      cases ha : (a₀ : Option Value) with
      | none => rfl
      | some v =>
        obtain ⟨s', -, rfl, -⟩ := hval v ha
        rw [Option.bind_some, X86Backend.LinkedFnCallee.dec_arr_wordsAt, Option.map_some,
          ← CatCrypt.Crypto.Hax.ImpToNF.dec_sound _ _ _
            (X86Backend.LinkedFnCallee.dec_arr_wordsAt _ _ _)]
    · intro e₄ hC hB
      obtain ⟨e₃, ⟨e₂, hE, hM⟩, hW⟩ := id hC
      obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
      obtain ⟨hn2, has2, hrs2, -⟩ := hE
      dsimp only at hn2 has2 hrs2
      subst hrs2
      subst has2
      subst hM
      subst hW
      refine ⟨((a₀ : Option Value).bind (dec (.arr n (.word 64)))).map fun y =>
        transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
          (transArgs catToJasmin.mapTy (fun x => ctTransTy x)
            (HVector.cons y .nil :
              Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))])), ?_, ?_⟩
      · -- The answers of the chain: the array, transported.
        generalize (a₀ : Option Value).bind (dec (.arr n (.word 64))) = a₁
        intro e₃' hA' hW'
        obtain ⟨e₂', hE', hM'⟩ := hA'
        obtain ⟨n₂', as₂', rs₂', xs₂'⟩ := e₂'
        obtain ⟨-, has2', hrs2', -⟩ := hE'
        dsimp only at has2' hrs2'
        subst hrs2'
        subst has2'
        subst hM'
        refine ⟨a₁.map fun y => transArgs catToJasmin.mapTy (fun x => ctTransTy x)
          (HVector.cons y .nil :
            Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))]),
          fun e₂'' hE'' hM'' => ?_, fun y hy => ?_⟩
        · obtain ⟨n₂'', as₂'', rs₂'', xs₂''⟩ := e₂''
          obtain ⟨-, has2'', hrs2'', -⟩ := hE''
          dsimp only at has2'' hrs2''
          subst hrs2''
          subst has2''
          refine ⟨a₁.map fun y => (HVector.cons y .nil :
            Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))]), fun y hy => ?_,
            fun y hy => ?_⟩
          · refine ⟨y, ?_, fun _ => rfl⟩
            rw [hy]
            rfl
          · cases a₁ with
            | none => cases hy
            | some y₀ =>
              cases hy
              rfl
        · cases a₁ with
          | none => cases hy
          | some y₀ =>
            cases hy
            rfl
      · -- The answer of the back half: the words of the destination, the frame run.
        obtain ⟨⟨-, c', hc5', -⟩, -⟩ := hB
        dsimp only at hc5' hn2
        have hn₀ : n₂ = LinkCall.name e₀ := hn2.trans hn1
        rw [hn₀, hc5] at hc5'
        obtain rfl := Option.some.inj hc5'
        cases hav : (a₀ : Option Value) with
        | none =>
          left
          rfl
        | some v =>
          right
          obtain ⟨s', hs', rfl, hrun⟩ := hval v hav
          refine ⟨transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
            (transArgs catToJasmin.mapTy (fun x => ctTransTy x)
              (HVector.cons (fun j : Fin n => read64 s'.mem
                  (cellAt ((KCall.entry e₅).regs (phys po)) j.val)) .nil :
                Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))])),
            s', tr₀, ?_, hs', ?_, ?_⟩
          · rw [Option.bind_some, X86Backend.LinkedFnCallee.dec_arr_wordsAt]
            rfl
          · change contractRun (lf n₂).frameContract tr₀ _ tr₀ s'
            rw [hn₀, ← hcn, hlf1]
            exact ⟨rfl, hrun.2⟩
          · intro dst u
            dsimp only
            rw [hn₀, ← hcn, hlf2]
            simp only [resReadK, LprogIsa.retRes_arr]
            rfl
  -- A register result: the word of the result register.
  have hw : l'.res = .word 64 := by
    rcases linkResOk_iff.mp (hparA l' hl'm).2 with h | ⟨n', h⟩
    · exact h
    · rw [h] at hres0
      cases hres0
  obtain ⟨r, hres⟩ := LinkedKernel.res_reg_of_word (hk l' hl'm) hlc hw
  have hkind : kernelKind l' c = .ins l' c.ins c.resReg := by
    simp only [kernelKind, hres]
  rw [hkind] at htop hlf2
  obtain ⟨-, hL, -⟩ := htop
  have hval : ∀ v, (a₀ : Option Value) = some v → ∃ s', (a₅ : Option AState) = some s'
      ∧ v = .int (s'.regs (phys c.resReg)).toNat
      ∧ contractRun l'.frameContract () (KCall.entry e₅) () s' := by
    intro v hv
    obtain ⟨s', hs', hres', hrun, -⟩ := hall v hv
    refine ⟨s', hs', ?_, hrun⟩
    simpa [AbiLayout.ResultOf, hL.result, ResultKind.read] using hres'
  obtain ⟨n₁, as₁, r₁, xs₁⟩ := e₁
  dsimp only at hret hn1
  rw [hw] at hret
  subst hret
  refine ⟨(a₀ : Option Value).bind (dec (.word 64)), ?_, ?_⟩
  · -- The source answer is the encoding of the answer of the leaf call.
    change (a₀ : Option Value) = ((a₀ : Option Value).bind (dec (.word 64))).map (enc (.word 64))
    cases ha : (a₀ : Option Value) with
    | none => rfl
    | some v =>
      obtain ⟨s', -, rfl, -⟩ := hval v ha
      rw [Option.bind_some, dec_word_int_toNat, Option.map_some]
      rfl
  · intro e₄ hC hB
    obtain ⟨e₃, ⟨e₂, hE, hM⟩, hW⟩ := id hC
    obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
    obtain ⟨hn2, has2, hrs2, -⟩ := hE
    dsimp only at hn2 has2 hrs2
    subst hrs2
    subst has2
    subst hM
    subst hW
    refine ⟨((a₀ : Option Value).bind (dec (.word 64))).map fun y =>
      transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
        (transArgs catToJasmin.mapTy (fun x => ctTransTy x)
          (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)])), ?_, ?_⟩
    · -- The answers of the chain: the word, transported.
      generalize (a₀ : Option Value).bind (dec (.word 64)) = a₁
      intro e₃' hA' hW'
      obtain ⟨e₂', hE', hM'⟩ := hA'
      obtain ⟨n₂', as₂', rs₂', xs₂'⟩ := e₂'
      obtain ⟨-, has2', hrs2', -⟩ := hE'
      dsimp only at has2' hrs2'
      subst hrs2'
      subst has2'
      subst hM'
      refine ⟨a₁.map fun y => transArgs catToJasmin.mapTy (fun x => ctTransTy x)
        (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)]),
        fun e₂'' hE'' hM'' => ?_, fun y hy => ?_⟩
      · obtain ⟨n₂'', as₂'', rs₂'', xs₂''⟩ := e₂''
        obtain ⟨-, has2'', hrs2'', -⟩ := hE''
        dsimp only at has2'' hrs2''
        subst hrs2''
        subst has2''
        refine ⟨a₁.map fun y => (HVector.cons y .nil :
          Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)]), fun y hy => ?_,
          fun y hy => ?_⟩
        · refine ⟨y, ?_, rfl⟩
          rw [hy]
          rfl
        · cases a₁ with
          | none => cases hy
          | some y₀ =>
            cases hy
            rfl
      · cases a₁ with
        | none => cases hy
        | some y₀ =>
          cases hy
          rfl
    · -- The answer of the back half: the word of the result register, the frame run.
      obtain ⟨⟨-, c', hc5', -⟩, -⟩ := hB
      dsimp only at hc5' hn2
      have hn₀ : n₂ = LinkCall.name e₀ := hn2.trans hn1
      rw [hn₀, hc5] at hc5'
      obtain rfl := Option.some.inj hc5'
      cases hav : (a₀ : Option Value) with
      | none =>
        left
        rfl
      | some v =>
        right
        obtain ⟨s', hs', rfl, hrun⟩ := hval v hav
        refine ⟨transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
          (transArgs catToJasmin.mapTy (fun x => ctTransTy x)
            (HVector.cons (s'.regs (phys c.resReg)) .nil :
              Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)])),
          s', tr₀, ?_, hs', ?_, ?_⟩
        · rw [Option.bind_some, dec_word_int_toNat]
          rfl
        · change contractRun (lf n₂).frameContract tr₀ _ tr₀ s'
          rw [hn₀, ← hcn, hlf1]
          exact ⟨rfl, hrun.2⟩
        · intro dst u
          dsimp only
          rw [hn₀, ← hcn, hlf2]
          rfl

/-- **The composed call trees of a module of linked kernels with array parameters at the
    separation contracts at an answer predicate, with the decoding of the bytes.** As
    `NFProgCallTreeModuleAns.ruttF_contracts_targetDA`, at linked kernels whose parameters are
    words, integers or word arrays and whose result is a `64`-bit word or an array of `64`-bit
    words (`hparA`), with no hypothesis on the array arguments of the functions of the table
    `T`: every call of the narrowed program names an inner head or a symbol of `T`, and every
    source tree related by the front at the skip predicate `Sk₀` to the call tree of the program
    of `haxToNF` is related by `RuttFA Sk₀` to the target trees of the calling body at the linked
    reader, at `contractREG`, `contractRACA A`, `resRel` and `srcFail`, for every answer
    predicate `A`. -/
theorem ruttF_contracts_targetDK {m : HaxModule} {σ : AbiLayout}
    {q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]}
    (hq : haxToNF σ m = some q)
    {p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)]}
    {a : AbiNames} {linked : List CalleeData} {P : Lprog} {bytes : List (BitVec 8)}
    (h1 : compileRegion σ a p linked = some (P, bytes)) (hcf : p.callFree = false)
    (tE : TreeCallEnv leafSig nfDialect) (Sk₁ : (e : leafSig.Event) → leafSig.Resp e → Prop)
    (hchain : ChainSA Sk₁ tE q.2 p)
    (hhC : ∀ e₁ e₂, ChainRE e₁ e₂ → ExtEv e₁ → ∀ a₁, Sk₁ e₁ a₁ → ∃ a₂, ChainRA e₁ e₂ a₁ a₂)
    (hS : ∀ e, keepL m e = false →
      Sk₁ e (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e))
    (Sk₀ : (e : linkSig.Event) → linkSig.Resp e → Prop)
    (hhF : ∀ e₀ e₁, FrontRET m e₀ e₁ → ∀ a₀, Sk₀ e₀ a₀ → ∃ a₁, Sk₁ e₁ a₁ ∧ FrontRA e₀ e₁ a₀ a₁)
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hlinked : linked = m.linked.filterMap LinkedFn.calleeData)
    (hparA : ∀ l ∈ m.linked, (∀ p ∈ l.params, wordArrTy p.2 = true) ∧ linkResOk l.res = true)
    (A : AnsPred) (tr₀ : List CTLeak) :
    ∃ (q' : NFProg jasminDialect ((nfCtx σ).map NarrowWords.wideTy)
        ([mapTy (catTy q.1)].map NarrowWords.wideTy)) (T : CalleeTab) (b : Lcmd)
        (pc : List RInstr),
      NarrowWords.narrowPrep p = some q'
      ∧ callsAll (fun f _ _ => innerHead f || T.names.contains f) q' = true
      ∧ T.fns.Sublist linked ∧ calleeBytes (some T) b = some bytes ∧ calleeProg T b = some pc
      ∧ T.names.Nodup
      ∧ (∀ qb : CalleeData → List RInstr, (∀ c ∈ T.fns, decodeLprog c.bytes = some (qb c)) →
        decodeLprog bytes = some (pc ++ shiftProg pc.length (regionProg (T.regionEntries qb)))
        ∧ ∀ f ∈ T.names, symOf T pc.length (pc.length + T.entryIdx (T.symPos f)) = f)
      ∧ ((∀ f ∈ T.names, innerHead f = false) →
        ∀ (sa : AState), σ.Regions sa → ∀ (env : Env), σ.EnvOf sa env →
        ∀ (V : Ctxt.Valuation (entryCtx (abiEntry σ))), EntryVals env (abiEntry σ) V →
        ∀ (tf : Nat) {G : NFCall jasminDialect → Prop}, (∀ e, G e → EvOK T e) →
        AllEv G (mfTree tf q' (NarrowWords.mapVal (ctMapValD (mapVal V)))) →
        ∀ (sym : Nat → String),
        (∀ f ∈ T.names, sym (pc.length + T.entryIdx (T.symPos f)) = f) →
        ∀ (t₀ : CallTree linkSig (Outcome × Env)),
        RuttSA Sk₀ (FrontRET m) FrontRA (FrontRR q.1) srcFail t₀
          (answerOut (keepL m) (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)))
            (treeAt linkReader tE tf q.2 V)) →
        RuttFA Sk₀ (contractREG m) (contractRACA A m) (resRel σ sa) srcFail t₀
          fun n => targetTree aMachine pc sym (linkRead m) n 0 sa) := by
  obtain ⟨q', T, b, pc, hq', hcov, hsub, hbs, hpc, hnd', hne, hdec, hR⟩ :=
    ruttF_front_targetDK h1 hcf tE Sk₁ hchain hhC hS Sk₀ hhF hlinked
  have hout : OutTy q.1 := outTy_of_outTyB q.1 (haxToNF_eq_some_res hq)
  subst hlinked
  refine ⟨q', T, b, pc, hq', hcov, hsub, hbs, hpc, hnd', hdec,
    fun hin sa hreg env henv V hV tf G hGT hG sym hsym t₀ hfront => ?_⟩
  obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨l₀, -, -⟩ := List.mem_filterMap.mp (hsub.subset hc₀)
  -- The linked function and the kind of a symbol.
  let lf : String → LinkedFn := fun f => (m.linked.find? (·.name == f)).getD l₀
  let kind : String → CalleeKind := moduleKind m.linked (.ins l₀ [] "")
  have hfind : ∀ c ∈ T.fns, ∀ l ∈ m.linked, l.calleeData = some c →
      m.linked.find? (·.name == c.name) = some l := by
    intro c _ l hl hlc
    rw [(CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1]
    exact find?_name_of_nodup hnd hl
  have hlf : ∀ c ∈ T.fns, ∀ l ∈ m.linked, l.calleeData = some c →
      lf c.name = l ∧ kind c.name = kernelKind l c := by
    intro c hc l hl hlc
    refine ⟨by simp only [lf, hfind c hc l hl hlc, Option.getD_some], ?_⟩
    simp only [kind, moduleKind, hfind c hc l hl hlc, hlc, Option.bind_some, Option.map_some,
      Option.getD_some]
  have hK : ∀ c ∈ T.fns, (kind c.name).Top c ∧ kind c.name = kernelKind (lf c.name) c
      ∧ CalleeSpec (contractRun (lf c.name).frameContract tr₀) (frameSigK (kind c.name)) := by
    intro c hc
    obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hc)
    obtain ⟨h1, h2⟩ := hlf c hc l hl hlc
    obtain ⟨htop, -, -, -⟩ := (hk l hl).kind_facts hlc
    rw [h2, h1]
    refine ⟨htop, rfl, ?_⟩
    unfold kernelKind
    split <;> exact calleeSpec_contractRun_frame _ _ _ _
  have H := hR kind lf (fun f => contractRun (lf f).frameContract tr₀) hK
    (PT := NFProgCallTreeKinds.summaryOf m.linked (.ins l₀ [] "")) (fun _ _ => rfl) hin sa
    hreg env henv V hV tf hGT hG sym (linkRead m) hsym t₀ hfront
  have H' := RuttFA.and_target H
    (fun n => NFProgCallTreeEvent.allEvT_targetTree pc sym (linkRead m) n 0 sa)
  have hlfF : ∀ f l, m.linked.find? (·.name == f) = some l → lf f = l := by
    intro f l hl
    simp only [lf, hl, Option.getD_some]
  refine NFProgCallTreeOracle.RuttFA.imp (fun _ _ h => h) (fun e₀ e₅ he => ?_)
    (fun e₀ e₅ a₀ a₅ he ha => ?_) (fun r₀ r₅ hr => NFProgCallTreeResult.resRel_of_comp hout hr)
    (fun _ h => h) H'
  · obtain ⟨⟨e₁, h1, e₄, h4, h5⟩, hIs⟩ := he
    exact contractREG_of_compK hnd hk hsub hlfF hparA ⟨e₁, h1, e₄, h4, h5, hIs⟩
  · obtain ⟨-, hIs⟩ := he
    have hC := compRA_of_contractRACK hnd hk hsub hparA kind lf hlf tr₀ ha
    intro e₁ hF hCB
    obtain ⟨e₄, h4, h5⟩ := hCB
    obtain ⟨a₁, hFA, hrest⟩ := hC e₁ hF ⟨e₄, h4, h5, hIs⟩
    exact ⟨a₁, hFA, fun e₄' h4' h5' => hrest e₄' h4' ⟨h5', hIs⟩⟩

/-! ## 5. The module statement -/

/-- **The relation of the call trees of a module of linked kernels with array parameters and
    word or word-array results at the separation contracts at an answer predicate, from the
    front.** As `NFProgCallTreeModuleAns.r3FA_of_front`, with the parameters of the linked
    functions words, integers or arrays of `64`-bit words and their results `64`-bit words or
    arrays of `64`-bit words (`hparA`), no
    hypothesis that the data of the linked functions have no array argument, and no hypothesis on
    the events of the narrowed program: the table of callees covers its calls, so its events meet
    `EvOK` (`NFCallTreeR3EvKinds.allEv_evOK_of_kernels`). Under the shape conditions on `m`, the
    chain of the program of `haxToNF` at a skip predicate `Sk₁` (`ChainSA`) whose answers have
    answers related by the chain and which admits the answers of the leaf table outside the linked
    functions, and the front at a skip predicate `Sk₀` whose answers at an event related to a leaf
    call have answers of `Sk₁` related by `FrontRA`, the source call tree of the entry is related
    by `RuttFA Sk₀` to the target trees of the calling body at `contractREG` and `contractRACA A`,
    for every answer predicate `A`. -/
theorem r3FA_of_frontK {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hn : narrowOk m σ = false) (hpt : pairTailOf m σ = none)
    (hcf : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t])
      (p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)]), haxToNF σ m = some q →
      (extChain (linkedDecls m CatCrypt.Crypto.Hax.hax64WExit) _ q.1).run q.2
        = some p → p.callFree = false)
    (tE : TreeCallEnv leafSig nfDialect) (Sk₁ : (e : leafSig.Event) → leafSig.Resp e → Prop)
    (hchain : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t])
      (p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)]), haxToNF σ m = some q →
      (extChain (linkedDecls m CatCrypt.Crypto.Hax.hax64WExit) _ q.1).run q.2
        = some p → ChainSA Sk₁ tE q.2 p)
    (hhC : ∀ e₁ e₂, ChainRE e₁ e₂ → ExtEv e₁ → ∀ a₁, Sk₁ e₁ a₁ → ∃ a₂, ChainRA e₁ e₂ a₁ a₂)
    (hS : ∀ e, keepL m e = false →
      Sk₁ e (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e))
    (hparA : ∀ l ∈ m.linked, (∀ p ∈ l.params, wordArrTy p.2 = true) ∧ linkResOk l.res = true)
    (hin : ∀ l ∈ m.linked, innerHead l.name = false)
    (Sk₀ : (e : linkSig.Event) → linkSig.Resp e → Prop)
    (hhF : ∀ e₀ e₁, FrontRET m e₀ e₁ → ∀ a₀, Sk₀ e₀ a₀ → ∃ a₁, Sk₁ e₁ a₁ ∧ FrontRA e₀ e₁ a₀ a₁)
    (hfront : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]),
      haxToNF σ m = some q → ∀ (sa : AState), σ.Regions sa → ∀ (env : Env), σ.EnvOf sa env →
      ∀ (fuelC fuel : Nat), ∃ (V : Ctxt.Valuation (entryCtx (abiEntry σ))) (tf : Nat),
        EntryVals env (abiEntry σ) V
        ∧ RuttSA Sk₀ (FrontRET m) FrontRA (FrontRR q.1) srcFail
          (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel m.entry.erase env)
          (answerOut (keepL m) (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)))
            (treeAt linkReader tE tf q.2 V)))
    (A : AnsPred) :
    ∃ (pc Q : List RInstr) (sym : Nat → String),
      decodeLprog bytes = some (pc ++ shiftProg pc.length Q) ∧
      ∀ (sa : AState), σ.Regions sa → ∀ env, σ.EnvOf (narrowEntry m σ sa) env →
        ∀ fuelC fuel,
          RuttFA Sk₀ (contractREG m) (contractRACA A m) (resRel σ sa) srcFail
            (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel
              m.entry.erase env)
            (fun fuelT => targetTree aMachine pc sym (linkRead m) fuelT 0 sa) := by
  have hca : compileARegion m σ fname = some (P, bytes) := by
    rw [← pairTailOf_none_compileA_eq hpt fname hn]
    exact hc
  have hca' := (NFEntry.compileR_eq_bind haxEntry m σ fname
    (m.linked.filterMap LinkedFn.calleeData)).symm.trans hca
  obtain ⟨q, hq, hca⟩ := Option.bind_eq_some_iff.mp hca'
  obtain ⟨p, hp, h1⟩ := Option.bind_eq_some_iff.mp hca
  obtain ⟨q', T, b, pc, hq', hcov, hsub, hbs, hpc, hndT, hdec, hR⟩ :=
    ruttF_contracts_targetDK hq h1 (hcf q p hq hp) tE Sk₁ (hchain q p hq hp) hhC hS Sk₀ hhF
      hnd hk rfl hparA A []
  obtain ⟨hdB, hsym⟩ := hdec _ (NFProgCallTreeModule.decode_moduleBlock hnd hk hsub)
  refine ⟨pc, regionProg (T.regionEntries fun c => moduleBlock m.linked c.name),
    symOf T pc.length, hdB, fun sa hreg env henv fuelC fuel => ?_⟩
  have hne : narrowEntry m σ sa = sa := by simp [narrowEntry, hn]
  rw [hne] at henv
  obtain ⟨V, tf, hV, hfr⟩ := hfront q hq sa hreg env henv fuelC fuel
  have hinT : ∀ f ∈ T.names, innerHead f = false := by
    intro f hf
    obtain ⟨c, hcT, rfl⟩ := List.mem_map.mp hf
    obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hcT)
    rw [(CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1]
    exact hin l hl
  exact hR hinT sa hreg env henv V hV tf (G := EvOK T) (fun _ he => he)
    (NFCallTreeR3EvKinds.allEv_evOK_of_kernels hnd hk T hsub q p q' hq hp hq' hcov tf V)
    (symOf T pc.length) hsym _ hfr

/-! ## 6. The module statement at the typed skip predicate -/

open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleAns (TypedSk linked_of_keepL
  chainRA_word chainSA_of_skip compRA_extMap_word)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeExt (ExtRE ExtRA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOpt (MapRE MapRA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeChain (linkResOk_of_mem_linkedDecls)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFMontify (montEnv)

/-- **The answers of the translation and the lowering at a word-array result**: at a leaf call
    whose result is an array of `n` words, every answer has an answer related by the composed
    answer relation of `nfToCatExt` and the lowering to `jasminDialect`, the array
    transported. -/
theorem compRA_extMap_arr {n : Nat} {e₁ : leafSig.Event} {e₃ : (nfCallSig jasminDialect).Event}
    (hr : e₁.ret = .arr n (.word 64))
    (hC : CompRE ExtRE (MapRE catToJasmin fun x => ctTransTy x) e₁ e₃) (a₁ : leafSig.Resp e₁) :
    ∃ a₃, CompRA ExtRE (MapRE catToJasmin fun x => ctTransTy x) ExtRA
      (MapRA catToJasmin fun x => ctTransTy x) e₁ e₃ a₁ a₃ := by
  obtain ⟨n₁, as₁, r₁, xs₁⟩ := e₁
  dsimp only at hr
  subst hr
  obtain ⟨e₂, hE, hM⟩ := id hC
  obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
  obtain ⟨-, has2, hrs2, -⟩ := hE
  dsimp only at has2 hrs2
  subst hrs2
  subst has2
  subst hM
  refine ⟨a₁.map fun y => transArgs catToJasmin.mapTy (fun x => ctTransTy x)
    (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))]),
    fun e₂' hE' _ => ?_⟩
  obtain ⟨n₂', as₂', rs₂', xs₂'⟩ := e₂'
  obtain ⟨-, has2', hrs2', -⟩ := hE'
  dsimp only at has2' hrs2'
  subst hrs2'
  subst has2'
  refine ⟨a₁.map fun y => (HVector.cons y .nil :
    Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))]), fun y hy => ?_,
    fun y hy => ?_⟩
  · refine ⟨y, ?_, fun _ => rfl⟩
    rw [hy]
    rfl
  · cases a₁ with
    | none => cases hy
    | some y₀ =>
      cases hy
      rfl

/-- **The answers of the chain at a word-array result**: at a leaf call whose result is an
    array of `n` words, every answer has an answer related by `ChainRA`, the array transported
    through the translation, the lowering and the widening. -/
theorem chainRA_arr {n : Nat} {e₁ : leafSig.Event} {e₄ : (nfCallSig jasminDialect).Event}
    (hr : e₁.ret = .arr n (.word 64)) (hC : ChainRE e₁ e₄) (a₁ : leafSig.Resp e₁) :
    ∃ a₄, ChainRA e₁ e₄ a₁ a₄ := by
  obtain ⟨n₁, as₁, r₁, xs₁⟩ := e₁
  dsimp only at hr
  subst hr
  obtain ⟨e₃, ⟨e₂, hE, hM⟩, hW⟩ := id hC
  obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
  obtain ⟨-, has2, hrs2, -⟩ := hE
  dsimp only at has2 hrs2
  subst hrs2
  subst has2
  subst hM
  subst hW
  refine ⟨a₁.map fun y => transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
    (transArgs catToJasmin.mapTy (fun x => ctTransTy x)
      (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))])),
    ?_⟩
  intro e₃' hA' _
  obtain ⟨e₂', hE', hM'⟩ := hA'
  obtain ⟨n₂', as₂', rs₂', xs₂'⟩ := e₂'
  obtain ⟨-, has2', hrs2', -⟩ := hE'
  dsimp only at has2' hrs2'
  subst hrs2'
  subst has2'
  subst hM'
  refine ⟨a₁.map fun y => transArgs catToJasmin.mapTy (fun x => ctTransTy x)
    (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))]),
    fun e₂'' hE'' _ => ?_, fun y hy => ?_⟩
  · obtain ⟨n₂'', as₂'', rs₂'', xs₂''⟩ := e₂''
    obtain ⟨-, has2'', hrs2'', -⟩ := hE''
    dsimp only at has2'' hrs2''
    subst hrs2''
    subst has2''
    refine ⟨a₁.map fun y => (HVector.cons y .nil :
      Ctxt.Valuation (d := catCryptDialect) [catTy (.arr n (.word 64))]), fun y hy => ?_,
      fun y hy => ?_⟩
    · refine ⟨y, ?_, fun _ => rfl⟩
      rw [hy]
      rfl
    · cases a₁ with
      | none => cases hy
      | some y₀ =>
        cases hy
        rfl
  · cases a₁ with
    | none => cases hy
    | some y₀ =>
      cases hy
      rfl

/-- **The answers of the translation and the lowering at a result of `linkResOk`**:
    `compRA_extMap_word` at a word, `compRA_extMap_arr` at a word array. -/
theorem compRA_extMap_res {e₁ : leafSig.Event} {e₃ : (nfCallSig jasminDialect).Event}
    (hr : linkResOk e₁.ret = true)
    (hC : CompRE ExtRE (MapRE catToJasmin fun x => ctTransTy x) e₁ e₃) (a₁ : leafSig.Resp e₁) :
    ∃ a₃, CompRA ExtRE (MapRE catToJasmin fun x => ctTransTy x) ExtRA
      (MapRA catToJasmin fun x => ctTransTy x) e₁ e₃ a₁ a₃ := by
  rcases linkResOk_iff.mp hr with h | ⟨n, h⟩
  · exact compRA_extMap_word h hC a₁
  · exact compRA_extMap_arr h hC a₁

/-- **The answers of the chain at a result of `linkResOk`**: `chainRA_word` at a word,
    `chainRA_arr` at a word array. -/
theorem chainRA_res {e₁ : leafSig.Event} {e₄ : (nfCallSig jasminDialect).Event}
    (hr : linkResOk e₁.ret = true) (hC : ChainRE e₁ e₄) (a₁ : leafSig.Resp e₁) :
    ∃ a₄, ChainRA e₁ e₄ a₁ a₄ := by
  rcases linkResOk_iff.mp hr with h | ⟨n, h⟩
  · exact chainRA_word h hC a₁
  · exact chainRA_arr h hC a₁

/-- The result type of a leaf call admitted by the left disjunct of `TypedSk` meets
    `linkResOk`, at linked functions whose results meet `linkResOk`. -/
theorem ret_of_typedSkK {m : HaxModule} (hres : ∀ l ∈ m.linked, linkResOk l.res = true)
    {e : leafSig.Event} (hk : keepL m e = true)
    (ht : ∀ l, m.linked.find? (·.name == e.name) = some l →
      e.argTys = l.params.map (·.2) ∧ e.ret = l.res) : linkResOk e.ret = true := by
  obtain ⟨l, hl, -, hf⟩ := linked_of_keepL hk
  rw [(ht l hf).2]
  exact hres l hl

/-- **The chain at the typed skip predicate at linked functions with a word or word-array
    result.** As `NFProgCallTreeModuleAns.chainSA_typed`, with no condition on the parameters of
    the linked functions. -/
theorem chainSA_typedK {m : HaxModule}
    (hlk : ∀ l ∈ m.linked, linkNameOk l.name = true)
    (hres : ∀ l ∈ m.linked, linkResOk l.res = true)
    (hin : ∀ l ∈ m.linked, innerHead l.name = false) (D : List ExtDecl)
    (tE : TreeCallEnv leafSig nfDialect)
    (htE : ∀ (f : String) (as rs : List NfTy) (a : Ctxt.Valuation (d := nfDialect) as),
      tE.call f as rs a = .ret none)
    (h₂ : ∀ e : (nfCallSig catCryptDialect).Event, (nfCallSig catCryptDialect).Resp e)
    (h₃ : ∀ e : (nfCallSig jasminDialect).Event, (nfCallSig jasminDialect).Resp e)
    (hh₂ : ∀ e₁ e₂, ExtRE e₁ e₂ → ExtEv e₁ → ExtRA e₁ e₂
      (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e₁) (h₂ e₂))
    (hh₃ : ∀ e₀ e₁ e₂, ExtRE e₀ e₁ → ExtEv e₀ →
      MapRE catToJasmin (fun x => ctTransTy x) e₁ e₂ →
      MapRA catToJasmin (fun x => ctTransTy x) e₁ e₂ (h₂ e₁) (h₃ e₂))
    (hinner : ∀ (f : String) (as rs : List JasminTy)
      (x : Ctxt.Valuation (d := jasminDialect) as), innerHead f = true →
        h₃ ⟨f, as, rs, x⟩ = (montEnv (fieldEnv CallEnv.empty)).call f as rs x)
    (hD : ∀ d ∈ D, linkResOk d.ret = true)
    {Γ : Ctxt nfDialect} {t : NfTy} {p0 : NFProg nfDialect Γ [t]}
    {p : NFProg jasminDialect (mapCtx (Γ.map catTy)) [mapTy (catTy t)]}
    (hp : (extChain D Γ t).run p0 = some p) :
    ChainSA (TypedSk m) tE p0 p := by
  have hbi : SubTable (m.linkTable CatCrypt.Crypto.Hax.hax64WExit) :=
    subTable_linkBi _ CatCrypt.Crypto.Hax.hax64WExit_subTable
      fun l hl => not_catName_of_linkNameOk (hlk l hl)
  refine chainSA_of_skip (Sk₃ := fun e a => innerHead e.name = true →
      a = (montEnv (fieldEnv CallEnv.empty)).call e.name e.argTys e.resTys e.args)
    hbi D tE htE ?_ ?_ (fun _ _ _ _ _ hi h => h hi) hD hp
  · intro e a hc ha
    rcases ha with ⟨hk, -⟩ | rfl
    · obtain ⟨l, hl, hn, -⟩ := linked_of_keepL hk
      exact absurd (hn ▸ hc) (not_catName_of_linkNameOk (hlk l hl))
    · rfl
  · intro e₀ e hC hX a₀ ha₀
    rcases ha₀ with ⟨hk, ht⟩ | rfl
    · obtain ⟨a, ha⟩ := compRA_extMap_res (ret_of_typedSkK hres hk ht) hC a₀
      refine ⟨a, fun hi => absurd hi ?_, ha⟩
      obtain ⟨l, hl, hn, -⟩ := linked_of_keepL hk
      obtain ⟨e₁, hE, hM⟩ := hC
      rw [hM]
      dsimp only
      rw [hE.1, ← hn, hin l hl]
      decide
    · exact ⟨h₃ e, fun hi => hinner e.name e.argTys e.resTys e.args hi,
        fun e₁ hE hM => ⟨h₂ e₁, hh₂ _ _ hE hX, hh₃ _ _ _ hE hX hM⟩⟩

/-- **The relation of the call trees of a module of linked kernels with array parameters and
    word or word-array results at the typing predicate, from the front.** `r3FA_of_frontK` at
    `Sk₁ := TypedSk m` and `Sk₀ := SkipAns TypedAns m`, with the chain discharged by
    `chainSA_typedK`; the statement of `NFProgCallTreeModuleAns.r3FA_typed` with `hparA` in place
    of `hpar` and without `hword` and `hev`. -/
theorem r3FA_typedK {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hn : narrowOk m σ = false) (hpt : pairTailOf m σ = none)
    (hcf : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t])
      (p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)]), haxToNF σ m = some q →
      (extChain (linkedDecls m CatCrypt.Crypto.Hax.hax64WExit) _ q.1).run q.2
        = some p → p.callFree = false)
    (tE : TreeCallEnv leafSig nfDialect)
    (htE : ∀ (f : String) (as rs : List NfTy) (a : Ctxt.Valuation (d := nfDialect) as),
      tE.call f as rs a = .ret none)
    (h₂ : ∀ e : (nfCallSig catCryptDialect).Event, (nfCallSig catCryptDialect).Resp e)
    (h₃ : ∀ e : (nfCallSig jasminDialect).Event, (nfCallSig jasminDialect).Resp e)
    (hh₂ : ∀ e₁ e₂, ExtRE e₁ e₂ → ExtEv e₁ → ExtRA e₁ e₂
      (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e₁) (h₂ e₂))
    (hh₃ : ∀ e₀ e₁ e₂, ExtRE e₀ e₁ → ExtEv e₀ →
      MapRE catToJasmin (fun x => ctTransTy x) e₁ e₂ →
      MapRA catToJasmin (fun x => ctTransTy x) e₁ e₂ (h₂ e₁) (h₃ e₂))
    (hinner : ∀ (f : String) (as rs : List JasminTy)
      (x : Ctxt.Valuation (d := jasminDialect) as), innerHead f = true →
        h₃ ⟨f, as, rs, x⟩ = (montEnv (fieldEnv CallEnv.empty)).call f as rs x)
    (hhC : ∀ e₁ e₂, ChainRE e₁ e₂ → ExtEv e₁ → ChainRA e₁ e₂
      (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e₁) (h₃ e₂))
    (hparA : ∀ l ∈ m.linked, (∀ p ∈ l.params, wordArrTy p.2 = true) ∧ linkResOk l.res = true)
    (hin : ∀ l ∈ m.linked, innerHead l.name = false)
    (hfront : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]),
      haxToNF σ m = some q → ∀ (sa : AState), σ.Regions sa → ∀ (env : Env), σ.EnvOf sa env →
      ∀ (fuelC fuel : Nat), ∃ (V : Ctxt.Valuation (entryCtx (abiEntry σ))) (tf : Nat),
        EntryVals env (abiEntry σ) V
        ∧ RuttSA (NFProgCallTreeOracle.SkipAns NFProgCallTreeOracle.TypedAns m) (FrontRET m)
          FrontRA (FrontRR q.1) srcFail
          (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel m.entry.erase env)
          (answerOut (keepL m) (leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)))
            (treeAt linkReader tE tf q.2 V)))
    (A : AnsPred) :
    ∃ (pc Q : List RInstr) (sym : Nat → String),
      decodeLprog bytes = some (pc ++ shiftProg pc.length Q) ∧
      ∀ (sa : AState), σ.Regions sa → ∀ env, σ.EnvOf (narrowEntry m σ sa) env →
        ∀ fuelC fuel,
          RuttFA (NFProgCallTreeOracle.SkipAns NFProgCallTreeOracle.TypedAns m) (contractREG m)
            (contractRACA A m) (resRel σ sa) srcFail
            (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel
              m.entry.erase env)
            (fun fuelT => targetTree aMachine pc sym (linkRead m) fuelT 0 sa) := by
  have hres : ∀ l ∈ m.linked, linkResOk l.res = true := fun l hl => (hparA l hl).2
  refine r3FA_of_frontK hc hnd hk hn hpt hcf tE (TypedSk m)
    (fun q p hq hp => chainSA_typedK (haxToNF_eq_some hq).2.2.1 hres hin _ tE htE h₂ h₃ hh₂ hh₃
      hinner (fun _ hd => linkResOk_of_mem_linkedDecls hd) hp)
    ?_ ?_ hparA hin _ ?_ hfront A
  · intro e₁ e₂ hC hX a₁ ha₁
    rcases ha₁ with ⟨hk, ht⟩ | rfl
    · exact chainRA_res (ret_of_typedSkK hres hk ht) hC a₁
    · exact ⟨h₃ e₂, hhC e₁ e₂ hC hX⟩
  · intro e _
    exact Or.inr rfl
  · intro e₀ e₁ hF a₀ ha₀
    obtain ⟨⟨hn₁, -, l, hl, hr⟩, ht⟩ := hF
    refine ⟨(a₀ : Option Value).bind (dec e₁.ret), Or.inl ⟨?_, ?_⟩, ?_⟩
    · exact List.any_eq_true.mpr ⟨l, List.mem_of_find?_eq_some hl, by
        rw [hn₁]
        exact (List.find?_eq_some_iff_append.mp hl).1⟩
    · intro l' hl'
      rw [hn₁, hl] at hl'
      obtain rfl := Option.some.inj hl'
      exact ⟨ht l hl, hr⟩
    · unfold NFProgCallTreeOracle.SkipAns at ha₀
      rw [hl] at ha₀
      change (a₀ : Option Value) = ((a₀ : Option Value).bind (dec e₁.ret)).map (enc e₁.ret)
      cases hv : (a₀ : Option Value) with
      | none => rfl
      | some v =>
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ha₀ v hv)
        rw [Option.bind_some, hr, hx, Option.map_some,
          ← CatCrypt.Crypto.Hax.ImpToNF.dec_sound _ _ _ hx]

end CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleKinds
