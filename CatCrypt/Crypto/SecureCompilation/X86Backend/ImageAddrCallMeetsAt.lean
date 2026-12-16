/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsImg
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets

/-!
# Halting runs of the image of a calling body at a base index

The theorems that turn the Reaches-form simulation `ByteSegR` of a compiled body into a halting
run (`haltsO_of_deadChecksS`, `haltsO_of_linkedChecksS`, `haltsO_of_contracts`) are restated at
the base index `pre.length` of an enclosing program `pre ++ shiftProg pre.length prog ++ post`.
The return word of a call is read only through the program counter of the call, so relocation of
the paths of `ByteSegR`, which contain no call, is relocation of the whole simulation; the calls
are answered by the oracle at the relocated targets.

## Main definitions

The module adds no definition; its statements are about `ByteSegR`,
`ImageAddrCallW.ByteSegW`, `Callee.HaltsO` and `RInstrSemantics.HaltsC`.

## Main results

* `haltsO_of_deadChecksS_at`, `haltsO_of_linkedChecksS_at`, `haltsO_of_contracts_at`: the
  halting runs of the image of a calling body of the wide class are runs of the relocated program
  from the index `pre.length + posOf ds`, under an oracle that answers the callees at the targets
  raised by `pre.length`.
* `haltsC_of_linkedChecksS_at`, `haltsC_of_contracts_at`: with the callees in a region of blocks
  without `call`, the runs through calls of the relocated linked program.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.LinkCompiled2BaseK

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport hiding regName
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun (stepA)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (evalInstrPMemFk)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut (RunChain SegTo Glue runChain_of_run)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (Steps Halted atPc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
  (RInstr Params ShapeOK Shape)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes (remoteSym)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (RelocShapeOK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter (calleeSavedToSave frameSize)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys isRetB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr frameP)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG
  (instrOKB condPrevB frameRsp isCondB LoadSafeAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
  (ACorrW widenS widenCell lvm_of_getW instrOKWB carryPrevB castPosB SafeWN WideSafeAt CellSafeAt
    NarrowInv CarryReq narrowIn narrowIn_zero narrowIn_succ narrowStep narrowInv_step classifyK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimWCond
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (frameIn bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkW
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec HaltsO)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)

open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW

open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsImg (ByteSegR byteSegR_of_linked)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink
  (shiftProg shiftProg_zero shiftProg_append shiftProg_shiftProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind CallAt)

/-- **`ImageAddrCallW.haltsO_of_deadChecksS` at a base index.** The hypotheses of
    `haltsO_of_deadChecksS` with the byte simulation given by paths (`ByteSegR`) of `prog`, and the
    oracle answering the callee of `f` at `pre.length + tgt f`. A halting run of the image is
    matched by a run of `pre ++ shiftProg pre.length prog ++ post` from `pre.length + pos` of the
    position of the address state. -/
theorem haltsO_of_deadChecksS_at {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    (hcarry : ∀ k, k < body.length → carryPrevB body k = true)
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X f) (c f))
    {prog : List RInstr} {pos : Nat → Nat} {tgt : String → Nat}
    {FinA : LstateA → AState → Prop}
    (hbytes : ByteSegR frame rsp body prog pos tgt FinA) (pre post : List RInstr)
    {O : Nat → AState → AState → Prop}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', X f s tr s' → O (pre.length + tgt f) s s')
    {D : DeadTab} (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body)))
    {Fin : LstateMF → AState → Prop}
    (hfin : ∀ t sa zf sA, ImgRel frame slotArr base body t sa zf → FinA sa sA → Fin t sA)
    (hFin : ∀ t t' sA, AgreeOffF (D.dead t.prog.base.reg.lpc) t t' → Fin t' sA → Fin t sA)
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X f) (c f) (D.dead p) (D.dead (p + 1)) u v)
    (n : Nat) {s t : LstateMF}
    (hrun : (I.withProcs T).lsemFuelMemF
      (singletonProgM fn (callImg slotArr site body)) n s = some t)
    {sa : LstateA} {sA : AState} (hfn : s.prog.lfn = fn) (hlen : sa.reg.lpc < body.length)
    (hL : liveW D slotArr body sa.reg.lpc = false)
    (hI0 : ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa) (hA : ACorr rsp sA sa) :
    ∃ sA', HaltsO aMachine O (pre ++ shiftProg pre.length prog ++ post)
      (pre.length + pos sa.reg.lpc) sA sA' ∧ Fin t sA' :=
  haltsO_of_deadChecksS hsep hphys hgate hsites hcarry hX hCall hbits hflags hcond hI hD
    ((hbytes.relocate pre post).toW O) hfin hFin hStep n hrun hfn hlen hL hI0 hA

/-- **`ImageAddrCallW.haltsO_of_linkedChecksS` at a base index.** The hypotheses of
    `haltsO_of_linkedChecksS`, with the oracle answering the callee of `f` at `pre.length + K f`.
    A halting run of the image is matched by a run of `pre ++ shiftProg pre.length prog ++ post`
    from `pre.length + posOf ds` of the position of the address state. -/
theorem haltsO_of_linkedChecksS_at {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X f) (c f))
    {G : Nat} {ds : List X86Backend.PhysAbiShape.DShape} (hcls : printedAddrCWB G body = true)
    (hshapes : X86Backend.DecodeGen.shapesOf (Params.ofBody body) body = some ds)
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    (symBase : String → Option Int) {prog : List RInstr}
    (tgtI : X86Backend.LprogBytesDecode.Item → Option (Nat × Nat))
    (K : String → Nat)
    (hK : ∀ it f j t, it.target = none → it.sym = some f → tgtI it = some (j, t) → j = K f)
    (hP : X86Backend.LprogBytesLinkReloc.expectedRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds) tgtI
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = some prog)
    (pre post : List RInstr) {O : Nat → AState → AState → Prop}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', X f s tr s' → O (pre.length + K f) s s')
    {D : DeadTab} (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body)))
    {Fin : LstateMF → AState → Prop}
    (hfin : ∀ t sa zf sA, ImgRel frame slotArr base body t sa zf →
      X86Backend.LprogBytesLinkReloc.FinLea rsp (Params.ofBody body).frame sa sA → Fin t sA)
    (hFin : ∀ t t' sA, AgreeOffF (D.dead t.prog.base.reg.lpc) t t' → Fin t' sA → Fin t sA)
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X f) (c f) (D.dead p) (D.dead (p + 1)) u v)
    (n : Nat) {s t : LstateMF}
    (hrun : (I.withProcs T).lsemFuelMemF
      (singletonProgM fn (callImg slotArr site body)) n s = some t)
    {sa : LstateA} {sA : AState} (hfn : s.prog.lfn = fn) (hlen : sa.reg.lpc < body.length)
    (hL : liveW D slotArr body sa.reg.lpc = false)
    (hI0 : ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa) (hA : ACorr rsp sA sa) :
    ∃ sA', HaltsO aMachine O (pre ++ shiftProg pre.length prog ++ post)
      (pre.length + X86Backend.DecodePrintedCFG.posOf ds sa.reg.lpc) sA sA' ∧ Fin t sA' := by
  have hCF := callFacts_of_printedAddrCWB hcls hshapes
  exact haltsO_of_deadChecksS_at hsep hphys hgate hsites hCF.carry hX
    (byteSegR_of_linked hCF
      (X86Backend.LprogBytesLinkReloc.linkedProg_of_itemsMapL symBase hCF.toLinkFacts tgtI K hK
        prog hP) rsp hfr) pre post hCall hbits hflags hcond hI hD hfin hFin hStep n hrun hfn hlen
    hL hI0 hA

/-- **`ImageAddrCallMeets.haltsO_of_contracts` at a base index.** The hypotheses of
    `haltsO_of_contracts`, with the oracle answering the callee of `f` at `pre.length + K f`.
    A halting run of the image is matched by a run of `pre ++ shiftProg pre.length prog ++ post`
    from `pre.length + posOf ds` of the position of the address state. -/
theorem haltsO_of_contracts_at {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {kind : String → CalleeKind} {X : String → CalleeRun}
    (hXk : ∀ f, CalledIn body f → (kind f).Spec (X f)) {G : Nat}
    (hS : CallerSep frame slotArr base rsp G) {site : Nat → String × List String}
    (hOk : ∀ f, CalledIn body f → (kind f).Ok frame slotArr base rsp body site f G)
    {ds : List X86Backend.PhysAbiShape.DShape} (hcls : printedAddrCWB G body = true)
    (hshapes : X86Backend.DecodeGen.shapesOf (Params.ofBody body) body = some ds)
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    (symBase : String → Option Int) {prog : List RInstr}
    (tgtI : X86Backend.LprogBytesDecode.Item → Option (Nat × Nat)) (K : String → Nat)
    (hK : ∀ it f j t, it.target = none → it.sym = some f → tgtI it = some (j, t) → j = K f)
    (hP : X86Backend.LprogBytesLinkReloc.expectedRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds) tgtI
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = some prog)
    (pre post : List RInstr) {O : Nat → AState → AState → Prop}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', X f s tr s' → O (pre.length + K f) s s')
    {D : DeadTab} (hbits : bitsDeadB frame D body = true)
    (hdead : callDeadSymB (fun f => (kind f).sig) (fun f => (kind f).isOut) site D.dead body
      = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {pr : Nat → LprogIsa.ProcSummary}
    (hsit : SitesOf T (callImg slotArr site body) pr site)
    (hpr : ∀ p f, CallAt body f p → pr p = (kind f).summary)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body)))
    {Fin : LstateMF → AState → Prop}
    (hfin : ∀ t sa zf sA, ImgRel frame slotArr base body t sa zf →
      X86Backend.LprogBytesLinkReloc.FinLea rsp (Params.ofBody body).frame sa sA → Fin t sA)
    (hFin : ∀ t t' sA, AgreeOffF (D.dead t.prog.base.reg.lpc) t t' → Fin t' sA → Fin t sA)
    (k : Nat) {s t : LstateMF}
    (hrun : (I.withProcs T).lsemFuelMemF
      (singletonProgM fn (callImg slotArr site body)) k s = some t)
    {sa : LstateA} {sA : AState} (hfn : s.prog.lfn = fn) (hlen : sa.reg.lpc < body.length)
    (hL0 : liveW D slotArr body sa.reg.lpc = false)
    (hI0 : ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa) (hA0 : ACorr rsp sA sa) :
    ∃ sA', HaltsO aMachine O (pre ++ shiftProg pre.length prog ++ post)
      (pre.length + X86Backend.DecodePrintedCFG.posOf ds sa.reg.lpc) sA sA' ∧ Fin t sA' :=
  haltsO_of_linkedChecksS_at hsep hphys hgate hsites (c := fun f => (kind f).sig)
    (fun f hf => CalleeKind.calleeSpec_of_spec (hXk f hf)) hcls hshapes hfr symBase tgtI K hK hP
    pre post hCall hbits hflags hcond hI hD hfin hFin
    (fun p _ _ hg hpc bi ra f l hb hbi =>
      CalleeKind.siteStep hsep hphys (hXk f ⟨p, bi, ra, l, hb, hbi⟩) hS
        (hOk f ⟨p, bi, ra, l, hb, hbi⟩) ⟨bi, ra, l, hb, hbi⟩
        (callDeadSymB_spec hdead hb hbi).1 (callDeadSymB_spec hdead hb hbi).2 hsit
        (hpr p f ⟨bi, ra, l, hb, hbi⟩) hpc hg)
    k hrun hfn hlen hL0 hI0 hA0

/-- At the empty prefix and suffix, `haltsO_of_linkedChecksS_at` is
    `ImageAddrCallW.haltsO_of_linkedChecksS`. -/
example {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X f) (c f))
    {G : Nat} {ds : List X86Backend.PhysAbiShape.DShape} (hcls : printedAddrCWB G body = true)
    (hshapes : X86Backend.DecodeGen.shapesOf (Params.ofBody body) body = some ds)
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    (symBase : String → Option Int) {prog : List RInstr}
    (tgtI : X86Backend.LprogBytesDecode.Item → Option (Nat × Nat))
    (K : String → Nat)
    (hK : ∀ it f j t, it.target = none → it.sym = some f → tgtI it = some (j, t) → j = K f)
    (hP : X86Backend.LprogBytesLinkReloc.expectedRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds) tgtI
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = some prog)
    {O : Nat → AState → AState → Prop}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', X f s tr s' → O (K f) s s')
    {D : DeadTab} (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body)))
    {Fin : LstateMF → AState → Prop}
    (hfin : ∀ t sa zf sA, ImgRel frame slotArr base body t sa zf →
      X86Backend.LprogBytesLinkReloc.FinLea rsp (Params.ofBody body).frame sa sA → Fin t sA)
    (hFin : ∀ t t' sA, AgreeOffF (D.dead t.prog.base.reg.lpc) t t' → Fin t' sA → Fin t sA)
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X f) (c f) (D.dead p) (D.dead (p + 1)) u v)
    (n : Nat) {s t : LstateMF}
    (hrun : (I.withProcs T).lsemFuelMemF
      (singletonProgM fn (callImg slotArr site body)) n s = some t)
    {sa : LstateA} {sA : AState} (hfn : s.prog.lfn = fn) (hlen : sa.reg.lpc < body.length)
    (hL : liveW D slotArr body sa.reg.lpc = false)
    (hI0 : ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa) (hA : ACorr rsp sA sa) :
    ∃ sA', HaltsO aMachine O prog (X86Backend.DecodePrintedCFG.posOf ds sa.reg.lpc) sA sA'
      ∧ Fin t sA' := by
  have h := haltsO_of_linkedChecksS_at hsep hphys hgate hsites hX hcls hshapes hfr symBase tgtI K
    hK hP [] [] (by simpa using hCall) hbits hflags hcond hI hD hfin hFin hStep n hrun hfn hlen hL
    hI0 hA
  simpa [shiftProg_zero] using h

/-- **`ImageAddrCallW.haltsC_of_linkedChecksS` at a base index.** The hypotheses of
    `haltsC_of_linkedChecksS`, with the region entry indices `j`. The linked bytes decode to
    `prog ++ shiftProg prog.length Q`, and a halting run of the image is matched by a run through
    calls of that program relocated into `pre ++ _ ++ post`, from `pre.length + posOf ds` of the
    position of the address state. The callee blocks of the region have no `call`, so their runs
    at index `0` are runs at their relocated entries. -/
theorem haltsC_of_linkedChecksS_at {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    (r : CatCrypt.Crypto.SecureCompilation.CT.DoitRegime) {fs : List String}
    {cb : List (BitVec 8)} {o j : String → Nat} {q : String → List RInstr} {Q : List RInstr}
    (hR : X86Backend.LprogBytesLinkReloc.RegionBlocks cb fs o j q Q) {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X86Backend.Callee.runOf r (q f)) (c f))
    (hfs : bodyCallSymsB (fun g => decide (g ∈ fs)) body = true)
    {G : Nat} {ds : List X86Backend.PhysAbiShape.DShape} (hcls : printedAddrCWB G body = true)
    (hshapes : X86Backend.DecodeGen.shapesOf (Params.ofBody body) body = some ds)
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    (symBase : String → Option Int) {prog : List RInstr}
    (hbr : X86Backend.LprogBytesLinkReloc.branchOKRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
      (X86Backend.LprogBytesLinkReloc.symTgt (X86Backend.LprogBytesLinkReloc.regionTgt fs
        (X86Backend.LprogBytesDecode.decCount
          (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds))
        (X86Backend.LprogBytes.encodeLfundefBytesReloc symBase body).length o j)) 0
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = true)
    (hP : X86Backend.LprogBytesLinkReloc.expectedRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
      (X86Backend.LprogBytesLinkReloc.symTgt (X86Backend.LprogBytesLinkReloc.regionTgt fs
        (X86Backend.LprogBytesDecode.decCount
          (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds))
        (X86Backend.LprogBytes.encodeLfundefBytesReloc symBase body).length o j))
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = some prog)
    {D : DeadTab} (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body)))
    {Fin : LstateMF → AState → Prop}
    (hfin : ∀ t sa zf sA, ImgRel frame slotArr base body t sa zf →
      X86Backend.LprogBytesLinkReloc.FinLea rsp (Params.ofBody body).frame sa sA → Fin t sA)
    (hFin : ∀ t t' sA, AgreeOffF (D.dead t.prog.base.reg.lpc) t t' → Fin t' sA → Fin t sA)
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X86Backend.Callee.runOf r (q f)) (c f) (D.dead p)
        (D.dead (p + 1)) u v)
    (pre post : List RInstr) (n : Nat) {s t : LstateMF}
    (hrun : (I.withProcs T).lsemFuelMemF
      (singletonProgM fn (callImg slotArr site body)) n s = some t)
    {sa : LstateA} {sA : AState} (hfn : s.prog.lfn = fn) (hlen : sa.reg.lpc < body.length)
    (hL : liveW D slotArr body sa.reg.lpc = false)
    (hI0 : ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa) (hA : ACorr rsp sA sa) :
    X86Backend.LprogBytesDecode.decodeLprog
        (X86Backend.LprogBytes.encodeLfundefBytesReloc symBase body ++ cb)
        = some (prog ++ shiftProg prog.length Q)
      ∧ ∃ sA', HaltsC aMachine (pre ++ shiftProg pre.length (prog ++ shiftProg prog.length Q)
          ++ post) (pre.length + X86Backend.DecodePrintedCFG.posOf ds sa.reg.lpc) sA sA'
        ∧ Fin t sA' := by
  have hCF := callFacts_of_printedAddrCWB hcls hshapes
  obtain ⟨hsaves, hF0, hFr⟩ := printedAddrCWB_reloc hcls
  obtain ⟨hdec, hLk⟩ := X86Backend.LprogBytesLinkReloc.linkedProg_of_bytesSymL symBase
    hCF.toLinkFacts cb fs o j Q prog hsaves hF0 hFr hR.decode hbr hP
  have hmem : ∀ f, CalledIn body f → f ∈ fs := by
    rintro f ⟨p, bi, ra, l, hb, hbi⟩
    have hp := lt_of_call_imgGateCBW hgate p bi ra _ hb hbi
    simpa using bodyCallSymsB_spec hfs hb (by omega) hbi
  obtain ⟨sA', hrun', hfin'⟩ := haltsO_of_deadChecksS_at hsep hphys hgate hsites hCF.carry hX
    (byteSegR_of_linked hCF hLk rsp hfr) pre (shiftProg (pre.length + prog.length) Q ++ post)
    (O := X86Backend.Callee.oracleOf fs (fun f => pre.length + (prog.length + j f))
      (fun f => X86Backend.Callee.runOf r (q f)))
    (fun f hf _ tr _ h => ⟨f, hmem f hf, rfl, tr, h⟩) hbits hflags hcond hI hD hfin hFin hStep n
    hrun hfn hlen hL hI0 hA
  have e : pre ++ shiftProg pre.length (prog ++ shiftProg prog.length Q) ++ post
      = pre ++ shiftProg pre.length prog ++ (shiftProg (pre.length + prog.length) Q ++ post) := by
    simp [shiftProg_append, shiftProg_shiftProg]
  refine ⟨hdec, sA', X86Backend.Callee.haltsC_linked_of_haltsO_blocks aMachine pre
    (prog ++ shiftProg prog.length Q) post (fun t s sc ho => ?_) (by rw [e]; exact hrun'), hfin'⟩
  obtain ⟨f, hf, rfl, tr, hrunf⟩ := ho
  obtain ⟨A, B, hQ, hA⟩ := hR.block f hf
  refine ⟨prog ++ shiftProg prog.length A, q f, shiftProg prog.length B, ?_, ?_,
    hR.callFree f hf, X86Backend.DecodedCT.RunL.halts hrunf⟩
  · rw [hQ]
    simp [shiftProg_append, shiftProg_shiftProg]
  · simp only [List.length_append, X86Backend.LprogBytesLink.shiftProg_length]
    omega

/-- **`ImageAddrCallMeets.haltsC_of_contracts` at a base index.** The hypotheses of
    `haltsC_of_contracts`, with the region entry indices `j`. The linked bytes decode to
    `prog ++ shiftProg prog.length Q`, and a halting run of the image is matched by a run through
    calls of that program relocated into `pre ++ _ ++ post`, from `pre.length + posOf ds` of the
    position of the address state. -/
theorem haltsC_of_contracts_at {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    (r : CatCrypt.Crypto.SecureCompilation.CT.DoitRegime) {fs : List String}
    {cb : List (BitVec 8)} {o j : String → Nat} {q : String → List RInstr} {Q : List RInstr}
    (hR : X86Backend.LprogBytesLinkReloc.RegionBlocks cb fs o j q Q) {kind : String → CalleeKind}
    (hXk : ∀ f, CalledIn body f → (kind f).Spec (X86Backend.Callee.runOf r (q f)))
    (hfs : bodyCallSymsB (fun g => decide (g ∈ fs)) body = true) {G : Nat}
    (hS : CallerSep frame slotArr base rsp G) {site : Nat → String × List String}
    (hOk : ∀ f, CalledIn body f → (kind f).Ok frame slotArr base rsp body site f G)
    {ds : List X86Backend.PhysAbiShape.DShape} (hcls : printedAddrCWB G body = true)
    (hshapes : X86Backend.DecodeGen.shapesOf (Params.ofBody body) body = some ds)
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    (symBase : String → Option Int) {prog : List RInstr}
    (hbr : X86Backend.LprogBytesLinkReloc.branchOKRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
      (X86Backend.LprogBytesLinkReloc.symTgt (X86Backend.LprogBytesLinkReloc.regionTgt fs
        (X86Backend.LprogBytesDecode.decCount
          (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds))
        (X86Backend.LprogBytes.encodeLfundefBytesReloc symBase body).length o j)) 0
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = true)
    (hP : X86Backend.LprogBytesLinkReloc.expectedRelocMap
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
      (X86Backend.LprogBytesLinkReloc.symTgt (X86Backend.LprogBytesLinkReloc.regionTgt fs
        (X86Backend.LprogBytesDecode.decCount
          (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds))
        (X86Backend.LprogBytes.encodeLfundefBytesReloc symBase body).length o j))
      (X86Backend.LprogBytesLinkReloc.fundefItemsRelocL symBase (Params.ofBody body) body ds)
        = some prog)
    {D : DeadTab} (hbits : bitsDeadB frame D body = true)
    (hdead : callDeadSymB (fun f => (kind f).sig) (fun f => (kind f).isOut) site D.dead body
      = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {pr : Nat → LprogIsa.ProcSummary}
    (hsit : SitesOf T (callImg slotArr site body) pr site)
    (hpr : ∀ p f, CallAt body f p → pr p = (kind f).summary)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body)))
    {Fin : LstateMF → AState → Prop}
    (hfin : ∀ t sa zf sA, ImgRel frame slotArr base body t sa zf →
      X86Backend.LprogBytesLinkReloc.FinLea rsp (Params.ofBody body).frame sa sA → Fin t sA)
    (hFin : ∀ t t' sA, AgreeOffF (D.dead t.prog.base.reg.lpc) t t' → Fin t' sA → Fin t sA)
    (pre post : List RInstr) (k : Nat) {s t : LstateMF}
    (hrun : (I.withProcs T).lsemFuelMemF
      (singletonProgM fn (callImg slotArr site body)) k s = some t)
    {sa : LstateA} {sA : AState} (hfn : s.prog.lfn = fn) (hlen : sa.reg.lpc < body.length)
    (hL0 : liveW D slotArr body sa.reg.lpc = false)
    (hI0 : ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa) (hA0 : ACorr rsp sA sa) :
    X86Backend.LprogBytesDecode.decodeLprog
        (X86Backend.LprogBytes.encodeLfundefBytesReloc symBase body ++ cb)
        = some (prog ++ shiftProg prog.length Q)
      ∧ ∃ sA', HaltsC aMachine (pre ++ shiftProg pre.length (prog ++ shiftProg prog.length Q)
          ++ post) (pre.length + X86Backend.DecodePrintedCFG.posOf ds sa.reg.lpc) sA sA'
        ∧ Fin t sA' :=
  haltsC_of_linkedChecksS_at hsep hphys hgate hsites r hR (c := fun f => (kind f).sig)
    (fun f hf => CalleeKind.calleeSpec_of_spec (hXk f hf)) hfs hcls hshapes hfr symBase hbr hP
    hbits hflags hcond hI hD hfin hFin
    (fun p _ _ hg hpc bi ra f l hb hbi =>
      CalleeKind.siteStep hsep hphys (hXk f ⟨p, bi, ra, l, hb, hbi⟩) hS
        (hOk f ⟨p, bi, ra, l, hb, hbi⟩) ⟨bi, ra, l, hb, hbi⟩
        (callDeadSymB_spec hdead hb hbi).1 (callDeadSymB_spec hdead hb hbi).2 hsit
        (hpr p f ⟨bi, ra, l, hb, hbi⟩) hpc hg)
    pre post k hrun hfn hlen hL0 hI0 hA0

end CatCrypt.Crypto.SecureCompilation.LinkCompiled2BaseK
