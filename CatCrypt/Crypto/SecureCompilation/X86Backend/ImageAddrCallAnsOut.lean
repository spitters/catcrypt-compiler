/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallAns
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets

/-!
# The call step of an out kernel at the answer read from the return state

The step of a call site of a linked function with an out layout
(`LinkedFnCallee.OutLayout`) at the interface `LinkedFn.frameSig` of the frame contract and
the result reader of `ImageAddrCallAns.SiteStepR` that reads the `n` words of the return
state of the callee at the entry value of the pointer register, as an array result. No summary,
no postcondition and no meaning of the linked function enter.

## Main results

* `footBelowOut_frameSig`: the footprint of the interface of the frame contract of an out
  layout is a footprint of `ImageAddrCallOut.FootBelowOut`.
* `call_reestablishes_out_read`: a call that writes an array re-establishes the relaxed relation
  at the words the callee left at the pointer, from `CalleeSpec`, `CallerSep` and
  `FootBelowOut`.
* `siteStepAt_frame_out`: the step of the call site at one position.
* `siteStepR_outC`: the step at the hypotheses of the kind
  `ImageAddrCallMeets.CalleeKind.outC`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallAnsOut

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.SepLogic
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr retOps)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted
  (gpOk gpFacts phys evalInstrA_leaFrame)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr read64_eq_of_agree)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe
  (entryOf entryOf_regs outOf memAfter retOps_eq CallOut)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallAns (ResStepR SiteStepR)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallOut
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnCallee (ParamAt OutLayout)
open CatCrypt.Crypto.SecureCompilation.Haxc (ArgKind)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState InRange8 read64)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.CT (CTLeak)
open CatCrypt.Crypto.Hax (LinkedFn)
open Footprinted SAssert

/-- **The footprint of the interface of the frame contract of an out result** is among the
    `frame` bytes below the entry stack register and the `n` words at the pointer of the
    destination. -/
theorem footBelowOut_frameSig {l : LinkedFn} {ins : List (String × ArgKind)} {po : String}
    {n : Nat} (hL : OutLayout l ins po n) (args : List String) (res : Option String) :
    FootBelowOut (l.frameSig args res) l.frame po n := by
  rintro s x ⟨a, ha, hx | hx⟩
  · obtain ⟨-, hsp, -⟩ := holds_entryAt ha
    rw [hsp]
    exact Or.inl hx
  · obtain ⟨hregs, -⟩ := holds_entryAt ha
    rw [hL.result] at hx
    obtain ⟨w, ⟨k, hk, rfl⟩, hw⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨y, hy, hyx⟩ := hw
    cases hyx
    refine Or.inr ⟨k, hk, ?_⟩
    have he : s.regs (phys po) = a.rv (phys po) := hregs _ (phys_mem_abiRegs_of_outLayout hL)
    rw [he]
    exact hy

/-- **A call that writes an array re-establishes the relaxed relation at the words read from
    the return state.** Let `ImgRel` and `ACorr` hold at a call instruction of a body of the
    class `physImgB`, the callee meet an interface without a result register, the caller be
    separated (`CallerSep`) for a callee whose footprint is among the `G` bytes below its entry
    stack register and the `n` words at the pointer of `po`, the pointer name hold the base of
    the array `A` of a frame slot, and the entry state satisfy the precondition. Then for
    every run of the callee there is an address state at the next position that corresponds
    to the byte state after the return and is related, up to the names `exemptC c` and the
    flags, to the image state with, in the carrier of `A`, the `n` words of the return state
    at the entry value of the pointer register. -/
theorem call_reestablishes_out_read {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    {X : CalleeRun} {c : CalleeSig} (hX : CalleeSpec X c) {po : String} {n : Nat}
    (hpog : gpOk po = true) (hres : c.res = none) {G : Nat}
    (hS : CallerSep frame slotArr base rsp G) (hF : FootBelowOut c G po n) {s : LstateMF}
    {sa : LstateA} {zf : Bool} (hrel : ImgRel frame slotArr base body s sa zf) {sA : AState}
    (hc : ACorr rsp sA sa) {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi)
    {ra : Option String} {tgt : String × LLabel} (hbi : bi.li_i = .Lcall ra tgt)
    {q A : String} (hq : slotArr q = some (A, n)) (hptr : sa.reg.getW po 64 = some (base A))
    (ret : Nat) (hpre : c.pre (entryOf ret sA)) {t : List CTLeak} {sc : AState}
    (hrun : X (entryOf ret sA) t sc) :
    ∃ sa', sa'.reg.lpc = sa.reg.lpc + 1 ∧ ACorr rsp (retOps.foldl aMachine.exec sc) sa'
      ∧ ImgRelF frame slotArr base body (exemptC c)
          (LprogIsa.retArr A
            (fun j : Fin n => read64 sc.mem (cellAt ((entryOf ret sA).regs (phys po)) j.val))
            s) sa' := by
  have hpo : sA.regs (phys po) = base A :=
    Option.some.inj ((hc.regs po hpog).symm.trans hptr)
  obtain ⟨hsp, -, hk, hm, -⟩ := call_return hX ret sA hpre hrun
  have hmR : (retOps.foldl aMachine.exec sc).mem = sc.mem := by
    rw [retOps_eq, (evalInstrA_leaFrame sc 8).2]
  have hwr : ∀ j (hj : j < n),
      read64 (retOps.foldl aMachine.exec sc).mem (cellAt (base A) j)
        = read64 sc.mem (cellAt ((entryOf ret sA).regs (phys po)) j) := by
    intro j hj
    rw [hmR, entryOf_regs, ite_eq_right (gpFacts hpog).physNe, hpo]
  have hfoot := footClearExcept_of_callerSep hsep hS hF hpog hc.sp hq hpo ret
  have hmem : ∀ x, ¬ (c.foot (entryOf ret sA) x ∨ InRange8 (ImageCallProbe.retWord sA) x) →
      memAfter rsp sa.mem (retOps.foldl aMachine.exec sc).mem x = sa.mem x := by
    intro x hx
    unfold memAfter
    split_ifs with hred
    · rfl
    · rw [hm x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))]
      exact (hc.mem x hred).symm
  have harr : ∀ j (hj : j < n),
      read64 (memAfter rsp sa.mem (retOps.foldl aMachine.exec sc).mem) (cellAt (base A) j)
        = (fun j : Fin n => read64 sc.mem (cellAt ((entryOf ret sA).regs (phys po)) j.val))
            ⟨j, hj⟩ := by
    intro j hj
    rw [read64_eq_of_agree (m' := (retOps.foldl aMachine.exec sc).mem)
      (fun x hx => by simp [memAfter, hx]) (hsep.red q A n j hq hj)]
    exact hwr j hj
  let ω : CallOut := ⟨fun _ => 0, false, false, false⟩
  exact ⟨_, rfl, acorr_callC c ω hc hsp fun r hg hcl => hk _ (gpFacts hg).physNe hcl,
    _, _, agreeOffF_retArr c (outOf _ ω) s A _ hres,
    imgRel_callC_out hsep hphys c (outOf _ ω) hrel hb hbi
      (fun q a ha hf x hx => hmem x (hfoot.1 q a ha hf x hx)) hq
      (fun q A' n' j hq' hA' hj x hx => hmem x (hfoot.2 q A' n' j hq' hA' hj x hx)) harr⟩

/-- **The step of the call site at position `p` of a linked function with an out layout, at
    the interface of the frame contract.** Let the run relation `X` meet the interface
    `LinkedFn.frameSig` of `l`, the caller be separated (`CallerSep`) at the frame size of `l`,
    the operands of `site p` pass the parameters `ins` at every image state at position `p`,
    the destination parameter passing the destination of the site, and the destination array
    differ from every array an array parameter of another register passes. Then the step of
    the site at `p` holds at the reader of the `n` words of the return state at the entry
    value of the pointer register, at every names `E` and `E'` such that `E'` contains `E` and
    the names exempt at the interface. No summary and no meaning of `l` enter. -/
theorem siteStepAt_frame_out {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    {X : CalleeRun} {l : LinkedFn} {ins : List (String × ArgKind)} {po : String} {n : Nat}
    (hX : CalleeSpec X (l.frameSig (ins.map (·.1)) none)) (hL : OutLayout l ins po n)
    (hnd : (l.layout.args.map (·.reg)).Nodup) (hfb : l.frame + 8 ≤ 2 ^ 64)
    (hS : CallerSep frame slotArr base rsp l.frame) {site : Nat → String × List String}
    {p : Nat} (hA : ((po, ArgKind.words n), (site p).1) ∈ ins.zip (site p).2)
    (hpar : ∀ s sa zf sA, ImgRel frame slotArr base body s sa zf → ACorr rsp sA sa →
      sa.reg.lpc = p → List.Forall₂ (ParamAt slotArr base sa) ins (site p).2)
    (hdst : ∀ r n, l.layout.result = .words r n → ∀ q x, (q, x) ∈ ins.zip (site p).2 →
      q.2 ≠ .scalar → phys q.1 ≠ r → ∀ q' x', (q', x') ∈ ins.zip (site p).2 →
        phys q'.1 = r → x ≠ x')
    {E E' : List String}
    (hsub : ∀ r ∈ E ++ exemptC (l.frameSig (ins.map (·.1)) none), r ∈ E')
    {u : LstateMF} (hpc : u.prog.base.reg.lpc = p) :
    SiteStepR frame slotArr base rsp body X (l.frameSig (ins.map (·.1)) none)
      (fun se sc => .arr fun j : Fin n => read64 sc.mem (cellAt (se.regs (phys po)) j.val))
      E E' (site p).1 u := by
  refine ⟨fun u' hag => ?_, fun _ _ => hsub⟩
  intro sa zf sA hrel hc hcall ret
  have hsp : sa.reg.lpc = p := hrel.pc.trans (hag.pc.symm.trans hpc)
  obtain ⟨bi, ra, t, hb, hbi⟩ := hcall
  have hP := hpar u' sa zf sA hrel hc hsp
  have hent := entryAt_at_call hsep hL.args hnd hfb hS hc hP hdst ret
  have hpre : (l.frameSig (ins.map (·.1)) none).pre (entryOf ret sA) := ⟨_, hent⟩
  obtain ⟨⟨qA, hqA⟩, hptr⟩ := ((List.forall₂_iff_zip.1 hP).2 hA).2
  exact ⟨hpre, fun t' sc hrun =>
    call_reestablishes_out_read hsep hphys hX hL.po_gp rfl hS (footBelowOut_frameSig hL _ _)
      hrel hc hb hbi hqA hptr ret hpre hrun⟩

/-- **The step of a call site of the symbol `f` at the kind `CalleeKind.outC`, at the interface
    of the frame contract.** Under the hypotheses of the calls of `f` at the kind
    `CalleeKind.outC l ins po n`, for a run relation that meets the interface
    `LinkedFn.frameSig` of `l` and a caller separated at the frame bound `G`, the step of the
    site at a call position `p` of `f` holds at the reader of the `n` words of the return state
    at the entry value of the pointer register. -/
theorem siteStepR_outC {frame : String → Option (BitVec 64)}
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {body : Lcmd} (hsep : ImgSep frame slotArr base rsp) (hphys : physImgB slotArr body = true)
    {X : CalleeRun} {l : LinkedFn} {ins : List (String × ArgKind)} {po : String} {n : Nat}
    (hX : CalleeSpec X (l.frameSig (ins.map (·.1)) none)) {G : Nat}
    (hS : CallerSep frame slotArr base rsp G) {site : Nat → String × List String} {f : String}
    (hk : (CalleeKind.outC l ins po n).Ok frame slotArr base rsp body site f G) {p : Nat}
    (hcall : CallAt body f p) {E E' : List String}
    (hsub : ∀ r ∈ E ++ exemptC (l.frameSig (ins.map (·.1)) none), r ∈ E')
    {u : LstateMF} (hpc : u.prog.base.reg.lpc = p) :
    SiteStepR frame slotArr base rsp body X (l.frameSig (ins.map (·.1)) none)
      (fun se sc => .arr fun j : Fin n => read64 sc.mem (cellAt (se.regs (phys po)) j.val))
      E E' (site p).1 u := by
  obtain ⟨hL, hnd, hfb, hle, -, hA, hpar, hdst⟩ := hk
  exact siteStepAt_frame_out hsep hphys hX hL hnd hfb (hS.mono hle) (hA p hcall)
    (fun s sa zf sA hrel hc hp => by
      subst hp
      exact hpar s sa zf sA hrel hc hcall)
    (hdst p hcall) hsub hpc

end CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallAnsOut
