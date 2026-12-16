/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep

/-!
# The registers a calling body never writes, through linked calls

A halting run through calls of the bytes of the compiler on a program with calls of linked
kernels keeps every general-purpose register that no step of the calling body writes and that
no callee clobbers.

The address machine of the body holds such a name at its entry value, a 64-bit cell, along the
steps of a segment (`SepLogic.Addr.stepA_writesIn`). At a 64-bit cell the correspondence
`ACorrW` pins the machine register, so the machine register is kept along the segment. A
linked call keeps every register outside the clobber set of the interface of its callee
(`CalleeSpec.keep`), and the call and return steps change only the stack register. The
closing return relates the final byte state to the address state by `ACorr`.

The theorems carry the memory and stack register conclusions of
`LinkKeep.haltsO_of_runChain_keep` for the same run, since a run under a relational oracle has
no single final state.

## Main results

* `NoWrite`: no step of the address machine on a body writes a name.
* `regs_of_acorrW`, `lvm_of_stepA`: the machine register at a 64-bit cell, and a name kept
  by a step.
* `haltsO_call_keep_regs`: `LinkKeep.haltsO_call_keep` with the registers outside the clobber
  set of the callee.
* `steps_callImgW_keep_regs`: `LinkKeep.steps_callImgW_keep` with the names the body never
  writes.
* `haltsO_of_runChain_keep_regs`: `LinkKeep.haltsO_of_runChain_keep` with every register of
  a name the body never writes and no callee clobbers at its entry value.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRegs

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
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut (RunChain Glue)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (Steps Halted atPc)
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (FinLea)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted
  (gpOk phys gpFacts evalInstrA_leaFrame)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr redW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
  (ACorrW widenS NarrowInv narrowInv_step)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimWCond
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind CallAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrStore (imgStores)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe
  (retWord entryOf entryOf_regs entryOf_mem retOps_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec HaltsO InFrame)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (StoreIn)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState InRange8)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep (keep_of_stepA storeIn_callImgW)

variable {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
  {base : String → BitVec 64} {rsp : BitVec 64} {body : Lcmd}

/-! ## 1. Names the body never writes -/

/-- **The body never writes the name `x`**: the register `x` is in the write footprint of no
    step of the address machine on `body`, from any state. -/
def NoWrite (frame : String → Option (BitVec 64)) (body : Lcmd) (x : String) : Prop :=
  ∀ s : LstateA, SepLogic.Addr.Loc.reg x ∉ SepLogic.Addr.stepWrites frame body s

/-- **The machine register at a 64-bit cell.** At a general-purpose name whose cell is the
    64-bit value `v`, the correspondence `ACorrW` gives `v` in its machine register. -/
theorem regs_of_acorrW {x : String} (hx : gpOk x = true) {sA : AState} {sa : LstateA}
    {v : BitVec 64} (hc : ACorrW rsp sA sa) (hv : sa.reg.lvm x = ⟨64, v⟩) :
    sA.regs (phys x) = v := by
  rcases hc.regs x hx with h | ⟨b, hb, -⟩ | h
  · rw [DecodePrintedAddrW.lvm_of_getW h] at hv
    grind
  · grind
  · rcases h with ⟨b, hb, -⟩ | ⟨b, hb, -⟩ <;> grind

/-- **The cell of a general-purpose name under `ACorr`** is the 64-bit value of its machine
    register. -/
theorem lvm_of_acorr {x : String} (hx : gpOk x = true) {sA : AState} {sa : LstateA}
    (hc : ACorr rsp sA sa) : sa.reg.lvm x = ⟨64, sA.regs (phys x)⟩ :=
  DecodePrintedAddrW.lvm_of_getW (hc.regs x hx)

/-- **A step keeps a name the body never writes.** -/
theorem lvm_of_stepA {x : String} (hw : NoWrite frame body x) {sa sa1 : LstateA}
    {zf z1 : Bool} (hst : stepA frame body sa zf = some (sa1, z1)) :
    sa1.reg.lvm x = sa.reg.lvm x := by
  have h := SepLogic.Addr.stepA_writesIn frame body hst (SepLogic.Addr.Loc.reg x) (hw sa)
  exact h.symm

/-- **The machine register of a never-written name across a segment.** A name whose cell
    in the address state is kept from a state at `ACorr` to a state at `ACorrW` has its
    machine register kept. -/
theorem regs_keep_of_lvm {x : String} (hx : gpOk x = true) {sA sA' : AState}
    {sa sa' : LstateA} (hc : ACorr rsp sA sa) (hc' : ACorrW rsp sA' sa')
    (hl : sa'.reg.lvm x = sa.reg.lvm x) : sA'.regs (phys x) = sA.regs (phys x) :=
  regs_of_acorrW hx hc' (hl.trans (lvm_of_acorr hx hc))

/-- The machine register of a general-purpose name is not the stack register. -/
theorem phys_ne_rsp {x : String} (hx : gpOk x = true) : phys x ≠ "%rsp" :=
  (gpFacts hx).physNe

/-- The System V callee-saved registers are the machine registers of the names `RBX`,
    `RBP`, `R12` to `R15`. -/
theorem calleeSaved_eq_map_phys :
    DecodedCT.calleeSaved = ["RBX", "RBP", "R12", "R13", "R14", "R15"].map phys := by
  decide

/-! ## 2. A linked call and the steps of a segment -/

/-- **A linked call keeps the bytes outside `M` and the registers outside the clobber set.**
    `LinkKeep.haltsO_call_keep`, whose state after the return also holds at the machine
    register of each general-purpose name outside the clobber set of `c` its value before the
    call. -/
theorem haltsO_call_keep_regs {X : CalleeRun} {c : CalleeSig} (hX : CalleeSpec X c)
    {E E' : List String} {u v : LstateMF} {sa : LstateA}
    (hI : ImgRelF frame slotArr base body E u sa)
    (hst : SiteStep frame slotArr base rsp body X c E E' u v)
    {sA : AState} (hc : ACorr rsp sA sa)
    (hcall' : ∃ bi ra t, body[sa.reg.lpc]? = some bi ∧ bi.li_i = .Lcall ra t)
    {prog : List RInstr} {pc tgt : Nat} (hcall : prog[pc]? = some (.call tgt))
    {O : Nat → AState → AState → Prop} (hO : ∀ s tr s', X s tr s' → O tgt s s')
    {M : Set (BitVec 64)} (hret : ∀ x, InRange8 (retWord sA) x → x ∈ M)
    (hfoot : ∀ u' zf, ImgRel frame slotArr base body u' sa zf → ∀ ret x,
      c.foot (entryOf ret sA) x → x ∈ M) :
    ∃ sA' sa', sa'.reg.lpc = sa.reg.lpc + 1 ∧ ACorr rsp sA' sa'
      ∧ ImgRelF frame slotArr base body E' v sa'
      ∧ (∀ x, x ∉ M → sA'.mem x = sA.mem x)
      ∧ (∀ x, gpOk x = true → c.clob (phys x) = false → sA'.regs (phys x) = sA.regs (phys x))
      ∧ ∀ s'', HaltsO aMachine O prog (pc + 1) sA' s'' →
          HaltsO aMachine O prog pc sA s'' := by
  obtain ⟨dst, r, rfl, hres, hsub⟩ := hst
  obtain ⟨u', zf, hag, hrel⟩ := hI
  obtain ⟨hpre, hall⟩ := hres u' hag sa zf sA hrel hc hcall' (pc + 1)
  obtain ⟨t, sc, hrun⟩ := hX.halts _ hpre
  obtain ⟨sa', hpc, hA, w, zf', hag2, hrel2⟩ := hall t sc hrun
  refine ⟨_, sa', hpc, hA, ⟨w, zf', ((hag.retRes dst r).trans hag2).mono hsub, hrel2⟩,
    fun x hx => ?_, fun x hx hcl => ?_, fun s'' hr => .call hcall (hO _ t _ hrun) hr⟩
  · rw [retOps_eq, (evalInstrA_leaFrame sc 8).2,
      hX.frame _ t sc hpre hrun x fun hf => hx (hfoot u' zf hrel _ x hf),
      entryOf_mem _ sA x fun hr => hx (hret x hr)]
  · rw [retOps_eq, (evalInstrA_leaFrame sc 8).1, ite_eq_right (phys_ne_rsp hx),
      hX.keep _ t sc hpre hrun _ hcl, entryOf_regs, ite_eq_right (phys_ne_rsp hx)]

/-- **The steps of a segment keep the bytes outside `M` and the names the body never
    writes**: `LinkKeep.steps_callImgW_keep`, whose address state at the end holds every name
    of `NoWrite` at its value at the start. -/
theorem steps_callImgW_keep_regs (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {O : Nat → AState → AState → Prop} {prog : List RInstr} {pos : Nat → Nat}
    {tgt : String → Nat} {FinA : LstateA → AState → Prop}
    (hbytes : ByteSegW frame rsp body O prog pos tgt FinA)
    {M : Set (BitVec 64)} (hred : ∀ x, InRange8 (redW rsp) x → x ∈ M)
    (hM : imgStores frame slotArr base ⊆ M)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (site : Nat → String × List String) (fn : String) :
    ∀ (n : Nat) (s u : LstateMF) (sa : LstateA) (zf : Bool) (sA : AState),
      SegStW frame slotArr base rsp body fn s sa zf sA →
      Steps I (singletonProgM fn (callImg slotArr site body)) n s u →
      ∃ sa' zf' sA', SegStW frame slotArr base rsp body fn u sa' zf' sA'
        ∧ (∀ x, x ∉ M → sA'.mem x = sA.mem x)
        ∧ (∀ x, NoWrite frame body x → sa'.reg.lvm x = sa.reg.lvm x)
        ∧ ∀ s'', HaltsO aMachine O prog (pos sa'.reg.lpc) sA' s'' →
            HaltsO aMachine O prog (pos sa.reg.lpc) sA s''
  | 0, s, u, sa, zf, sA, hst, h => by
      have hsu : s = u := Option.some.inj h
      subst hsu
      exact ⟨sa, zf, sA, hst, fun _ _ => rfl, fun _ _ => rfl, fun _ hr => hr⟩
  | n + 1, s, u, sa, zf, sA, hst, h => by
      simp only [Steps, Ascent.CutPoint.iter, Option.bind_eq_some_iff] at h
      obtain ⟨c, hc, h⟩ := h
      unfold LprogIsa.Isa.lsemStepPMemF at hc
      cases hf : findInstrMem (singletonProgM fn (callImg slotArr site body)) s.prog with
      | none => rw [hf] at hc; cases hc
      | some i =>
        rw [hf] at hc
        dsimp only at hc
        have hck := hI _ _ _ _ hc
        have hrel := hst.rel
        have hz := hrel.zf
        subst hz
        rw [X86Backend.OwnedLprogTV.findInstrMem_single hst.lfn, ← hrel.pc] at hf
        have hlt : sa.reg.lpc < body.length - 1 := by
          have := (List.getElem?_eq_some_iff.mp hf).1
          rwa [callImg_length] at this
        obtain ⟨bi, hb⟩ : ∃ bi, body[sa.reg.lpc]? = some bi :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hnc : ∀ ra tg, bi.li_i ≠ .Lcall ra tg := by
          intro ra tg e
          obtain rfl := callSitesB_call hsites hb hlt e
          obtain ⟨f, l⟩ := tg
          rw [callImg_getElem?_call slotArr site hb (by omega) e] at hf
          obtain rfl := Option.some.inj hf
          have hn := LprogIsaProcs.evalInstrPMemF_shadowCall
            (singletonProgM fn (callImg slotArr site body))
            (LprogIsa.callShadow (site sa.reg.lpc).1 f
              ((site sa.reg.lpc).2.map LOperand.reg), .reg none) s
            (by rw [LprogIsa.shadowCall?_callShadow]; exact Option.some_ne_none _)
          rw [JasminLsemMemChecked.evalInstrPMemF_of_k hck] at hn
          cases hn
        rw [callImg_getElem?_of_ne slotArr site hb (fun f l => hnc none (f, l)),
          virtImg_getElem?, List.getElem?_dropLast, ite_eq_left hlt, hb, Option.map_some] at hf
        obtain rfl := Option.some.inj hf
        have hfn1 : c.prog.lfn = fn :=
          (X86Backend.AllocCheck.LcmdCFG.evalInstrPMemF_next _ _ s c
            (JasminLsemMemChecked.evalInstrPMemF_of_k hck)).1.trans hst.lfn
        obtain ⟨-, hsl, sa1, hst1, hcase⟩ :=
          stepOut_callImgW hsep hphys hgate site fn hrel hst.inv hb hlt hnc hck
        obtain ⟨hw, hcs⟩ := safeAt_of_imgGateCBW (rsp := rsp) hgate hrel hb hlt hnc
        have hn1 : NarrowInv body sa1 := narrowInv_step hst.narrow hst1
        obtain ⟨sA1, hA1, -, hz1, hcy1, hk1⟩ :=
          hbytes.step sa s.zf sa1 c.zf sA ⟨hsl, hw, hcs, hst.narrow⟩ hst1 hst.corr hst.cond
            hst.carry
        have hm1 := keep_of_stepA hred hM
          (storeIn_callImgW hsep hgate _ hrel hst.inv hb hlt hnc hck) hst1 hst.corr hA1
        rcases hcase with ⟨hrel1, hinv1⟩
          | ⟨⟨bp, ii, l, hbp, hlb⟩, -, hsl1, sa2, hst2, hrel2, hinv2⟩
        · obtain ⟨sa', zf', sA', hst', hm, hwr, hk⟩ :=
            steps_callImgW_keep_regs hsep hphys hgate hsites hbytes hred hM hI site fn n c u sa1
              c.zf sA1 ⟨hfn1, hrel1, hinv1, hA1, hz1, hcy1, hn1⟩ h
          exact ⟨sa', zf', sA', hst', fun x hx => (hm x hx).trans (hm1 x hx),
            fun x hx => (hwr x hx).trans (lvm_of_stepA hx hst1),
            fun s'' hr => hk1 _ (hk _ hr)⟩
        · obtain ⟨hw1, hcs1⟩ := safeAt_label (rsp := rsp) hbp hlb
          obtain ⟨sA2, hA2, -, hz2, hcy2, hk2⟩ :=
            hbytes.step sa1 c.zf sa2 c.zf sA1 ⟨hsl1, hw1, hcs1, hn1⟩ hst2 hA1 hz1 hcy1
          have hm2 := keep_of_stepA hred hM
            (ImageAddrStore.accessIn_of_label hbp hlb).1 hst2 hA1 hA2
          obtain ⟨sa', zf', sA', hst', hm, hwr, hk⟩ :=
            steps_callImgW_keep_regs hsep hphys hgate hsites hbytes hred hM hI site fn n c u sa2
              c.zf sA2 ⟨hfn1, hrel2, hinv2, hA2, hz2, hcy2, narrowInv_step hn1 hst2⟩ h
          exact ⟨sa', zf', sA', hst',
            fun x hx => ((hm x hx).trans (hm2 x hx)).trans (hm1 x hx),
            fun x hx => ((hwr x hx).trans (lvm_of_stepA hx hst2)).trans (lvm_of_stepA hx hst1),
            fun s'' hr => hk1 _ (hk2 _ (hk _ hr))⟩

/-! ## 3. A chain of segments and calls -/

/-- **A chain of segments and calls keeps the registers the body never writes.** Under the
    hypotheses of `LinkKeep.haltsO_of_runChain_keep`, the program halts under the oracle in a
    state with the stack register and the memory of that theorem, in which the machine register
    of every general-purpose name `x` that the body never writes (`NoWrite`) and that no
    callee of the body clobbers holds its value at the start. -/
theorem haltsO_of_runChain_keep_regs (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    (hcarry : ∀ k, k < body.length → X86Backend.DecodePrintedAddrW.carryPrevB body k = true)
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X f) (c f))
    {prog : List RInstr} {pos : Nat → Nat} {tgt : String → Nat}
    {O : Nat → AState → AState → Prop}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', X f s tr s' → O (tgt f) s s') {D : DeadTab}
    (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body))) {F : Nat}
    (hbytes : ByteSegW frame rsp body O prog pos tgt (FinLea rsp F))
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X f) (c f) (D.dead p) (D.dead (p + 1)) u v)
    {M : Set (BitVec 64)} (hred : ∀ x, InRange8 (redW rsp) x → x ∈ M)
    (hret : ∀ x, InRange8 (rsp + BitVec.ofInt 64 (-8)) x → x ∈ M)
    (hM : imgStores frame slotArr base ⊆ M)
    (hfoot : ∀ f, CalledIn body f → ∀ s sa zf sA, ImgRel frame slotArr base body s sa zf →
      ACorr rsp sA sa → CallAt body f sa.reg.lpc → ∀ ret x,
      (c f).foot (entryOf ret sA) x → x ∈ M)
    {s t : LstateMF}
    (hch : RunChain I T (singletonProgM fn (callImg slotArr site body)) s t) :
    ∀ sa sA, s.prog.lfn = fn → sa.reg.lpc < body.length →
      liveW D slotArr body sa.reg.lpc = false →
      ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa → ACorr rsp sA sa →
      ∃ sA', HaltsO aMachine O prog (pos sa.reg.lpc) sA sA'
        ∧ sA'.regs "%rsp" = rsp + BitVec.ofInt 64 (Int.ofNat F)
        ∧ (∀ x, x ∉ M → sA'.mem x = sA.mem x)
        ∧ ∀ x, gpOk x = true → NoWrite frame body x →
          (∀ f, CalledIn body f → (c f).clob (phys x) = false) →
          sA'.regs (phys x) = sA.regs (phys x) := by
  have hSeg := segExactW_callImg hsep hphys hgate hsites hcond hbytes hI site T fn
  induction hch with
  | @done s t hseg =>
    intro sa sA hfn hlen hL hI0 hA
    obtain ⟨s', zf, hag, hrel⟩ := deadAgree_of_imgRelF (liveW_false_spec hL).1 hI0
    obtain ⟨n, hn, hhalt0⟩ := hseg
    obtain ⟨t', hn', hagt⟩ := hD n s s' t hag hn
    have hfn' : s'.prog.lfn = fn := hag.off.fn.symm.trans hfn
    have hhalt' : Halted (singletonProgM fn (callImg slotArr site body)) t' := by
      unfold Halted findInstrMem at hhalt0 ⊢
      rw [← hagt.off.fn]
      exact (congrArg (fun q => if t.prog.lfn = fn then (callImg slotArr site body)[q]? else none)
        hagt.off.pc.symm).trans hhalt0
    obtain ⟨sa', zf', sA', hst', hm, hw, hk⟩ :=
      steps_callImgW_keep_regs hsep hphys hgate hsites hbytes
      hred hM hI site fn n s' t' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
    obtain ⟨saE, zfE, sAE, hrelE, -, hendE, -⟩ :=
      hSeg.toEnd s' sa zf sA t' hfn' hlen hL hrel hA ⟨n, hn', hhalt'⟩
    have hend : sa'.reg.lpc + 1 = body.length := by
      rw [hst'.rel.pc, ← hrelE.pc]
      exact hendE
    have hpe : sa'.reg.lpc = body.length - 1 := by omega
    obtain ⟨-, hA2⟩ := imgRelF_of_imgRelW
      (E := D.dead (body.length - 1)) hst'.rel hst'.corr (by rw [hpe]; exact bitsDeadB_last hbits)
    obtain ⟨sA'', hrun, sB, hB, rfl⟩ := hbytes.halt (widenS sA' sa') sA' hend hA2
    refine ⟨_, hk _ hrun, ?_, fun x hx => ?_, fun x hx hnw _ => ?_⟩
    · rw [(evalInstrA_leaFrame sB _).1, ite_eq_left rfl, hB.sp]
    · rw [(evalInstrA_leaFrame sB _).2]
      have hr : ¬ InRange8 (redW rsp) x := fun h => hx (hred x h)
      exact (hB.mem x hr).symm.trans ((hA2.mem x hr).trans (hm x hx))
    · rw [(evalInstrA_leaFrame sB _).1, ite_eq_right (phys_ne_rsp hx),
        Option.some.inj ((hB.regs x hx).symm.trans (hA2.regs x hx))]
      exact regs_keep_of_lvm hx hA hst'.corr (hw x hnw)
  | @call s u v t p hseg hcall _ ih =>
    intro sa sA hfn hlen hL hI0 hA
    obtain ⟨s', zf, hag, hrel⟩ := deadAgree_of_imgRelF (liveW_false_spec hL).1 hI0
    obtain ⟨n, hn, hat, i, hi, hproc⟩ := hseg
    obtain ⟨u', hn', hagu⟩ := hD n s s' u hag hn
    have hfn' : s'.prog.lfn = fn := hag.off.fn.symm.trans hfn
    have hat' : atPc (singletonProgM fn (callImg slotArr site body)) p u' :=
      ⟨hagu.off.fn.symm.trans hat.1, hagu.off.pc.symm.trans hat.2⟩
    obtain ⟨sa', zf', sA', hst', hm, hw, hk⟩ :=
      steps_callImgW_keep_regs hsep hphys hgate hsites hbytes
      hred hM hI site fn n s' u' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
    obtain ⟨-, -, -, -, -, ⟨bi, ra, ⟨f, l⟩, hb, hbi, hprog⟩, -⟩ :=
      hSeg.toCall s' sa zf sA p u' hfn' hlen hL hrel hA ⟨n, hn', hat', i, hi, hproc⟩
    have hpu : u.prog.base.reg.lpc = p := hat.2
    have hpa : sa'.reg.lpc = p := hst'.rel.pc.trans (hagu.off.pc.symm.trans hpu)
    obtain ⟨⟨u'', zf'', hag2, hrel2⟩, hA2⟩ := imgRelF_of_imgRelW (E := D.dead p) hst'.rel
      hst'.corr (by rw [hpa]; exact bitsDeadB_call hbits hb hbi)
    have hI1 : ImgRelF frame slotArr base body (D.dead p) u (widenS sA' sa') := by
      refine ⟨u'', zf'', ?_, hrel2⟩
      have := hagu.off
      rw [hpu] at this
      exact (this.trans hag2).mono fun r hr => by simpa using hr
    have hst := hStep _ _ _ hcall hpu bi ra f l hb hbi
    have hfv : v.prog.lfn = fn := by
      obtain ⟨dst, x, rfl, -⟩ := hst
      exact (LprogIsa.lfn_retRes dst x u).trans hat.1
    have hin : CalledIn body f := ⟨p, bi, ra, l, hb, hbi⟩
    subst hpa
    obtain ⟨sA2, sa2, hpc2, hc2, hI2, hm2, hr2, hcont⟩ :=
      haltsO_call_keep_regs (hX f hin) hI1 hst hA2 ⟨bi, ra, (f, l), hb, hbi⟩ hprog (hCall f hin)
        (M := M) (fun x hx => hret x (by rwa [retWord, hA2.sp] at hx))
        (fun u' zf hr => hfoot f hin u' _ zf _ hr hA2 ⟨bi, ra, l, hb, hbi⟩)
    have hpc2' : sa2.reg.lpc = sa'.reg.lpc + 1 := hpc2
    obtain ⟨sAF, hrun, hspF, hmF, hrF⟩ := ih sa2 sA2 hfv
      (by rw [hpc2']; exact lt_of_call_imgGateCBW hgate _ _ _ _ hb hbi)
      (by rw [hpc2']; exact liveW_succ_call hflags hcarry hb hbi)
      (by rw [hpc2']; exact hI2) hc2
    rw [hpc2', hbytes.pos_call _ bi ra _ hb hbi] at hrun
    exact ⟨sAF, hk _ (hcont _ hrun), hspF,
      fun x hx => ((hmF x hx).trans (hm2 x hx)).trans (hm x hx),
      fun x hx hnw hcl => ((hrF x hx hnw hcl).trans (hr2 x hx (hcl f hin))).trans
        (regs_keep_of_lvm hx hA hst'.corr (hw x hnw))⟩

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRegs
