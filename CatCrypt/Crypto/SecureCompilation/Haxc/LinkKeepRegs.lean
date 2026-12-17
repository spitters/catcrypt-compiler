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
* `noDstB`, `noDstB_spec`: no instruction of a body has a name among its destination
  names.
* `noWrite_of_wireKeepsRegB`: a body whose wire passes the keep check of a name never writes it.
* `regionBack_linked_keep_regs_at`: `LinkKeep.regionBack_linked_keep_at` with the registers of
  the names that no instruction of the printed body writes (`noDstB`) and that no kind of the
  table clobbers.
* `kernelKind_clob_calleeSaved`: a linked kernel whose clobber list omits a callee-saved
  register does not clobber it at its kind.
* `NFEntry.linked_keep_regs_at`: `NFEntry.linked_keep_at` with the callee-saved registers of
  the names that no instruction of the printed body writes (`noDstB`), when no linked kernel
  clobbers a callee-saved register.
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

section NoDst

/-- **No instruction of `b` writes the name `x`**: the destination names `dstNames` of each
    instruction of `b` omit `x`. -/
def noDstB (x : String) (b : List Linstr) : Bool :=
  b.all fun i => !(VIR.JasminLsemStepFrame.dstNames i.li_i).contains x

/-- **The check `noDstB` holds** exactly when no instruction of `b` has `x` among its
    destination names. -/
theorem noDstB_spec {x : String} {b : List Linstr} :
    noDstB x b = true ↔ ∀ i ∈ b, x ∉ VIR.JasminLsemStepFrame.dstNames i.li_i := by
  simp [noDstB]

end NoDst

variable {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
  {base : String → BitVec 64} {rsp : BitVec 64} {body : Lcmd}

/-! ## 1. Names the body never writes -/

/-- **The body never writes the name `x`**: the register `x` is in the write footprint of no
    step of the address machine on `body`, from any state. -/
def NoWrite (frame : String → Option (BitVec 64)) (body : Lcmd) (x : String) : Prop :=
  ∀ s : LstateA, SepLogic.Addr.Loc.reg x ∉ SepLogic.Addr.stepWrites frame body s

/-- **A body whose instructions write no name `x` never writes `x`**: the destination names
    `dstNames` of each instruction of `body` omit `x`, so the write footprint `writesA` of
    each step, at the instruction read through `normA`, omits the register `x`. -/
theorem noWrite_of_dstNames {x : String}
    (h : ∀ bi ∈ body, x ∉ VIR.JasminLsemStepFrame.dstNames bi.li_i) :
    NoWrite frame body x := by
  intro s hs
  unfold SepLogic.Addr.stepWrites at hs
  split at hs
  · rename_i hb
    simp only [SepLogic.Addr.writesA, Set.mem_ofPred_eq, dstNames_normA] at hs
    exact h _ (List.mem_of_getElem? hb) hs
  · simp at hs

/-- **A body whose wire passes the keep check `wireKeepsRegB` of `x` never writes `x`.** -/
theorem noWrite_of_wireKeepsRegB {x : String}
    (h : wireKeepsRegB (body.map Linstr.li_i) x = true) : NoWrite frame body x :=
  noWrite_of_dstNames fun _ hb => (wireKeepsRegB_spec h _ (List.mem_map_of_mem hb)).2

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

/-! ## 4. The linked bytes of a calling body -/

section Back

open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (ProcTable)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (runOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (HaltsC)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep (regionBack_linked_setup
  callStack_mem_layoutMem ok_foot_mem)

/-- **The linked bytes of a calling body restore the stack register, keep the memory outside
    the layout and keep the registers the body never writes.** The conclusion of
    `LinkKeep.regionBack_linked_keep_at` for a printed body `b` whose decoded program is
    `prog` (`LinkedProgMap`), together with the register conjunct of the same run: the
    machine register of every general-purpose name `x` that no instruction of `b` has among
    its destination names (`noDstB`) and that the kind of no symbol of the table clobbers holds
    its value in `sa` at the return. The check is on destination names alone: the keep check
    `wireKeepsRegB` is false on compiled bodies through its conjunct `restKindB`, while no
    instruction of them writes a callee-saved register. A callee-saved register that the body
    saves to its slot `qsave.x` and restores (`restoreRegAtB`) is outside this conjunct. The
    body `b` is the first body of the printed program `P`, and the check is stated at every
    first body of `P`. -/
theorem regionBack_linked_keep_regs_at {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {linked : List CalleeData} {P : Lprog} {bytes : List (BitVec 8)}
    (h : regionBack σ a p linked = some (P, bytes)) (hcf : p.callFree = false) {T : CalleeTab}
    (hT0 : ∃ r0, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
      ∧ regionCallee linked (legalizeRegion p) r0.code = some (some T))
    {kind : String → CalleeKind} {q : CalleeData → List RInstr}
    (hdecq : ∀ c ∈ T.fns, decodeLprog c.bytes = some (q c))
    (hK : ∀ c ∈ T.fns, (kind c.name).Top c ∧ (kind c.name).Spec (runOf ctRegime (q c)))
    {Ec : CallEnv jasminDialect} {PT : ProcTable} (hT : ProcsAgree Ec PT)
    (hwo : ∀ f pr, f ∉ T.names → PT f = some pr → pr.WordOnly ∧ pr.RetWord)
    (hTc : ∀ c ∈ T.fns, PT c.name = some (kind c.name).summary)
    (pre post : List RInstr)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denoteAt Ec fuel V = some v) :
    ∃ (b : Lcmd) (ds : _) (prog : List RInstr) (sa' : AState), decodeLprog bytes = some
        (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
          (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q)))
      ∧ X86Backend.LprogBytesLinkReloc.LinkedProgMap b ds
        (fun f => prog.length + T.entryIdx (T.symPos f))
        (X86Backend.LprogBytesDecode.Params.ofBody b).frame prog
      ∧ HaltsC aMachine (pre ++ X86Backend.LprogBytesLink.shiftProg pre.length
        (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
          (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) ++ post)
        pre.length sa sa'
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, x ∉ layoutMem σ sa → sa'.mem x = sa.mem x)
      ∧ firstBody P = some b
      ∧ ∀ x, gpOk x = true →
        (∀ b', firstBody P = some b' → noDstB x b' = true) →
        (∀ f ∈ T.names, (kind f).sig.clob (phys x) = false) →
        sa'.regs (phys x) = sa.regs (phys x) := by
  obtain ⟨b, d, sl, D, ds, prog, fuel', t', hdec, hsep, hphys, hgateW, hok, hDt, hCF, hLk, hmem,
    hspec, hbits, hsit, hdead', hS, hOk, hMi, hfrok, himgrun, hpc0, hbne, hLv, hrelF, hacorr, hRB,
    hp0, hlen0, -, -, -, -, -, -, -, -, hfb, -, -⟩ :=
    regionBack_linked_setup h hcf hT0 hdecq hK hT hwo hTc sa V hV hreg fuel hv
  obtain ⟨sA', hhalt, hsp, hkeep, hregs⟩ := haltsO_of_runChain_keep_regs hsep hphys hgateW
    hok.callSites hCF.carry (fun f hf => CalleeKind.calleeSpec_of_spec (hspec f hf))
    (O := X86Backend.Callee.oracleOf T.names
      (fun f => pre.length + (prog.length + T.entryIdx (T.symPos f)))
      (fun f => runOf ctRegime
        (X86Backend.LprogBytesLinkReloc.regionCode (T.regionEntries q) f)))
    (fun f hf _ tr _ hx => ⟨f, hmem f hf, rfl, tr, hx⟩)
    hbits (hDt ▸ hok.flags) (hDt ▸ hok.condLive) X86Backend.CheckedIsaCall.x86IsaK_checked
    (hDt ▸ X86Backend.CheckedIsaCall.deadSteps_x86K hok.deadSeg)
    (((NFProgCallTreeCallsImg.byteSegR_of_linked hCF hLk _
      (fun q hq => X86Backend.ImageAddrFrame.frameIn_eq q hq)).relocate pre
      (X86Backend.LprogBytesLink.shiftProg (pre.length + prog.length)
        (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q)) ++ post)).toW _)
    (fun p _ _ hglue hpc bi ra f l hb hbi =>
      CalleeKind.siteStep hsep hphys (hspec f ⟨p, bi, ra, l, hb, hbi⟩) hS
        (hOk f ⟨p, bi, ra, l, hb, hbi⟩) ⟨bi, ra, l, hb, hbi⟩
        (X86Backend.ImageAddrCall.callDeadSymB_spec hdead' hb hbi).1
        (X86Backend.ImageAddrCall.callDeadSymB_spec hdead' hb hbi).2 hsit
        (by simp only [callSymAt_eq_some.mpr ⟨bi, ra, l, hb, hbi⟩, Option.getD_some])
        hpc hglue)
    (M := layoutMem σ sa)
    (fun x hx => Or.inl (mem_wordsLocs (redW_mem_frameWords hfrok sa) hx))
    (fun x hx => callStack_mem_layoutMem hok.stackRoom sa (.inl hx)) hMi
    (fun f hf _ _ _ _ hrel hc hat => ok_foot_mem (hOk f hf) hMi
      (fun x hx => callStack_mem_layoutMem hok.stackRoom sa (.inr hx)) hrel hc hat)
    (VIR.LprogCallCut.runChain_of_run _ PT _ fuel' _ t' himgrun)
    (X86Backend.ImageAddrRoute.entryA σ sa) _ rfl
    (by rw [hpc0]; exact List.length_pos_iff.mpr hbne) hLv (hrelF _) hacorr
  have hpos : X86Backend.DecodePrintedCFG.posOf ds 0 = 0 + 1 := by
    simp [X86Backend.DecodePrintedCFG.posOf]
  rw [hpc0, hpos] at hhalt
  have h0 : X86Backend.RInstrSemantics.step aMachine
      (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
        (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) 0 sa
      = some (.go (0 + 1) (aMachine.exec sa (X86Backend.PhysAbiShape.leaFrame
          (-Int.ofNat (X86Backend.LprogBytesDecode.Params.ofBody b).frame)))) := by
    simp only [X86Backend.RInstrSemantics.step, List.getElem?_append_left hlen0, hp0]
  have hs := X86Backend.LprogBytesLink.step_relocated aMachine pre _ post h0
  rw [Nat.add_zero] at hs
  have e : pre ++ X86Backend.LprogBytesLink.shiftProg pre.length
      (prog ++ X86Backend.LprogBytesLink.shiftProg prog.length
        (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) ++ post
      = pre ++ X86Backend.LprogBytesLink.shiftProg pre.length prog
        ++ (X86Backend.LprogBytesLink.shiftProg (pre.length + prog.length)
          (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q)) ++ post) := by
    simp [X86Backend.LprogBytesLink.shiftProg_append, X86Backend.LprogBytesLink.shiftProg_shiftProg]
  refine ⟨b, ds, prog, sA', hdec, hLk, .go hs (X86Backend.Callee.haltsC_linked_of_haltsO_blocks
    aMachine pre _ post (fun t s sc ho => ?_) (by rw [e]; exact hhalt)), ?_, fun x hx => ?_,
    hfb, fun x hx hw hcl => ?_⟩
  · obtain ⟨f, hf, rfl, tr, hrunf⟩ := ho
    obtain ⟨A, B, hQ, hA⟩ := hRB.block f hf
    refine ⟨prog ++ X86Backend.LprogBytesLink.shiftProg prog.length A, _,
      X86Backend.LprogBytesLink.shiftProg prog.length B, ?_, ?_, hRB.callFree f hf,
      X86Backend.DecodedCT.RunL.halts hrunf⟩
    · rw [hQ]
      simp [X86Backend.LprogBytesLink.shiftProg_append,
        X86Backend.LprogBytesLink.shiftProg_shiftProg]
    · simp only [List.length_append, X86Backend.LprogBytesLink.shiftProg_length, hA]
  · rw [hsp]
    simp only [X86Backend.DecodePrintedCFG.frameRsp, BitVec.add_assoc, ← BitVec.ofInt_add]
    simp
  · rw [hkeep x hx, (X86Backend.DecodePrinted.evalInstrA_leaFrame sa _).2]
  · rw [hregs x hx (noWrite_of_dstNames (noDstB_spec.mp (hw b hfb)))
        (fun f hf => hcl f (hmem f hf)),
      (X86Backend.DecodePrinted.evalInstrA_leaFrame sa _).1, ite_eq_right (phys_ne_rsp hx)]

/-- **The clobber set of a linked kernel at its kind** is the clobber list of the kernel. -/
theorem kernelKind_sig_clob (l : CatCrypt.Crypto.Hax.LinkedFn) (c : CalleeData) (r : String) :
    (kernelKind l c).sig.clob r = l.clob.contains r := by
  unfold kernelKind
  split <;> rfl

/-- **A callee-saved register outside the clobber list of a linked kernel** is clobbered by
    the kind `kernelKind` of the kernel at none of its data. -/
theorem kernelKind_clob_calleeSaved {l : CatCrypt.Crypto.Hax.LinkedFn} (c : CalleeData)
    (hsaved : ∀ r ∈ DecodedCT.calleeSaved, r ∉ l.clob) {r : String}
    (hr : r ∈ DecodedCT.calleeSaved) : (kernelKind l c).sig.clob r = false := by
  rw [kernelKind_sig_clob]
  simpa using hsaved r hr

open CatCrypt.Crypto.Hax (LinkedFn) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg) in
/-- **Every halting run of the bytes of an entry with linked calls restores the stack register,
    keeps the memory outside the layout and keeps the callee-saved registers the body never
    writes.** The conclusion of `NFEntry.linked_keep_at`, together with the register conjunct of
    `regionBack_linked_keep_regs_at`: when no linked kernel lists a callee-saved register in its
    clobber list, the machine register of every general-purpose name `x` with a callee-saved
    register `phys x`, that no instruction of a first body of the printed program `P` has among
    its destination names (`noDstB`), holds its value in `sa` at the return. The check is on
    destination names alone, since the keep check `wireKeepsRegB` is false on compiled bodies
    through its conjunct `restKindB`, while no instruction of them writes a callee-saved
    register. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.NFEntry.linked_keep_regs_at (E : NFEntry)
    {s : E.Src} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hnd : ((E.linked s).map (·.name)).Nodup)
    (hk : ∀ l ∈ E.linked s, LinkedKernel l)
    (hsaved : ∀ l ∈ E.linked s, ∀ r ∈ DecodedCT.calleeSaved, r ∉ l.clob)
    {q0 : Σ t : NFDialect.NfTy,
      NFProg NFDialect.nfDialect (CatCrypt.Crypto.Hax.ImpToNF.entryCtx (NFToRoute.abiEntry σ))
        [t]}
    (hq0 : E.toNF σ s = some q0)
    {p : NFProg jasminDialect (nfCtx σ)
      [CryptoToJasminCom.mapTy (CatCrypt.Crypto.Hax.NFToCat.catTy q0.1)]}
    (hp : (extChain (E.decls s) _ q0.1).run q0.2 = some p) (hcf : p.callFree = false)
    (h1 : compileRegion σ (E.names fname σ) p ((E.linked s).filterMap LinkedFn.calleeData)
      = some (P, bytes))
    (pre post : List RInstr)
    (sa : AState) (hsep : σ.Regions sa) (v : _root_.Hax.Value) (hrun : E.Runs σ s sa v)
    {prog : List RInstr} (hd : decodeLprog bytes = some prog)
    {sa' : AState}
    (hh : HaltsC aMachine (pre ++ shiftProg pre.length prog ++ post) pre.length sa sa') :
    sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, x ∉ layoutMem σ sa → sa'.mem x = sa.mem x)
      ∧ ∀ x, gpOk x = true → phys x ∈ DecodedCT.calleeSaved →
        (∀ b', firstBody P = some b' → noDstB x b' = true) →
        sa'.regs (phys x) = sa.regs (phys x) := by
  obtain ⟨-, w, -, h1, hcfw, hden⟩ := compileRegion_ctx (nfCtx_wide σ) h1
  have hcf' := hcfw.trans hcf
  obtain ⟨T, hpin, hsub, hne, -, hcalls, -, -⟩ := regionBack_correct_linked_multi h1 hcf'
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨l0, -, -⟩ := List.mem_filterMap.mp (hsub.subset hc0)
  -- The linked kernel of each function of the table, at its kind and its decoded block.
  have hkind : ∀ c ∈ T.fns, ∃ l ∈ E.linked s, l.calleeData = some c ∧ c.name = l.name
      ∧ moduleKind (E.linked s) (.ins l0 [] "") c.name = kernelKind l c
      ∧ decodeLprog c.bytes = some (moduleBlock (E.linked s) c.name)
      ∧ SepLogic.SContract (runOf ctRegime (moduleBlock (E.linked s) c.name)) l.contract := by
    intro c hc
    obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hc)
    obtain ⟨-, hn, -, -, -, hb, -⟩ := CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc
    have hf := find?_name_of_nodup hnd hl
    obtain ⟨q, hq, hm⟩ := (hk l hl).contract_code hlc
    have hbl : moduleBlock (E.linked s) c.name = q := by
      rw [hb] at hq
      simp [moduleBlock, hn, hf, hq]
    exact ⟨l, hl, hlc, hn, by simp [moduleKind, hn, hf, hlc], by rw [hbl]; exact hq,
      by rw [hbl]; exact hm⟩
  -- The source run and the summaries at the functions of the table alone.
  let ls := (E.linked s).filter fun l => T.names.contains l.name
  have hmemls : ∀ g, g ∈ ls.map (·.name) ↔ g ∈ T.names := by
    intro g
    constructor
    · intro hg
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      simpa [CalleeTab.names] using (List.mem_filter.mp hl).2
    · intro hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨l, hl, -, hn, -⟩ := hkind c hc
      refine List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hn.symm⟩
      simpa [← hn, CalleeTab.names] using List.mem_map_of_mem (f := (·.name)) hc
  have henv : linkedEnvOn (E.linked s) (ls.map (·.name)) = linkedEnvOn (E.linked s) T.names := by
    unfold linkedEnvOn
    congr 1
    funext g vals
    by_cases hg : g ∈ T.names
    · simp [hg, (hmemls g).mpr hg]
    · have hg' : g ∉ ls.map (·.name) := fun h => hg ((hmemls g).mp h)
      simp [hg, hg']
  have hT : ProcsAgree (linkedEnvOn (E.linked s) T.names) (summaryTableL ls) := by
    rw [← henv]
    exact procsAgree_summaryTableL hnd (fun l hl => (List.mem_filter.mp hl).1)
      (fun l hl => (hk l (List.mem_filter.mp hl).1).sem_kinds)
      (fun l hl => (hk l (List.mem_filter.mp hl).1).res_slice)
  have hwo : ∀ f pr, f ∉ T.names → summaryTableL ls f = some pr → pr.WordOnly ∧ pr.RetWord := by
    intro f pr hf ht
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.mp ht
    have hlf : l.name = f := by simpa using List.find?_some hl
    exact absurd ((hmemls f).mp (List.mem_map.mpr ⟨l, List.mem_of_find?_eq_some hl, hlf⟩)) hf
  have hTc : ∀ c ∈ T.fns, summaryTableL ls c.name
      = some (moduleKind (E.linked s) (.ins l0 [] "") c.name).summary := by
    intro c hc
    obtain ⟨l, hl, hlc, hn, hkk, -⟩ := hkind c hc
    obtain ⟨-, -, hsum, -⟩ := (hk l hl).kind_facts hlc
    have hlT : l ∈ ls := List.mem_filter.mpr ⟨hl, by
      simpa [← hn, CalleeTab.names] using List.mem_map_of_mem (f := (·.name)) hc⟩
    have hfind := find?_name_of_nodup (hnd.sublist (List.filter_sublist.map _)) hlT
    rw [hkk, hsum, hn, summaryTableL, hfind]
    rfl
  obtain ⟨k, V, x, hV, -, hx⟩ := E.run_linkedEnv hq0 hp hsep hrun
  have hx' : (VIR.NarrowWords.castProg (nfCtx_wide σ) rfl w).denoteAt
      (linkedEnvOn (E.linked s) T.names) k V =
        some (HVector.cons (VIR.NarrowWords.transTy x) .nil) := by
    rw [denoteAt_linkedEnvOn hcalls, hden, hx]
    rfl
  obtain ⟨b, ds, prog0, sa1, hd', -, hh', hsp, hkeep, -, hregs⟩ :=
    regionBack_linked_keep_regs_at h1 hcf' hpin
    (kind := moduleKind (E.linked s) (.ins l0 [] ""))
    (q := fun c => moduleBlock (E.linked s) c.name)
    (fun c hc => by
      obtain ⟨l, -, -, -, -, hq, -⟩ := hkind c hc
      exact hq)
    (fun c hc => by
      obtain ⟨l, hl, hlc, -, hkk, -, hm⟩ := hkind c hc
      obtain ⟨htop, hspec, -, -⟩ := (hk l hl).kind_facts hlc
      rw [hkk]
      exact ⟨htop, hspec _ hm⟩)
    hT hwo hTc pre post sa V hV hsep k hx'
  have e := Option.some.inj (hd'.symm.trans hd)
  rw [← e] at hh
  obtain rfl := halts_det hh hh'
  refine ⟨hsp, hkeep, fun x hx hcs hw => hregs x hx hw fun f hf => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hf
  obtain ⟨l, hl, -, -, hkk, -⟩ := hkind c hc
  rw [hkk]
  exact kernelKind_clob_calleeSaved c (hsaved l hl) hcs

end Back

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRegs
