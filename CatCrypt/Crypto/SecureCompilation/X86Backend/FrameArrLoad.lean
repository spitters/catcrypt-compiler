/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeakPhys

/-!
# The pointer load of a frame array

The pointer load of a frame array is the address load `LEA:64 d, q` of a frame-array name `q`
(`faB`) that is the slot of an array (`JasminLsemAddrImage.faLoad?`). On the address machine
it writes the frame address of `q` to `d` and accesses no memory. On the name-keyed image
the name `q` holds that address (`ImageAddrSim.frameVal`), so the cast `CASTW_64_64 d, q` at
the tag `.reg (some 64)`, the form of the reload of a base, writes the same word to `d`.

The symbolic step fails on the load, so the register gates `regGateB` and `regGateBW` refuse
it and the width analysis is the same before and after it (`ImageAddrSimW.regGateBW_faLoad`,
`ImageAddrSimW.oneBitAt_succ_faLoad`). The gate with carry chains accepts the load in its
register arm (`ImageAddrSimW.gateAtW`), and `ImageAddrSimW.rel_leaFW` is its step.

## Main results

* `instrLeakA_leaFa`: the address load of a frame-array name has no event.
* `faLoad_relW_of_reload`: `ImageAddrSimW.faLoad_stepW` with the field `reload` at the
  successor gives `ImgRelW` at the successors.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.FrameArrLoad

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemCast
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeakPhys (instrLeakA)

/-! ## The events -/

/-- **The address load of a frame-array name accesses no memory**: it has no event on the
    address machine. -/
theorem instrLeakA_leaFa (frame : String → Option (BitVec 64)) {d q : String}
    (hq : faB q = true) (sa : LstateA) :
    instrLeakA frame (.Lopn [.reg d] "LEA:64" [.reg q], .reg none) sa = [] := by
  simp [instrLeakA, slotMov?, slotCmp?, cellA?, cellParts?_of_faB hq, slotCarry?, slotImm?,
    slotCmov?, LprogAsmPrinter.untagCaret_of_caret_free (by decide : '^' ∉ "LEA:64".toList)]

/-! ## The step -/

section Step

variable {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
  {base : String → BitVec 64} {body : Lcmd}

/-- **The pointer load of a frame array keeps `ImgRelW` where it keeps `reload`**: in the
    setting of `faLoad_stepW`, the field `reload` at the successor of the address machine
    gives `ImgRelW` at the two successors. -/
theorem faLoad_relW_of_reload (hphys : physImgB slotArr body = true) (P : LprogM)
    {s t : LstateMF} {sa : LstateA} {zf : Bool} (hrel : ImgRelW frame slotArr base body s sa zf)
    {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi) {d q : String}
    (hl : faLoad? slotArr bi.li_i = some (d, q)) (hd : frame d = none) {a : BitVec 64}
    (ha : frame q = some a)
    (hqN : q ∈ oneBitAt frame body sa.reg.lpc → q ∉ movlNames body)
    (hs : evalInstrPMemFk true P (.Lopn [.reg d] "CASTW_64_64" [.reg q], .reg (some 64)) s
      = some t)
    (hreload : ∀ b q' a' A n, reloadOf slotArr body (sa.reg.lpc + 1) b = some q' →
      slotArr q' = some (A, n) → frame q' = some a' → frame b = none →
        ((sa.reg.setReg d a).nextPc).lvm b = ⟨64, frameVal sa.mem q' a'⟩) :
    ∃ sa', fstepA frame (normA bi.li_i, .reg none) sa zf = some (sa', t.zf)
      ∧ ImgRelW frame slotArr base body t sa' t.zf := by
  obtain ⟨hst, hpc, hregs, hslots, -, hcf, hof, hwid, hcells, hsaved, hheld, hbits⟩ :=
    faLoad_stepW hphys P hrel hb hl hd ha hqN hs
  exact ⟨_, hst, hpc, hregs, hslots, rfl, hcf, hof, hwid, hcells, hsaved,
    by simpa using hreload, hheld, hbits⟩

end Step

/-- The hypotheses of `faLoad_relW_of_reload`, and with them those of each theorem of the module,
    hold at the one-instruction body `LEA:64 RAX, fa.0.1` for every frame address and memory. -/
example (P : LprogM) (a : BitVec 64) (mem : AMem) :
    ∃ (frame : String → Option (BitVec 64)) (slotArr : String → Option (String × Nat))
      (base : String → BitVec 64) (body : Lcmd) (s t : LstateMF) (sa sa' : LstateA)
      (bi : Linstr) (d q : String),
      body[sa.reg.lpc]? = some bi ∧ faLoad? slotArr bi.li_i = some (d, q)
        ∧ frame d = none ∧ frame q = some a ∧ sa.mem = mem
        ∧ fstepA frame (normA bi.li_i, .reg none) sa s.zf = some (sa', t.zf)
        ∧ ImgRelW frame slotArr base body t sa' t.zf := by
  let frame : String → Option (BitVec 64) := fun q => if q = "fa.0.1" then some a else none
  let slotArr : String → Option (String × Nat) :=
    fun q => if q = "fa.0.1" then some ("A", 1) else none
  let bi : Linstr := ⟨0, .Lopn [.reg "RAX"] "LEA:64" [.reg "fa.0.1"]⟩
  let regs : LstateN := { lvm := fun r => ⟨64, if r = "fa.0.1" then a else 0⟩ }
  let cells : ArrCell := ⟨64, 1, fun j => read64 mem (cellAt a j)⟩
  let s : LstateMF := { prog := { base := { reg := regs, larr := fun _ => cells }, lfn := "f" } }
  let sa : LstateA := { reg := regs, mem := mem }
  have hfa : faB "fa.0.1" = true := by decide +kernel
  have hns : ∀ R, slotArr (slotOfReg R) = none := fun R => by grind [faB_slotOfReg]
  have hl : faLoad? slotArr bi.li_i = some ("RAX", "fa.0.1") := by simp [faLoad?, slotArr, bi, hfa]
  have hphys : physImgB slotArr [bi] = true := by
    simp [physImgB, slotArr, bi, accOkB, slotWriteB, slotMov?]
  have hrel : ImgRelW frame (slotArr) (fun _ => a) [bi] s sa s.zf :=
    { pc := rfl
      regs := fun r _ => Or.inl rfl
      slots := fun q a' h => Or.inl (by grind [frameVal])
      zf := rfl
      cf := rfl
      of := rfl
      wid := fun _ _ _ => rfl
      cells := fun q A n h => by
        obtain rfl : n = 1 := by grind
        refine ⟨_, by simp [LstateM.getArr, s, cells]; rfl, fun j hj => ?_⟩
        grind
      saved := fun k R A n a' _ h _ => by simp [hns R] at h
      reload := fun b q a' A n h => by simp [sa, regs, reloadOf] at h
      held := fun R A n a' _ h _ => by simp [hns R] at h
      bits := fun _ _ _ => Or.inl rfl }
  obtain ⟨sa', hst, hr⟩ := faLoad_relW_of_reload hphys P hrel (bi := bi) rfl hl
    (by simp [frame]) (a := a) (by simp [frame])
    (fun h => by simp [sa, regs, oneBitAt_zero] at h) (eval_cast64 P "RAX" "fa.0.1" s)
    (fun b q a' A n h _ ha' _ => by
      obtain ⟨rfl, rfl⟩ : b = "RAX" ∧ q = "fa.0.1" := by
        simp [sa, regs, bi, reloadOf, slotMov?, faLoadInto?, faLoad?, slotArr, hfa] at h
        grind
      obtain rfl : a = a' := by simpa [frame] using ha'
      simp [frameVal_of_fa hfa])
  exact ⟨frame, slotArr, _, _, s, _, sa, sa', bi, _, _, rfl, hl, by simp [frame],
    by simp [frame], rfl, hst, hr⟩

/-- The separation, the class and the gate with carry chains hold together at the body of
    the pointer load `LEA:64 RAX, fa.0.1` and the return. -/
example :
    ∃ (frame : String → Option (BitVec 64)) (slotArr : String → Option (String × Nat))
      (base : String → BitVec 64) (rsp : BitVec 64) (body : Lcmd),
      ImgSep frame slotArr base rsp ∧ physImgB slotArr body = true
        ∧ imgGateBW frame slotArr body = true
        ∧ ∃ bi ∈ body, faLoad? slotArr bi.li_i = some ("RAX", "fa.0.1") := by
  let frame : String → Option (BitVec 64) := fun q => if q = "fa.0.1" then some 0 else none
  let slotArr : String → Option (String × Nat) :=
    fun q => if q = "fa.0.1" then some ("A", 1) else none
  let bi : Linstr := ⟨0, .Lopn [.reg "RAX"] "LEA:64" [.reg "fa.0.1"]⟩
  let body : Lcmd := [bi, ⟨1, .Lret⟩]
  have hfa : faB "fa.0.1" = true := by decide +kernel
  have hl : faLoad? slotArr bi.li_i = some ("RAX", "fa.0.1") := by
    simp [faLoad?, slotArr, bi, hfa]
  have hg : instrGateBW frame slotArr body 0 bi.li_i = true :=
    instrGateBW_faLoad hl (by decide +kernel) (by simp [frame])
      (by simp [body, bi, JasminLsemStepFrame.dstNames, JasminLsemExportRewrites.opNames])
  have hphys : physImgB slotArr body = true := by
    simp [physImgB, body, bi, slotArr, accOkB, slotWriteB, slotMov?, List.range_succ]
  have hgate : imgGateBW frame slotArr body = true := by
    simpa [imgGateBW, reloadSavedB, DecodePrinted.isRetB, body, bi, slotMov?, List.range_succ]
      using hg
  refine ⟨frame, slotArr, fun _ => 0, 4096, body, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hphys, hgate, bi, List.mem_cons_self, hl⟩
  · grind
  · grind
  · grind
  · grind
  · intro q A n j hq hj
    obtain rfl : j = 0 := by grind
    simp [Disjoint8, DecodePrintedAddr.redW, cellAt, LprogBytes.cmovRedZone]
  · intro r hr
    have hne : r ≠ "fa.0.1" := fun e => by
      subst e
      exact absurd hr (by decide +kernel)
    simp [frame, hne]
  · exact fun q A n h => ⟨0, by grind⟩
  · grind

end CatCrypt.Crypto.SecureCompilation.X86Backend.FrameArrLoad
