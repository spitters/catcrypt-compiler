/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCodeCo
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionCtRun

/-!
# Constant time of a region export with the gate at the frame renaming

`regionWide_bytes_ct_of_frame` is the statement of `regionWide_bytes_ct_of_regionExp` with the
gate `regionCoB` and the check of the events `regionLeakB` taken at the web code and the
returned operands under the frame renaming of the allocation (`regionFrameCode`,
`regionFrameRes`) and the side conditions `regionFrameOkB`. The traced runs of the virtual body
start at the pullback of the entry state along the renaming (`regionVirt_leak_of_entry` and
its web and copy forms); the virtual body at the renamed code is the renamed virtual body, and
constant time and terminating runs transfer along the renaming (`memFCT_hasRuns_map_renRM`),
which gives `RegionVirtCT` at the renamed code (`regionVirtCT_frame`).

## Main results

* `regionVirt_leak_of_entry`: the traced run of the virtual body from any entry state with the
  ABI entry facts and the run of the argument binding.
* `memFCT_hasRuns_map_renRM`: constant time and terminating runs transfer along a renaming.
* `regionVirtCT_frame`: `RegionVirtCT` at the renamed code.
* `regionWide_bytes_ct_of_frame`: the decoded bytes of a body that passes the gate and the
  event check at the renamed code are constant-time.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf movesOf renOf_of_not_mem)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM renOperand
  renLinstrR)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (RenOn RelF RelM RelN
  instrNames opNames CondOK lsemFuelMemF_map_renRM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (lsemFuelMemF LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeak (NoCArr)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc

section EntryLeak

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagNestJoin (runStraightF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf_isLopn movesOf_length)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiEntryM storeAgreesM_of_abi)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFLeak (FRun MemFCT fRun_unique
  lsemFuelMemFLeak instrLeakF_of_lopn lsemFuelMemFLeak_halt lsemFuelMemFLeak_fst)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFLeakLoop (straightLeakFF_quiet
  lsemFuelMemFLeak_segF renEv)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeak (movesOf_quiet
  lsemFuelMemFLeak_map_renRM)
open CatCrypt.Crypto.SecureCompilation.CT (CTLeak)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionCtRun (RegionVirtCT)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg

/-- **The events of the virtual body of a region export from an entry state** `s0`: the
    statement of `regionVirt_leak` at an ABI entry `s0` of `sa` on which the copies of the
    parameter registers change only the program counter. -/
theorem regionVirt_leak_of_entry (Pj : JLeakParams) (σ : AbiLayout) (nm : String → String)
    (fn : String) {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) (hc : p.callFree = true) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ret : Option (String × String))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM)
    (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    {fuel : Nat} {v : Ctxt.Valuation (d := jasminDialect) ts} {μ : List CTLeak}
    (hm : machRun Pj Γ.length fn fuel p Γ.length 0 V = some (v, μ)) {ℓ : List CTLeak}
    (hrun : FRun (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList))
      { prog := { base := s0, lfn := fn }, zf := false } ℓ) :
    ℓ = μ := by
  have hag0 := storeAgreesM_of_abi hV habi
  have hag1 : StoreAgreesM Γ.length Γ.length
      ({ s0 with reg := { s0.reg with lpc := σ.args.length } } : LstateM) V :=
    StoreAgreesM.of_regionFrame (n := 0) rfl hag0
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hlen : (argBind σ nm).length = σ.args.length := by
    simp [argBind, movesOf_length, argPairs]
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨k, t0, hs, hat, -, -⟩ := exportR_leakSim Pj Γ.length fn hp hc Γ.length 0 r hr rfl
    le_rfl (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) (argBind σ nm)
    (movesOf ret.toList) rfl rfl
    (fun l _ => (findLabelMem_eq_none_iff l _).mpr (by rw [labelsOf_of_isLopn hlop]; simp))
    fuel V v μ
    { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
      zf := false }
    hm ⟨rfl, hlen.symm⟩ hag1
  have hF : FRun (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList))
      { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
        zf := false } μ := by
    cases ret with
    | none => exact fRun_of_stepsL hs (halted_of_atPc hat (by simp [singletonProgM, movesOf]))
    | some q =>
        obtain ⟨x, y⟩ := q
        have hmem : ExportRegions.movI y (.reg x) ∈ movesOf [(x, y)] :=
          List.mem_of_getElem? (i := 0) rfl
        have hi : (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf [(x, y)])).body[
            (argBind σ nm).length + r.code.length]? = some (ExportRegions.movI y (.reg x)) := by
          change (argBind σ nm ++ r.code ++ movesOf [(x, y)])[_]? = _
          rw [← List.length_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        obtain ⟨t1, hs1, hat1, -, -⟩ := steps_movReg (dst := y) (src := x) hat hi
        have h1 := stepsL_one hat hi hs1
        rw [instrLeakF_of_lopn (movesOf_isLopn _ _ hmem), movesOf_quiet _ _ hmem] at h1
        have := fRun_of_stepsL (hs.trans h1)
          (halted_of_atPc hat1 (by simp [singletonProgM, movesOf, Nat.add_assoc]))
        rwa [List.append_nil] at this
  obtain ⟨f, t, hf⟩ := hF
  refine fRun_unique hrun ⟨(argBind σ nm).length + f, t, ?_⟩
  rw [lsemFuelMemFLeak_segF _ fn rfl (argBind σ nm) s0 false f _ hlop
    (fun j hj => by
      rw [habi.pc]
      change (argBind σ nm ++ r.code ++ movesOf ret.toList)[0 + j]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hj]) hpre, hf,
    straightLeakFF_quiet (argBind σ nm) (movesOf_quiet _)]
  rfl

/-- **The traced steps of the webs of a region export from an entry state** `s0`: the
    statement of `regionVirt_stepsL_webs` at an ABI entry `s0` of `sa`. -/
theorem regionVirt_stepsL_webs_of_entry (Pj : JLeakParams) (σ : AbiLayout)
    (nm : String → String) (fn : String) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    {p : NFProg jasminDialect Γ ts} (hp : RegionExportable p) (hc : p.callFree = true)
    {r : Exported} (hr : exportR Γ.length fn p Γ.length 0 = some r) (post : List LinstrRM)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM)
    (habi : AbiEntryM σ sa s0)
    {fuel : Nat} {v : Ctxt.Valuation (d := jasminDialect) ts} {μ : List CTLeak}
    (hm : machRun Pj Γ.length fn fuel p Γ.length 0 V = some (v, μ))
    {aa : String → Nat → Option Nat} {ao : String → Option Nat} {w : Nat → String → String}
    {Lw : Nat → List String} {obs : List String}
    (hw : X86Backend.ArrWebs.webB w r.code Lw obs aa ao = true)
    (hx : X86Backend.ArrWebsLeak.webLeakB w ao r.code = true) :
    ∃ (f n : Nat) (t t' : LstateMF) (g : List CTLeak),
      lsemFuelMemFLeak (singletonProgM fn r.code) f
          { prog := { base := s0, lfn := fn }, zf := false } = some (t, μ)
      ∧ X86Backend.ImageLoopWLeak.GTr (X86Backend.ArrWebsLeak.webG w ao r.code)
          (singletonProgM fn r.code) { prog := { base := s0, lfn := fn }, zf := false } g
      ∧ StepsL (singletonProgM fn (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ post))
          n
          { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
            zf := false } t' g
      ∧ atPc (singletonProgM fn (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ post))
          (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code).length t'
      ∧ ResAgrees Γ.length r.depth t.prog.base r.res v
      ∧ RegionFrame Γ.length 0 s0 t.prog.base
      ∧ ∀ x ∈ obs, t'.prog.base.larr x = t.prog.base.larr x := by
  have hag0 := storeAgreesM_of_abi hV habi
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨k, t, hs, hat, hres, hfrm⟩ := exportR_leakSim Pj Γ.length fn hp hc Γ.length 0 r hr
    rfl le_rfl (singletonProgM fn r.code) [] [] rfl (by simp [singletonProgM])
    (fun l _ => rfl) fuel V v μ { prog := { base := s0, lfn := fn }, zf := false }
    hm ⟨rfl, habi.pc⟩ hag0
  have ht : lsemFuelMemFLeak (singletonProgM fn r.code) (k + 0)
      { prog := { base := s0, lfn := fn }, zf := false } = some (t, μ) := by
    rw [lsemFuelMemFLeak_stepsL 0 hs, lsemFuelMemFLeak_halt _ 0 t
      (halted_of_atPc hat (by simp [singletonProgM]))]
    simp
  obtain ⟨t'', g, hw', hG, hRt, -, hlt⟩ := X86Backend.ArrWebsLeak.lsemFuelMemFLeak_webs_entry
    (fn := fn) (s := { prog := { base := s0, lfn := fn }, zf := false })
    (s' := { prog := { base := s0, lfn := fn }, zf := false })
    hw hx (k + 0) rfl habi.pc ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ rfl rfl ht
  obtain ⟨n, hn⟩ := stepsL_of_lsemFuelMemFLeak _ _ hw'
  have hrel := stepsL_relocate fn (pre := argBind σ nm) post
    (fun l _ _ => (findLabelMem_eq_none_iff l _).mpr (by rw [labelsOf_of_isLopn hlop]; simp)) hn
  rw [shiftPc_argBind_of_entry habi] at hrel
  have hfn : t''.prog.lfn = fn := LprogCallCut.fnStable_x86Isa.lsemFuelMemF_lfn _ _ _ _
    (by rw [X86Backend.X86Isa.x86Isa_lsemFuelMemF, ← lsemFuelMemFLeak_fst, hw']; rfl)
  have hpc : t''.prog.base.lpc = (X86Backend.ArrWebs.webRen w ao r.code).length := by
    rw [X86Backend.ImageCoalesceCfg.coRel_lpc hRt, hlt]; simp [X86Backend.ArrWebs.webRen]
  exact ⟨k + 0, n, t, _, g, ht, hG, hrel,
    ⟨hfn, by rw [Ascent.IsaCall.shiftPc_lpc, hpc, List.length_append]⟩, hres, hfrm,
    fun x hx => hRt.arr x hx⟩

/-- **The events of the virtual body of the webs of a region export from an entry state**
    `s0`: the statement of `regionVirt_leak_webs` at an ABI entry `s0` of `sa` on which the
    copies of the parameter registers change only the program counter. -/
theorem regionVirt_leak_webs_of_entry (Pj : JLeakParams) (σ : AbiLayout)
    (nm : String → String) (fn : String) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    {p : NFProg jasminDialect Γ ts} (hp : RegionExportable p) (hc : p.callFree = true)
    {r : Exported} (hr : exportR Γ.length fn p Γ.length 0 = some r)
    (ret : Option (String × String)) (sa : AState) (V : Ctxt.Valuation Γ)
    (hV : AbiValOf σ sa V) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    {fuel : Nat} {v : Ctxt.Valuation (d := jasminDialect) ts} {μ : List CTLeak}
    (hm : machRun Pj Γ.length fn fuel p Γ.length 0 V = some (v, μ))
    {aa : String → Nat → Option Nat} {ao : String → Option Nat} {w : Nat → String → String}
    {Lw : Nat → List String} {obs : List String}
    (hw : X86Backend.ArrWebs.webB w r.code Lw obs aa ao = true)
    (hx : X86Backend.ArrWebsLeak.webLeakB w ao r.code = true) {ℓ : List CTLeak}
    (hrun : FRun (singletonProgM fn
        (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ movesOf ret.toList))
      { prog := { base := s0, lfn := fn }, zf := false } ℓ) :
    ∃ (f : Nat) (t : LstateMF),
      lsemFuelMemFLeak (singletonProgM fn r.code) f
          { prog := { base := s0, lfn := fn }, zf := false } = some (t, μ)
      ∧ X86Backend.ImageLoopWLeak.GTr (X86Backend.ArrWebsLeak.webG w ao r.code)
          (singletonProgM fn r.code) { prog := { base := s0, lfn := fn }, zf := false } ℓ := by
  obtain ⟨f, n, t, t', g, ht, hG, hs, hat, -, -, -⟩ := regionVirt_stepsL_webs_of_entry Pj σ nm
    fn hp hc hr (movesOf ret.toList) sa V hV s0 habi hm hw hx
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  have hF : FRun (singletonProgM fn
        (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ movesOf ret.toList))
      { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
        zf := false } g := by
    cases ret with
    | none => exact fRun_of_stepsL hs (halted_of_atPc hat (by simp [singletonProgM, movesOf]))
    | some q =>
        obtain ⟨x, y⟩ := q
        have hmem : ExportRegions.movI y (.reg x) ∈ movesOf [(x, y)] :=
          List.mem_of_getElem? (i := 0) rfl
        have hi : (singletonProgM fn (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code
            ++ movesOf [(x, y)])).body[
              (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code).length]?
            = some (ExportRegions.movI y (.reg x)) := by
          change (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code
            ++ movesOf [(x, y)])[_]? = _
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
        obtain ⟨t1, hs1, hat1, -, -⟩ := steps_movReg (dst := y) (src := x) hat hi
        have h1 := stepsL_one hat hi hs1
        rw [instrLeakF_of_lopn (movesOf_isLopn _ _ hmem), movesOf_quiet _ _ hmem] at h1
        have := fRun_of_stepsL (hs.trans h1)
          (halted_of_atPc hat1 (by simp [singletonProgM, movesOf]; omega))
        rwa [List.append_nil] at this
  obtain ⟨f', u, hf⟩ := hF
  refine ⟨f, t, ht, ?_⟩
  rw [fRun_unique hrun ⟨(argBind σ nm).length + f', u, ?_⟩]
  · exact hG
  rw [lsemFuelMemFLeak_segF _ fn rfl (argBind σ nm) s0 false f' _ hlop
    (fun j hj => by
      rw [habi.pc]
      change (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ movesOf ret.toList)[0 + j]?
        = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hj]) hpre, hf,
    straightLeakFF_quiet (argBind σ nm) (movesOf_quiet _)]
  rfl

/-- **The events of the virtual body of a region export with a result copy from an entry
    state** `s0`: the statement of `regionVirt_leak_copy` at an ABI entry `s0` of `sa` on
    which the copies of the parameter registers change only the program counter. -/
theorem regionVirt_leak_copy_of_entry (Pj : JLeakParams) (σ : AbiLayout)
    (nm : String → String) (fn : String) {Γ : Ctxt jasminDialect} {m : Nat}
    {p : NFProg jasminDialect Γ [.stackArr 64 m]} (hp : RegionExportable p)
    (hc : p.callFree = true) {r : Exported} (hr : exportR Γ.length fn p Γ.length 0 = some r)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM)
    (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    {fuel : Nat} {v : Ctxt.Valuation (d := jasminDialect) [.stackArr 64 m]} {μ : List CTLeak}
    (hmr : machRun Pj Γ.length fn fuel p Γ.length 0 V = some (v, μ)) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) {ℓ : List CTLeak}
    (hrun : FRun (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m))
      { prog := { base := s0, lfn := fn }, zf := false } ℓ) :
    ℓ = μ ++ resCopyLeak src D m := by
  have hag0 := storeAgreesM_of_abi hV habi
  have hag1 : StoreAgreesM Γ.length Γ.length
      ({ s0 with reg := { s0.reg with lpc := σ.args.length } } : LstateM) V :=
    StoreAgreesM.of_regionFrame (n := 0) rfl hag0
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hlen : (argBind σ nm).length = σ.args.length := by
    simp [argBind, movesOf_length, argPairs]
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨k, t0, hs, hat, hres, hfrm⟩ := exportR_leakSim Pj Γ.length fn hp hc Γ.length 0 r hr
    rfl le_rfl (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m))
    (argBind σ nm) (resCopyCode src D m) rfl rfl
    (fun l _ => (findLabelMem_eq_none_iff l _).mpr (by rw [labelsOf_of_isLopn hlop]; simp))
    fuel V v μ
    { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
      zf := false }
    hmr ⟨rfl, hlen.symm⟩ hag1
  obtain ⟨op, hop, harr⟩ := hres.decodeArrM_single
  have harr' : t0.prog.base.getArr src 64 m = some (Ctxt.Var.lookup (d := jasminDialect)
      (Γ := [.stackArr 64 m]) (t := .stackArr 64 m) .here v) := by
    rw [← hsrc op hop]; exact harr
  obtain ⟨a0, hD0⟩ : ∃ a0, t0.prog.base.getArr D 64 m = some a0 := by
    obtain ⟨j, a, hj, hk, rfl⟩ := hD
    rw [hfrm.2 (argName j) 64 m (fun i _ => (JasminLsemSimulation.regName_ne_argName i j).symm)
      (fun l _ => (JasminLsemExportTransfer.loopCtr_ne_argName l j).symm)]
    exact ⟨_, habi.arr j a m hj hk⟩
  obtain ⟨u, hsu, hatu, -⟩ := steps_resCopy
    (P := singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m)) hm
    (argBind σ nm ++ r.code) [] t0 (by simp [singletonProgM])
    (by rw [List.length_append]; exact hat) harr' hD0 hfr
  have hF := fRun_of_stepsL (hs.trans hsu) (halted_of_atPc hatu (by
    simp [singletonProgM, resCopyCode, List.length_flatMap, resCopyStep]; omega))
  obtain ⟨f, t, hf⟩ := hF
  refine fRun_unique hrun ⟨(argBind σ nm).length + f, t, ?_⟩
  rw [lsemFuelMemFLeak_segF _ fn rfl (argBind σ nm) s0 false f _ hlop
    (fun j hj => by
      rw [habi.pc]
      change (argBind σ nm ++ r.code ++ resCopyCode src D m)[0 + j]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hj]) hpre, hf,
    straightLeakFF_quiet (argBind σ nm) (movesOf_quiet _)]
  rfl

/-- **The events of the virtual body of the webs of a region export with a result copy from
    an entry state** `s0`: the statement of `regionVirt_leak_copy_webs` at an ABI entry `s0`
    of `sa` on which the copies of the parameter registers change only the program
    counter. -/
theorem regionVirt_leak_copy_webs_of_entry (Pj : JLeakParams) (σ : AbiLayout)
    (nm : String → String) (fn : String) {Γ : Ctxt jasminDialect} {m : Nat}
    {p : NFProg jasminDialect Γ [.stackArr 64 m]} (hp : RegionExportable p)
    (hc : p.callFree = true) {r : Exported} (hr : exportR Γ.length fn p Γ.length 0 = some r)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM)
    (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    {fuel : Nat} {v : Ctxt.Valuation (d := jasminDialect) [.stackArr 64 m]} {μ : List CTLeak}
    (hmr : machRun Pj Γ.length fn fuel p Γ.length 0 V = some (v, μ)) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1))
    {aa : String → Nat → Option Nat} {ao : String → Option Nat} {w : Nat → String → String}
    {Lw : Nat → List String} {obs : List String}
    (hw : X86Backend.ArrWebs.webB w r.code Lw obs aa ao = true)
    (hx : X86Backend.ArrWebsLeak.webLeakB w ao r.code = true)
    (hsO : ∀ op, r.res = [op] → operandName op ∈ obs) (hDO : D ∈ obs) {ℓ : List CTLeak}
    (hrun : FRun (singletonProgM fn
        (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ resCopyCode src D m))
      { prog := { base := s0, lfn := fn }, zf := false } ℓ) :
    ∃ (f : Nat) (t : LstateMF) (g : List CTLeak),
      lsemFuelMemFLeak (singletonProgM fn r.code) f
          { prog := { base := s0, lfn := fn }, zf := false } = some (t, μ)
      ∧ X86Backend.ImageLoopWLeak.GTr (X86Backend.ArrWebsLeak.webG w ao r.code)
          (singletonProgM fn r.code) { prog := { base := s0, lfn := fn }, zf := false } g
      ∧ ℓ = g ++ resCopyLeak src D m := by
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨f, n, t, t0, g, ht, hG, hs, hat, hres, hfrm, harrO⟩ := regionVirt_stepsL_webs_of_entry
    Pj σ nm fn hp hc hr (resCopyCode src D m) sa V hV s0 habi hmr hw hx
  obtain ⟨op, hop, harr⟩ := hres.decodeArrM_single
  have hget : ∀ x ∈ obs, ∀ w' n', t0.prog.base.getArr x w' n' = t.prog.base.getArr x w' n' := by
    intro x hx w' n'
    unfold JasminLsemMem.LstateM.getArr
    rw [harrO x hx]
  have harr' : t0.prog.base.getArr src 64 m = some (Ctxt.Var.lookup (d := jasminDialect)
      (Γ := [.stackArr 64 m]) (t := .stackArr 64 m) .here v) := by
    rw [← hsrc op hop, hget _ (hsO op hop)]; exact harr
  obtain ⟨a0, hD0⟩ : ∃ a0, t0.prog.base.getArr D 64 m = some a0 := by
    rw [hget D hDO]
    obtain ⟨j, a, hj, hk, rfl⟩ := hD
    rw [hfrm.2 (argName j) 64 m (fun i _ => (JasminLsemSimulation.regName_ne_argName i j).symm)
      (fun l _ => (JasminLsemExportTransfer.loopCtr_ne_argName l j).symm)]
    exact ⟨_, habi.arr j a m hj hk⟩
  obtain ⟨u, hsu, hatu, -⟩ := steps_resCopy
    (P := singletonProgM fn
      (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code ++ resCopyCode src D m)) hm
    (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code) [] t0 (by simp [singletonProgM])
    hat harr' hD0 hfr
  have hF := fRun_of_stepsL (hs.trans hsu) (halted_of_atPc hatu (by
    simp [singletonProgM, resCopyCode, List.length_flatMap, resCopyStep]; omega))
  obtain ⟨f', u', hf⟩ := hF
  refine ⟨f, t, g, ht, hG, fRun_unique hrun ⟨(argBind σ nm).length + f', u', ?_⟩⟩
  rw [lsemFuelMemFLeak_segF _ fn rfl (argBind σ nm) s0 false f' _ hlop
    (fun j hj => by
      rw [habi.pc]
      change (argBind σ nm ++ X86Backend.ArrWebs.webRen w ao r.code
        ++ resCopyCode src D m)[0 + j]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hj]) hpre, hf,
    straightLeakFF_quiet (argBind σ nm) (movesOf_quiet _)]
  rfl

/-- The pairs of the pullbacks along `τ` of the pairs of states that `Pub` relates. -/
def PullPub (τ : String → String) (Pub : LstateMF → LstateMF → Prop) (a b : LstateMF) : Prop :=
  ∃ s₁ s₂, Pub s₁ s₂ ∧ a = pullF τ s₁ ∧ b = pullF τ s₂

/-- **Constant time of a renamed body from constant time at the pullbacks.** For a renaming
    `τ` usable on `N` and a body `B` whose instructions mention names of `N` only, branch on
    the zero flag only and have no compile-time array operand: when `B` is constant time and
    has terminating traced runs between the pullbacks along `τ` of the states `Pub` relates,
    the renamed body is constant time and has terminating traced runs between the states
    `Pub` relates (`lsemFuelMemFLeak_map_renRM`). -/
theorem memFCT_hasRuns_map_renRM {τ : String → String} {N : String → Prop} (hτ : RenOn τ N)
    (fn : String) {B : List LinstrRM} (hn : ∀ i ∈ B, ∀ n ∈ instrNames i.1, N n)
    (hc : ∀ i ∈ B, CondOK i) (ha : ∀ i ∈ B, NoCArr i.1) {Pub : LstateMF → LstateMF → Prop}
    (hct : MemFCT (singletonProgM fn B) (PullPub τ Pub))
    (hrun : HasRuns (singletonProgM fn B) (PullPub τ Pub)) :
    MemFCT (singletonProgM fn (B.map (renRM τ))) Pub
      ∧ HasRuns (singletonProgM fn (B.map (renRM τ))) Pub := by
  have hT : ∀ s ℓ0, FRun (singletonProgM fn B) (pullF τ s) ℓ0 →
      FRun (singletonProgM fn (B.map (renRM τ))) s (ℓ0.map (renEv τ)) := by
    rintro s ℓ0 ⟨k, t, h⟩
    obtain ⟨t', h', -⟩ := lsemFuelMemFLeak_map_renRM hτ fn B hn hc ha k (relF_pullF τ N s) h
    exact ⟨k, t', h'⟩
  refine ⟨fun s₁ s₂ ℓ₁ ℓ₂ hp r₁ r₂ => ?_, fun s₁ s₂ hp => ?_⟩
  · obtain ⟨⟨ℓa, ha1⟩, ℓb, hb1⟩ := hrun _ _ ⟨s₁, s₂, hp, rfl, rfl⟩
    rw [fRun_unique r₁ (hT s₁ ℓa ha1), fRun_unique r₂ (hT s₂ ℓb hb1),
      hct _ _ ℓa ℓb ⟨s₁, s₂, hp, rfl, rfl⟩ ha1 hb1]
  · obtain ⟨⟨ℓa, ha1⟩, ℓb, hb1⟩ := hrun _ _ ⟨s₁, s₂, hp, rfl, rfl⟩
    exact ⟨⟨_, hT s₁ ℓa ha1⟩, _, hT s₂ ℓb hb1⟩

/-- At valuations equal on the public positions, a program constant time at the source events
    that denotes at the first valuation denotes at the second. -/
theorem denote_isSome_of_pub (Pj : JLeakParams) {σ : AbiLayout} {fuel : Nat}
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {sa₁ sa₂ : AState} {V₁ V₂ : Ctxt.Valuation Γ} (hpub : PubEqV L V₁ V₂)
    (hV₁ : AbiValOf σ sa₁ V₁) (hV₂ : AbiValOf σ sa₂ V₂) (R₁ : σ.Regions sa₁)
    (R₂ : σ.Regions sa₂) (P₁ : Pre sa₁) (P₂ : Pre sa₂)
    (hden : (p.denoteAt CallEnv.empty fuel V₁).isSome = true) :
    (p.denoteAt CallEnv.empty fuel V₂).isSome = true := by
  obtain ⟨x, h₁⟩ := leakRun_eq_some_of_denote Pj fuel p V₁ hden
  have hnf := hct V₁ V₂ ⟨sa₁, R₁, P₁, hV₁⟩ ⟨sa₂, R₂, P₂, hV₂⟩ hpub
  rw [h₁] at hnf
  rw [← NFProg.leakRun_fst (jLeakModel Pj) fuel p V₂]
  cases h₂ : NFProg.leakRun (jLeakModel Pj) fuel p V₂ with
  | none => rw [h₂] at hnf; cases hnf
  | some y => rfl

/-- **Constant time of the virtual body of an exported code at the pullbacks of the entry
    states**: `regionVirt_memFCT_of_regionExp` between the pullbacks along `τ` of the states
    `RegionVirtPub` relates, for a `τ` that fixes the argument names and the names of the
    argument binding. -/
theorem regionVirt_pull_memFCT (Pj : JLeakParams) (σ : AbiLayout) (nm : String → String)
    (fn : String) (fuel : Nat) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    {p : NFProg jasminDialect Γ ts} (hp : RegionExportable p) (hc : p.callFree = true)
    {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {ex : List String} {r : Exported} (hr : RegionExp fn p ex r)
    (hx : RegionWebsLeak fn p ex r) (ret : Option (String × String))
    (fr : AState → String → Option (BitVec 64)) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j) {τ : String → String}
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n) :
    MemFCT (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList))
      (PullPub τ (RegionVirtPub σ nm fn fuel p L Pre fr un)) := by
  rintro _ _ ℓ₁ ℓ₂ ⟨_, _, ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, S₁, S₂, R₁, R₂, P₁, P₂,
    rfl, rfl, hden⟩, rfl, rfl⟩ r₁ r₂
  have habi₁ := abiEntryM_pullM (sa := sa₁) hτa (entryV_abiEntry (un := un) E₁.argF E₁.argG hU)
  have habi₂ := abiEntryM_pullM (sa := sa₂) hτa (entryV_abiEntry (un := un) E₂.argF E₂.argG hU)
  have hpre₁ := argBind_pull_entryV (un := un) E₁.argF E₁.argG S₁ hτb
  have hpre₂ := argBind_pull_entryV (un := un) E₂.argF E₂.argG S₂ hτb
  obtain ⟨⟨v₁, t₁⟩, h₁⟩ := leakRun_eq_some_of_denote Pj fuel p V₁ hden
  have hnf := hct V₁ V₂ ⟨sa₁, R₁, P₁, hV₁⟩ ⟨sa₂, R₂, P₂, hV₂⟩ hpub
  rw [h₁] at hnf
  cases h₂ : NFProg.leakRun (jLeakModel Pj) fuel p V₂ with
  | none => rw [h₂] at hnf; cases hnf
  | some x₂ =>
      obtain ⟨v₂, t₂⟩ := x₂
      rw [h₂] at hnf
      obtain rfl : t₁ = t₂ := Option.some.inj hnf
      obtain ⟨-, -, μ, m₁, m₂⟩ :=
        machRun_of_leakRun Pj Γ.length fn fuel hp hc Γ.length 0 V₁ V₂ v₁ v₂ t₁ t₁ [] [] h₁ h₂
          rfl
      obtain ⟨r0, hr0, rfl | ⟨w, Lw, hw, hwx, rfl⟩⟩ := regionExp_webs_cases hr hx
      · rw [regionVirt_leak_of_entry Pj σ nm fn hp hc hr0 ret sa₁ V₁ hV₁ _ habi₁ hpre₁ m₁ r₁,
          regionVirt_leak_of_entry Pj σ nm fn hp hc hr0 ret sa₂ V₂ hV₂ _ habi₂ hpre₂ m₂ r₂]
      · obtain ⟨f₁, u₁, k₁, hG₁⟩ := regionVirt_leak_webs_of_entry Pj σ nm fn hp hc hr0 ret sa₁
          V₁ hV₁ _ habi₁ hpre₁ m₁ hw hwx r₁
        obtain ⟨f₂, u₂, k₂, hG₂⟩ := regionVirt_leak_webs_of_entry Pj σ nm fn hp hc hr0 ret sa₂
          V₂ hV₂ _ habi₂ hpre₂ m₂ hw hwx r₂
        exact X86Backend.ImageLoopWLeak.gTr_eq _ fn _ f₁ _ u₁ _ k₁ f₂ _ u₂ k₂ rfl rfl
          (habi₁.pc.trans habi₂.pc.symm) _ _ hG₁ hG₂

/-- **The pullbacks of the entry states have terminating runs** of the virtual body of an
    exported code: `regionVirtPub_simPub_of_regionExp` at the pullbacks along `τ` of the states
    `RegionVirtPub` relates (`regionVirt_run_pull`). -/
theorem regionVirt_pull_hasRuns (Pj : JLeakParams) (σ : AbiLayout) (nm : String → String)
    (fn : String) (fuel : Nat) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    {p : NFProg jasminDialect Γ ts} (hp : RegionExportable p) {L : Labels Γ}
    {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {ex : List String} {r : Exported} (hr : RegionExp fn p ex r)
    (ret : Option (String × String))
    (fr : AState → String → Option (BitVec 64)) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j) {τ : String → String}
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n) :
    HasRuns (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList))
      (PullPub τ (RegionVirtPub σ nm fn fuel p L Pre fr un)) := by
  have hrun : ∀ (sa : AState) (V : Ctxt.Valuation Γ), AbiValOf σ sa V →
      EntryFacts σ nm (fr sa) → ArgSrc σ nm (fr sa) sa →
      (p.denoteAt CallEnv.empty fuel V).isSome = true →
      ∃ ℓ, FRun (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList))
        (pullF τ { prog := { base := entryV σ (fr sa) sa un, lfn := fn }, zf := false }) ℓ := by
    intro sa V hV E hS hden
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hden
    obtain ⟨k, t, -, -, hk, -⟩ :=
      regionVirt_run_pull σ nm fn hp hr ret E un hU τ hτa hτb sa V hV hS fuel v hv
    exact fRun_of_lsemFuelMemF hk
  rintro _ _ ⟨_, _, ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, S₁, S₂, R₁, R₂, P₁, P₂,
    rfl, rfl, hden⟩, rfl, rfl⟩
  exact ⟨hrun sa₁ V₁ hV₁ E₁ S₁ hden, hrun sa₂ V₂ hV₂ E₂ S₂
    (denote_isSome_of_pub Pj hct hpub hV₁ hV₂ R₁ R₂ P₁ P₂ hden)⟩

/-- **Constant time of the virtual body of an exported code with a result copy at the
    pullbacks of the entry states**: `regionVirt_memFCT_copy_of_regionExp` between the
    pullbacks along `τ` of the states `RegionVirtPub` relates, for a `τ` that fixes the
    argument names and the names of the argument binding. -/
theorem regionVirt_pull_memFCT_copy (Pj : JLeakParams) (σ : AbiLayout) (nm : String → String)
    (fn : String) (fuel : Nat) {Γ : Ctxt jasminDialect} {m : Nat}
    {p : NFProg jasminDialect Γ [.stackArr 64 m]} (hp : RegionExportable p)
    (hc : p.callFree = true) {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {ex : List String} {r : Exported} (hr : RegionExp fn p ex r)
    (hx : RegionWebsLeak fn p ex r)
    (fr : AState → String → Option (BitVec 64)) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j) {τ : String → String}
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j) (hDex : D ∈ ex)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) :
    MemFCT (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m))
      (PullPub τ (RegionVirtPub σ nm fn fuel p L Pre fr un)) := by
  rintro _ _ ℓ₁ ℓ₂ ⟨_, _, ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, S₁, S₂, R₁, R₂, P₁, P₂,
    rfl, rfl, hden⟩, rfl, rfl⟩ r₁ r₂
  have habi₁ := abiEntryM_pullM (sa := sa₁) hτa (entryV_abiEntry (un := un) E₁.argF E₁.argG hU)
  have habi₂ := abiEntryM_pullM (sa := sa₂) hτa (entryV_abiEntry (un := un) E₂.argF E₂.argG hU)
  have hpre₁ := argBind_pull_entryV (un := un) E₁.argF E₁.argG S₁ hτb
  have hpre₂ := argBind_pull_entryV (un := un) E₂.argF E₂.argG S₂ hτb
  obtain ⟨⟨v₁, t₁⟩, h₁⟩ := leakRun_eq_some_of_denote Pj fuel p V₁ hden
  have hnf := hct V₁ V₂ ⟨sa₁, R₁, P₁, hV₁⟩ ⟨sa₂, R₂, P₂, hV₂⟩ hpub
  rw [h₁] at hnf
  cases h₂ : NFProg.leakRun (jLeakModel Pj) fuel p V₂ with
  | none => rw [h₂] at hnf; cases hnf
  | some x₂ =>
      obtain ⟨v₂, t₂⟩ := x₂
      rw [h₂] at hnf
      obtain rfl : t₁ = t₂ := Option.some.inj hnf
      obtain ⟨-, -, μ, m₁, m₂⟩ :=
        machRun_of_leakRun Pj Γ.length fn fuel hp hc Γ.length 0 V₁ V₂ v₁ v₂ t₁ t₁ [] [] h₁ h₂
          rfl
      obtain ⟨r0, hr0, rfl | ⟨w, Lw, hw, hwx, rfl⟩⟩ := regionExp_webs_cases hr hx
      · rw [regionVirt_leak_copy_of_entry Pj σ nm fn hp hc hr0 sa₁ V₁ hV₁ _ habi₁ hpre₁ m₁ hsrc
            hD hm hfr r₁,
          regionVirt_leak_copy_of_entry Pj σ nm fn hp hc hr0 sa₂ V₂ hV₂ _ habi₂ hpre₂ m₂ hsrc
            hD hm hfr r₂]
      · have hsO : ∀ op, r0.res = [op] → operandName op ∈ regionWebsObs ex r0 := fun op h => by
          simp [regionWebsObs, h]
        have hDO : D ∈ regionWebsObs ex r0 := List.mem_append_right _ hDex
        obtain ⟨f₁, u₁, g₁, k₁, hG₁, rfl⟩ := regionVirt_leak_copy_webs_of_entry Pj σ nm fn hp hc
          hr0 sa₁ V₁ hV₁ _ habi₁ hpre₁ m₁ hsrc hD hm hfr hw hwx hsO hDO r₁
        obtain ⟨f₂, u₂, g₂, k₂, hG₂, rfl⟩ := regionVirt_leak_copy_webs_of_entry Pj σ nm fn hp hc
          hr0 sa₂ V₂ hV₂ _ habi₂ hpre₂ m₂ hsrc hD hm hfr hw hwx hsO hDO r₂
        rw [X86Backend.ImageLoopWLeak.gTr_eq _ fn _ f₁ _ u₁ _ k₁ f₂ _ u₂ k₂ rfl rfl
          (habi₁.pc.trans habi₂.pc.symm) _ _ hG₁ hG₂]

/-- **The pullbacks of the entry states have terminating runs** of the virtual body of an
    exported code with a result copy (`regionVirt_run_copy_of_regionExp_of_entry`). -/
theorem regionVirt_pull_hasRuns_copy (Pj : JLeakParams) (σ : AbiLayout) (nm : String → String)
    (fn : String) (fuel : Nat) {Γ : Ctxt jasminDialect} {m : Nat}
    {p : NFProg jasminDialect Γ [.stackArr 64 m]} (hp : RegionExportable p) {L : Labels Γ}
    {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {ex : List String} {r : Exported} (hr : RegionExp fn p ex r)
    (fr : AState → String → Option (BitVec 64)) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j) {τ : String → String}
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j) (hDex : D ∈ ex)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) :
    HasRuns (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m))
      (PullPub τ (RegionVirtPub σ nm fn fuel p L Pre fr un)) := by
  have hrun : ∀ (sa : AState) (V : Ctxt.Valuation Γ), AbiValOf σ sa V →
      EntryFacts σ nm (fr sa) → ArgSrc σ nm (fr sa) sa →
      (p.denoteAt CallEnv.empty fuel V).isSome = true →
      ∃ ℓ, FRun (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m))
        (pullF τ { prog := { base := entryV σ (fr sa) sa un, lfn := fn }, zf := false }) ℓ := by
    intro sa V hV E hS hden
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hden
    obtain ⟨k, t, hk, -⟩ := regionVirt_run_copy_of_regionExp_of_entry σ nm fn hp hr sa V hV
      _ (abiEntryM_pullM hτa (entryV_abiEntry (un := un) E.argF E.argG hU))
      (argBind_pull_entryV E.argF E.argG hS hτb) fuel v hv hsrc hD hDex hm hfr
    exact fRun_of_lsemFuelMemF hk
  rintro _ _ ⟨_, _, ⟨sa₁, sa₂, V₁, V₂, hpub, hV₁, hV₂, E₁, E₂, S₁, S₂, R₁, R₂, P₁, P₂,
    rfl, rfl, hden⟩, rfl, rfl⟩
  exact ⟨hrun sa₁ V₁ hV₁ E₁ S₁ hden, hrun sa₂ V₂ hV₂ E₂ S₂
    (denote_isSome_of_pub Pj hct hpub hV₁ hV₂ R₁ R₂ P₁ P₂ hden)⟩

/-- **The virtual body at the frame renaming is constant time.** Under the facts `FrameOk` of
    the frame renaming at `roots`, the code and the returned operands of an exported code `r`
    that passes the event check `RegionWebsLeak`, renamed by `frameRen roots`, satisfy
    `RegionVirtCT`: the virtual body at the renamed code is the renamed virtual body of `r`,
    which is constant time and has terminating runs between the pullbacks of the entry states
    (`regionVirt_pull_memFCT`, `regionVirt_pull_hasRuns` and their copy forms), transferred
    along the renaming by `memFCT_hasRuns_map_renRM`. -/
theorem regionVirtCT_frame (Pj : JLeakParams) {σ : AbiLayout} (fn : String) (fuel : Nat)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) (hc : p.callFree = true) {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {r : Exported} (hr : RegionExp fn p (regionWebsEx σ exportReg) r)
    (hx : RegionWebsLeak fn p (regionWebsEx σ exportReg) r) {roots : List (String × Nat)}
    (F : FrameOk σ roots t r) :
    RegionVirtCT σ exportReg fn fuel p L Pre t (r.code.map (renRM (frameRen roots)))
      (r.res.map (renOperand (frameRen roots))) := by
  intro fr un hU
  have hτ := F.ren
  have hτa : ∀ j, j < σ.args.length → frameRen roots (argName j) = argName j :=
    fun j hj => F.fix _ (by
      simp only [frameFixNames, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
  have hτb : ∀ i ∈ argBind σ exportReg, ∀ n ∈ instrNames i.1, frameRen roots n = n :=
    fun i hi n hn => F.fix _ (by
      simp only [frameFixNames, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inl (Or.inl ⟨i, hi, hn⟩)))
  have hpre : (argBind σ exportReg).map (renRM (frameRen roots)) = argBind σ exportReg :=
    (List.map_congr_left fun i hi => renRM_eq_self (hτb i hi)).trans (List.map_id _)
  cases hcp : regionCopy σ exportReg t none (r.code.map (renRM (frameRen roots)))
      (r.res.map (renOperand (frameRen roots))) with
  | none =>
      have hbody : ∀ i, i ∈ argBind σ exportReg ++ r.code
          ++ movesOf (regionRet σ exportReg t r.res).toList → i ∈ frameBody σ t r :=
        fun i hi => List.mem_append_left _ hi
      have hmoves := regionRet_moves_renRM σ t r.res hτ.fix (fun q hq => F.fix _ (by
        simp only [frameFixNames, List.mem_append, List.mem_map, Option.mem_toList]
        exact Or.inl (Or.inr ⟨q, hq, rfl⟩)))
      have e0 : argBind σ exportReg ++ regionCoCodeN σ exportReg t
          (r.code.map (renRM (frameRen roots))) (r.res.map (renOperand (frameRen roots)))
          = (argBind σ exportReg ++ r.code
            ++ movesOf (regionRet σ exportReg t r.res).toList).map (renRM (frameRen roots)) := by
        rw [List.map_append, List.map_append, hpre, hmoves]
        simp only [regionCoCodeN, hcp, regionCoCode, List.append_assoc]
      rw [e0]
      exact memFCT_hasRuns_map_renRM hτ fn (fun i hi => F.names i (hbody i hi))
        (fun i hi => F.cond i (hbody i hi)) (fun i hi => F.carr i (hbody i hi))
        (regionVirt_pull_memFCT Pj σ exportReg fn fuel hp hc hct hr hx _ fr un hU hτa hτb)
        (regionVirt_pull_hasRuns Pj σ exportReg fn fuel hp hct hr _ fr un hU hτa hτb)
  | some c =>
      obtain ⟨src', D, m⟩ := c
      obtain ⟨-, ht, ⟨op', hop', hsrc'⟩, hD, hm, hfr'⟩ := regionCopy_some hcp
      subst ht
      have hbuf := regionCopy_resBuf hcp
      have hDex := regionCopy_mem_regionWebsEx hcp
      obtain ⟨op, hop, rfl⟩ : ∃ op, r.res = [op] ∧ renOperand (frameRen roots) op = op' := by
        rcases hres : r.res with _ | ⟨o, _ | ⟨o2, l⟩⟩ <;> rw [hres] at hop'
        · simp at hop'
        · exact ⟨o, rfl, (List.cons.inj hop').1⟩
        · simp at hop'
      have hfixC : ∀ x ∈ copyIdx :: copyTmp :: (List.range (m + 1)).map (copyName D),
          x ∈ frameFixNames σ (.stackArr 64 m) r := fun x hx => by
        simp only [frameFixNames, hbuf]
        exact List.mem_append_right _ hx
      have hfx : ∀ x ∈ copyIdx :: copyTmp :: (List.range (m + 1)).map (copyName D),
          frameRen roots x = x := fun x hx => F.fix x (hfixC x hx)
      have hfr : ∀ i, i < m → operandName op ≠ copyName D (i + 1) := by
        intro i hi he
        apply hfr' i hi
        rw [← hsrc', operandName_renOperand hτ.fix, he,
          F.fix _ (hfixC _ (by simp only [List.mem_cons, List.mem_map, List.mem_range]; grind))]
      have hcopy : frameCopyCode σ r.res = resCopyCode (operandName op) D m := by
        simp [frameCopyCode, hbuf, hop]
      have hbody2 : ∀ i, i ∈ argBind σ exportReg ++ r.code ++ resCopyCode (operandName op) D m →
          i ∈ frameBody σ (.stackArr 64 m) r := by
        intro i hi
        simp only [frameBody, regionRet, Option.toList, movesOf, List.map_nil, List.append_nil,
          hcopy]
        exact hi
      have hsrc : ∀ o, r.res = [o] → operandName o = operandName op := fun o h => by
        rw [hop] at h; obtain rfl := (List.cons.inj h).1; rfl
      have e0 : argBind σ exportReg ++ regionCoCodeN σ exportReg (.stackArr 64 m)
          (r.code.map (renRM (frameRen roots))) (r.res.map (renOperand (frameRen roots)))
          = (argBind σ exportReg ++ r.code
            ++ resCopyCode (operandName op) D m).map (renRM (frameRen roots)) := by
        rw [List.map_append, List.map_append, hpre, resCopyCode_map_renRM (hfx _ (by simp))
          (hfx _ (by simp))
          (fun j hj => hfx _ (by simp only [List.mem_cons, List.mem_map, List.mem_range]; grind)),
          ← operandName_renOperand hτ.fix, hsrc']
        simp only [regionCoCodeN, hcp, regionCoCode, regionRet, Option.toList, movesOf,
          List.map_nil, List.append_nil, List.append_assoc]
      rw [e0]
      exact memFCT_hasRuns_map_renRM hτ fn (fun i hi => F.names i (hbody2 i hi))
        (fun i hi => F.cond i (hbody2 i hi)) (fun i hi => F.carr i (hbody2 i hi))
        (regionVirt_pull_memFCT_copy Pj σ exportReg fn fuel hp hc hct hr hx fr un hU hτa hτb
          hsrc hD hDex hm hfr)
        (regionVirt_pull_hasRuns_copy Pj σ exportReg fn fuel hp hct hr fr un hU hτa hτb
          hsrc hD hDex hm hfr)

end EntryLeak

section BytesCT

open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes (encodeLfundefBytes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (printedAddrWB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx (imgGateCW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCells (frameMarkC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT (RunL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin (JInstr)
open CatCrypt.Crypto.SecureCompilation.CT (ConstantTimeRel)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionCtRun (regionWide_bytes_ct_of_virtCT
  regionVirtCT_of_regionExp)

/-- **Constant time of the decoded bytes at the frame renaming, at a frame root**:
    `regionWide_bytes_ct_of_frame` at a nonempty list of frame roots, from
    `regionWide_bytes_ct_of_virtCT` and `regionVirtCT_frame`. -/
theorem regionWide_bytes_ct_of_frame_ok (Pj : JLeakParams) {σ : AbiLayout} {a : AbiNames}
    (fn : String) (fuel : Nat) {Γ : Ctxt jasminDialect} {t : JasminTy}
    {p : NFProg jasminDialect Γ [t]} (hp : RegionExportable p) (hc : p.callFree = true)
    {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {r : Exported} (hr : RegionExp fn p (regionWebsEx σ exportReg) r)
    (hx : RegionWebsLeak fn p (regionWebsEx σ exportReg) r)
    (hok : regionFrameOkB σ a none t r = true) (hnil : regionFrameRoots a none [t] r ≠ [])
    {body : Lcmd} {cert : List (String × String)}
    (hg : regionCoB σ exportReg body t (regionFrameCode a none [t] r)
      (regionFrameRes a none [t] r) cert = true)
    (hlk : regionLeakB σ exportReg body t (regionFrameCode a none [t] r)
      (regionFrameRes a none [t] r) cert = true)
    (hprW : printedAddrWB body = true)
    (hgW : imgGateCW (frameMarkC (regionCoParts σ exportReg body t (regionFrameCode a none [t] r)
        (regionFrameRes a none [t] r) cert).cells body)
      (regionSl σ exportReg body (regionCoParts σ exportReg body t (regionFrameCode a none [t] r)
        (regionFrameRes a none [t] r) cert))
      (cellBody (regionSl σ exportReg body (regionCoParts σ exportReg body t
        (regionFrameCode a none [t] r) (regionFrameRes a none [t] r) cert)) body) = true)
    (ok : AState → JInstr 64 → Prop) {prog : List RInstr}
    (hdec : decodeLprog (encodeLfundefBytes body) = some prog) :
    ConstantTimeRel (RegionBytePub σ fuel p L Pre)
      (fun sa u => ∃ sa', RunL .doitm ok prog 0 sa u sa') := by
  have F := regionFrameOkB_spec hok hnil
  have hne : (regionFrameRoots a none [t] r).isEmpty = false := by simpa using hnil
  have hres : regionFrameRes a none [t] r
      = r.res.map (renOperand (frameRen (regionFrameRoots a none [t] r))) := by
    simp [regionFrameRes, hne]
  have hV := regionVirtCT_frame Pj fn fuel hp hc hct hr hx F
  rw [← regionFrameCode_eq_map, ← hres] at hV
  exact regionWide_bytes_ct_of_virtCT fn fuel hV hg hlk hprW hgW ok hdec

/-- **Constant time of the decoded bytes of a printed body that passes the gate at the frame
    renaming**: the statement of `RegionCtRun.regionWide_bytes_ct_of_regionExp` with the gate
    `regionCoB` and the check of the events `regionLeakB` at the code and the operands of the
    export the gate checks (`regionGateExp`), under the side conditions `regionFrameOkB`:
    `RegionCtRun.regionWide_bytes_ct_of_regionExp` at no frame root
    (`regionGateExp_of_roots_nil`),
    `regionWide_bytes_ct_of_frame_ok` otherwise. -/
theorem regionWide_bytes_ct_of_frame (Pj : JLeakParams) {σ : AbiLayout} {a : AbiNames}
    (fn : String) (fuel : Nat) {Γ : Ctxt jasminDialect} {t : JasminTy}
    {p : NFProg jasminDialect Γ [t]} (hp : RegionExportable p) (hc : p.callFree = true)
    {L : Labels Γ} {Pre : AState → Prop}
    (hct : ∀ V₁ V₂ : Ctxt.Valuation Γ,
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₁) →
      (∃ sa, σ.Regions sa ∧ Pre sa ∧ AbiValOf σ sa V₂) → PubEqV L V₁ V₂ →
      (NFProg.leakRun (jLeakModel Pj) fuel p V₁).map Prod.snd
        = (NFProg.leakRun (jLeakModel Pj) fuel p V₂).map Prod.snd)
    {r : Exported} (hr : RegionExp fn p (regionWebsEx σ exportReg) r)
    (hx : RegionWebsLeak fn p (regionWebsEx σ exportReg) r)
    (hok : regionFrameOkB σ a none t r = true)
    {body : Lcmd} {cert : List (String × String)}
    (hg : regionCoB σ exportReg body t (regionGateExp a none t r).code
      (regionGateExp a none t r).res cert = true)
    (hlk : regionLeakB σ exportReg body t (regionGateExp a none t r).code
      (regionGateExp a none t r).res cert = true)
    (hprW : printedAddrWB body = true)
    (hgW : imgGateCW (frameMarkC (regionCoParts σ exportReg body t
        (regionGateExp a none t r).code (regionGateExp a none t r).res cert).cells body)
      (regionSl σ exportReg body (regionCoParts σ exportReg body t
        (regionGateExp a none t r).code (regionGateExp a none t r).res cert))
      (cellBody (regionSl σ exportReg body (regionCoParts σ exportReg body t
        (regionGateExp a none t r).code (regionGateExp a none t r).res cert)) body) = true)
    (ok : AState → JInstr 64 → Prop) {prog : List RInstr}
    (hdec : decodeLprog (encodeLfundefBytes body) = some prog) :
    ConstantTimeRel (RegionBytePub σ fuel p L Pre)
      (fun sa u => ∃ sa', RunL .doitm ok prog 0 sa u sa') := by
  by_cases hnil : regionFrameRoots a none [t] r = []
  · rw [regionGateExp_of_roots_nil hnil] at hg hlk hgW
    exact regionWide_bytes_ct_of_virtCT fn fuel (regionVirtCT_of_regionExp Pj fn fuel hp hc hct
      hr hx) hg hlk hprW hgW ok hdec
  · have hcode : (regionGateExp a none t r).code = regionFrameCode a none [t] r := rfl
    have hres : (regionGateExp a none t r).res = regionFrameRes a none [t] r := rfl
    rw [hcode, hres] at hg hlk hgW
    exact regionWide_bytes_ct_of_frame_ok Pj fn fuel hp hc hct hr hx hok hnil hg hlk hprW
      hgW ok hdec

end BytesCT

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
