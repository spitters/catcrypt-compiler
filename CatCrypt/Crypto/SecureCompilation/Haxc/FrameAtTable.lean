/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionBackend
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
import CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkRoute
import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCodeCo
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionCallCT
import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRename

/-!
# Frame arrays at a callee table

The gate of the region back half with the frame renaming of the allocation at every callee
table. The reference of the gate then names a frame root by its frame-array name, as the
allocated code does. The results below are stated for any ABI entry state, and the back half
`regionBackF` agrees with `regionBack` when the frame roots are empty.

## Main results

* `regionFrameOkBT`: the side conditions of the frame renaming at a table.
* `regionGateExpF`, `regionGateOkBF`: the export the gate checks and its side conditions.
* `regionGateExpF_eq_of_roots_nil`, `regionGateOkBF_eq_of_roots_nil`: at no frame root they are
  `regionGateExp` and `regionGateOkB`.
* `regionBackF`, `regionBackF_eq_of_roots_nil`: the back half at the gate export; at no frame
  root it is `regionBack`.
* `RegionBackSpecTabF`, `regionBackF_spec_tab`, `regionBackF_spec_linked`,
  `regionBackF_spec_callee`: the facts of a result of `regionBackF` at a table.
* `regionVirt_run_procs_of_entry`, `regionCommon_run_of_entry`: the runs of the webbed code and
  of the code on the common names from any ABI entry state.
* `lsemFuelMemF_frameCode_isa`, `regionCoCode_map_renRM`, `commonCallsT?_map_renRM`,
  `regionCommon_run_frame`: the transfer of the run on the common names along a renaming.
* `regionCo_bytes_tabF`, `tsim_regionRefF`: the reference run and the call tree at the gate
  export.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameAtTable

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (ProcTable Isa ProcSummary)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightRoute (chainAliasO)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagPrefix (CtlOK)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemFuseMulHi (fuseMulHiRM KeptN
  fuseMulHi_lsemFuelMemF_pre_calls)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHiAbi (e64_of_abiEntryM)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf AbiEntryM)
open CatCrypt.Crypto.SecureCompilation.X86Backend.X86Isa (x86Isa)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf renOf movesOf_isLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM renOperand renLinstrR)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (RenOn RelF instrNames
  CondOK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.IdxInvCheck (boundFacts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (read64)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg abiBase)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (cellAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (frameNames frameMark)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsaProcs (x86Isa_refusesProcs)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg
open CatCrypt.Crypto.SecureCompilation.X86Backend.CallTableCongr

/-! ## 1. The gate at the frame renaming at every table -/

/-- The side conditions of the frame renaming at the table `T`: `regionFrameOkB`, and at a
    frame root every common name of `T` is no frame-array name and no frame root. -/
def regionFrameOkBT (σ : AbiLayout) (a : AbiNames) (T : CalleeTab) (t : JasminTy)
    (r : Exported) : Bool :=
  regionFrameOkB σ a (some T) t r
    && ((regionFrameRoots a (some T) [t] r).isEmpty
      || (LprogCallCut.commonNamesT T.common T.names).all fun x =>
        !faB x && !((frameRenPairs (regionFrameRoots a (some T) [t] r)).map Prod.fst).contains x)

/-- **The export the gate checks**: `r` with its code and returned operands at the frame
    renaming of its allocation, at every optional table. -/
def regionGateExpF (a : AbiNames) (callee : Option CalleeTab) (t : JasminTy) (r : Exported) :
    Exported :=
  { r with code := regionFrameCode a callee [t] r, res := regionFrameRes a callee [t] r }

/-- The side conditions of the gate: `regionFrameOkB` at no table, `regionFrameOkBT` at a
    table. -/
def regionGateOkBF (σ : AbiLayout) (a : AbiNames) (callee : Option CalleeTab) (t : JasminTy)
    (r : Exported) : Bool :=
  match callee with
  | none => regionFrameOkB σ a none t r
  | some T => regionFrameOkBT σ a T t r

/-- **At no frame root the export the gate checks is the export.** -/
theorem regionGateExpF_of_roots_nil {a : AbiNames} {callee : Option CalleeTab} {t : JasminTy}
    {r : Exported} (h : regionFrameRoots a callee [t] r = []) :
    regionGateExpF a callee t r = r := by
  simp [regionGateExpF, regionFrameCode_of_roots_nil h, regionFrameRes_of_roots_nil h]

/-- **At no frame root the export the gate checks is `regionGateExp`.** -/
theorem regionGateExpF_eq_of_roots_nil {a : AbiNames} {callee : Option CalleeTab}
    {t : JasminTy} {r : Exported} (h : regionFrameRoots a callee [t] r = []) :
    regionGateExpF a callee t r = regionGateExp a callee t r := by
  cases callee with
  | none => simp [regionGateExpF, regionGateExp]
  | some T => simp [regionGateExp, regionGateExpF_of_roots_nil h]

/-- **At no frame root the side conditions are `regionGateOkB`.** -/
theorem regionGateOkBF_eq_of_roots_nil {σ : AbiLayout} {a : AbiNames}
    {callee : Option CalleeTab} {t : JasminTy} {r : Exported}
    (h : regionFrameRoots a callee [t] r = []) :
    regionGateOkBF σ a callee t r = regionGateOkB σ a callee t r := by
  cases callee with
  | none => simp [regionGateOkBF, regionGateOkB]
  | some T =>
    simp [regionGateOkBF, regionGateOkB, regionFrameOkBT, regionFrameOkB_of_roots_nil σ h, h]

/-! ## 2. The back half at the gate export -/

/-- **The back half with the frame renaming at every table**: `regionBack` with the export
    `regionGateExpF` and the side conditions `regionGateOkBF` of the gate. -/
def regionBackF (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData := []) :
    Option (Lprog × List (BitVec 8)) :=
  if regionExportableB (legalizeRegion p) = true then
    match exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 with
    | some r0 =>
        match regionCallee linked (legalizeRegion p) r0.code with
        | some callee =>
            let r := regionWebsAt (regionWebsEx σ exportReg) callee r0
            let g := regionGateExpF a callee t r
            match regionLprogC a (legalizeRegion p) callee (regionWebsEx σ exportReg) with
            | some (P, cert) =>
                regionEncode P (fun b =>
                    regionGateOkBF σ a callee t r
                      && regionCoB σ exportReg b t g.code g.res cert callee a.fname
                      && calleeCtB σ exportReg callee b t g.code g.res cert)
                  callee
            | none => none
        | none => none
    | none => none
  else none

/-- **At no frame root the back half is `regionBack`**: when the webs of the export at the
    table of `p` have no frame root. -/
theorem regionBackF_eq_of_roots_nil {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData}
    (h : ∀ r0 callee, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0 →
      regionCallee linked (legalizeRegion p) r0.code = some callee →
      regionFrameRoots a callee [t] (regionWebsAt (regionWebsEx σ exportReg) callee r0) = []) :
    regionBackF σ a p linked = regionBack σ a p linked := by
  unfold regionBackF regionBack
  split
  · split
    · rename_i r0 hr0
      simp only [hr0]
      split
      · rename_i callee hc
        have h0 := h r0 callee hr0 hc
        simp only [hc, regionGateExpF_eq_of_roots_nil h0, regionGateOkBF_eq_of_roots_nil h0]
        split
        · rename_i hL
          simp only [hL]
        · rename_i hL
          simp only [hL]
      · rename_i hc
        simp only [hc]
    · rename_i hr0
      simp only [hr0]
  · rfl

/-- **The facts of a result of `regionBackF` on a program with `call`**: those of
    `regionBack_spec_tab`, with the gate at the export `regionGateExpF` of the webs `w` and
    the side conditions `regionFrameOkBT` of the frame renaming at the table. -/
def RegionBackSpecTabF (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData) (P : Lprog)
    (bytes : List (BitVec 8)) : Prop :=
  ∃ (T : CalleeTab) (r0 : Exported),
    exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
    ∧ regionCallee linked (legalizeRegion p) r0.code = some (some T)
    ∧ regionExportableB (legalizeRegion p) = true
    ∧ ∃ w r b cert,
      regionWebs (regionWebsEx σ exportReg) r0 (calleeAAT (some T)) (calleeAOT (some T)) = w
      ∧ regionGateExpF a (some T) t w = r ∧ regionFrameOkBT σ a T t w = true
      ∧ calleeBytes (some T) b = some bytes
      ∧ regionCoB σ exportReg b t r.code r.res cert (some T) a.fname = true
      ∧ calleeCtB σ exportReg (some T) b t r.code r.res cert = true
      ∧ ∃ P0, regionLprogC a (legalizeRegion p) (some T) (regionWebsEx σ exportReg)
        = some (P0, cert) ∧ P = regionPrinted P0 ∧ firstBody P = some b

/-- **A result of `regionBackF` on a program with `call`, at its table**: `RegionBackSpecTabF`. -/
theorem regionBackF_spec_tab {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBackF σ a p linked = some (P, bytes))
    (hcf : p.callFree = false) : RegionBackSpecTabF σ a p linked P bytes := by
  unfold regionBackF at h
  split at h
  · rename_i hB
    split at h
    · rename_i r hr
      split at h
      · rename_i callee hc
        cases callee with
        | none =>
          rw [← legalizeRegion_callFree_eq, regionCallee_callFree hc] at hcf
          cases hcf
        | some T =>
          split at h
          · rename_i P0 cert hP
            obtain ⟨b, hfb, hPP, hbs, hg⟩ := regionEncode_spec_body h
            simp only [regionGateOkBF, Bool.and_eq_true] at hg
            have hPP' : P = regionPrinted P0 := hPP
            exact ⟨T, r, hr, hc, hB, _, _, b, cert, rfl, rfl, hg.1.1, hbs, hg.1.2, hg.2, P0, hP,
              hPP', by rw [hPP']; exact hfb⟩
          · cases h
      · cases h
    · cases h
  · cases h

/-! ## 3. The runs from an ABI entry state and along the frame renaming -/

/-- **The run of the webbed code at a procedure table from an ABI entry state**: the statement
    of `regionVirt_run_procs` at any state `s0` with `AbiEntryM σ sa s0` in place of
    `entryV σ fr sa un`. -/
theorem regionVirt_run_procs_of_entry (σ : AbiLayout) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ex : List String)
    (ret : Option (String × String)) (sa : AState) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) {Ec : CallEnv jasminDialect}
    {T : ProcTable} (hT : ProcsAgree Ec T) {aa : String → Nat → Option Nat}
    {ao : String → Option Nat} (hcl : (x86Isa.withProcs T).CallLocal x86Isa aa ao)
    (fuel : Nat)
    (v : Ctxt.Valuation (d := jasminDialect) ts) (hden : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (t t0 t1 : LstateMF),
      (x86Isa.withProcs T).lsemFuelMemF
          (singletonProgM fn ((regionWebs ex r aa ao).code ++ movesOf ret.toList)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ t0.prog.base.reg.lvm = t1.prog.base.reg.lvm
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x) := by
  have hag0 := X86Backend.ExportCertEntry.storeAgreesM_of_abi hV habi
  have hle : x86Isa.StepLe (x86Isa.withProcs T) :=
    x86Isa.withProcs_stepLe (x86Isa_refusesProcs T)
  obtain ⟨k1, t1, hrun1, hat1, hres, -, -⟩ := @exportRSim_run Γ.length fn Γ ts p
    (x86Isa.withProcs T) ⟨Ec⟩ (exportR_sim_procs Γ.length fn hT (x86Isa_refusesProcs T) hp)
    Γ.length 0 r hr rfl le_rfl fuel V v hden s0 false habi.pc hag0
  obtain ⟨t0, hrun2, hlt0, hft0, hlvm, harr⟩ := regionWebs_run hle hcl (fnStable_withProcs T)
    ex r (fn := fn) (k1 + 0) rfl habi.pc (hrun1 0) hat1.2
  obtain ⟨n0, -, hst0, -⟩ := Ascent.IsaCall.steps_of_lsemFuelMemF _ _ _ _ _ hrun2
  have hz : ∀ x : LstateMF, Ascent.IsaCall.shiftPc 0 x = x := fun x => by
    simp only [Ascent.IsaCall.shiftPc, Nat.zero_add]
    rfl
  have hs := Ascent.IsaCall.steps_relocate (x86Isa.withProcs T) fn (pre := [])
    (movesOf ret.toList)
    (X86Backend.ArrWebs.withProcs_stepRelocates T fn [] _ _) (fun _ _ _ => rfl) hst0
  simp only [List.nil_append, List.length_nil, hz] at hs
  have hat : atPc (singletonProgM fn ((regionWebs ex r aa ao).code ++ movesOf ret.toList))
      (regionWebs ex r aa ao).code.length t0 :=
    ⟨hft0, by rw [hlt0, regionWebs_length]⟩
  obtain ⟨n, t, hst, hhalt, h1, h2⟩ : ∃ (n : Nat) (t : LstateMF),
      Steps (x86Isa.withProcs T)
          (singletonProgM fn ((regionWebs ex r aa ao).code ++ movesOf ret.toList)) n
        { prog := { base := s0, lfn := fn }, zf := false } t
      ∧ Halted (singletonProgM fn ((regionWebs ex r aa ao).code ++ movesOf ret.toList)) t
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x) := by
    cases ret with
    | none =>
        exact ⟨n0, t0, hs, halted_of_atPc hat (by simp [singletonProgM, movesOf]),
          fun _ => rfl, fun _ _ h => (by cases h)⟩
    | some q =>
        obtain ⟨x, y⟩ := q
        obtain ⟨t3, hs1, hat3, -, hl⟩ := steps_movReg (dst := y) (src := x) hat (by
          change ((regionWebs ex r aa ao).code ++ movesOf [(x, y)])[_]? = _
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl)
        refine ⟨n0 + 1, t3, hs.trans (steps_of_stepLe hle hs1),
          halted_of_atPc hat3 (by simp [singletonProgM, movesOf]), nofun,
          fun x' y' h => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hl, ite_eq_left rfl]
  exact ⟨n + 0, t, t0, t1, lsemFuelMemF_of_steps _ _ hst hhalt 0, hres, hlvm, harr, h1, h2⟩

/-- **The run of the code on the common names from an ABI entry state**: the statement of
    `regionCommon_run` at any state `s0` with `AbiEntryM σ sa s0` in place of
    `entryV σ fr sa un`. -/
theorem regionCommon_run_of_entry (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0) (ex : List String) {T : CalleeTab}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = r)
    {codeC : List LinstrRM} (hcode : LprogCallCut.commonCallsT? T.common r.code = some codeC)
    (hfresh : regionFreshB σ nm t T r.code r.res = true)
    {PT : ProcTable}
    (hTab : ∀ g sh args res, T.common g = some (sh, args, res) → ∃ pr, PT g = some pr ∧
      (∀ i, sh.arrArgs i = none → pr.arrArgs i = none) ∧ (sh.out = false → pr.RetWord))
    (hnames : ∀ g e, T.common g = some e → g ∈ T.names)
    (sa : AState) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) {Ec : CallEnv jasminDialect}
    (hT : ProcsAgree Ec PT)
    (hcl : (x86Isa.withProcs PT).CallLocal x86Isa (calleeAAT (some T)) (calleeAOT (some T)))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [t])
    (hden : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (t1 t0 t1v : LstateMF),
      (x86Isa.withProcs PT).lsemFuelMemF
          (singletonProgM fn (regionCoCode σ nm t codeC r.res)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t1
      ∧ ResAgrees Γ.length r0.depth t1v.prog.base r0.res v
      ∧ t0.prog.base.reg.lvm = t1v.prog.base.reg.lvm
      ∧ (∀ x ∈ regionWebsObs ex r0, t0.prog.base.larr x = t1v.prog.base.larr x)
      ∧ t1.prog.base.larr = t0.prog.base.larr
      ∧ (∀ y, y ∉ LprogCallCut.commonNamesT T.common T.names →
          y ∉ (regionRet σ nm t r.res).toList.map Prod.snd →
          t1.prog.base.reg.lvm y = t0.prog.base.reg.lvm y)
      ∧ ∀ x y, regionRet σ nm t r.res = some (x, y) →
          t1.prog.base.reg.lvm y = t0.prog.base.reg.lvm x := by
  obtain ⟨k0, tv, t0, t1v, hrunV, hag, hlvm, harrO, hnone, -⟩ := regionVirt_run_procs_of_entry σ fn
    hp hr ex none sa s0 habi V hV hT hcl fuel v hden
  obtain rfl := hnone rfl
  rw [hw] at hrunV
  simp only [Option.toList_none, movesOf, List.map_nil, List.append_nil] at hrunV
  simp only [regionFreshB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hfresh
  obtain ⟨f', t1, hrun1, harr, hoff, hret⟩ := run_onCommonNamesT_ret (fn := fn)
    (s := { prog := { base := s0, lfn := fn }, zf := false }) hTab hnames hcode
    hfresh.1 (regionRet σ nm t r.res) hfresh.2 habi.pc rfl hrunV
  refine ⟨f', t1, tv, t1v, ?_, hag, hlvm, harrO, harr, hoff, fun x y h => ?_⟩
  · simpa [regionCoCode] using hrun1
  · exact hret (x, y) (by simp [h])

/-- **The run of a renamed code at an instruction set with local calls**: the statement of
    `lsemFuelMemF_frameCode` at an instruction set `I` whose steps contain those of `x86Isa` and
    whose further steps are local calls. -/
theorem lsemFuelMemF_frameCode_isa {I : Isa} {aa : String → Nat → Option Nat}
    {ao : String → Option Nat} (hle : x86Isa.StepLe I) (hcl : I.CallLocal x86Isa aa ao)
    {τ : String → String} {N : String → Prop} (hτ : RenOn τ N)
    (fn : String) (pre code post : List LinstrRM) (hpre : pre.map (renRM τ) = pre)
    (hn : ∀ i ∈ pre ++ code ++ post, ∀ n ∈ instrNames i.1, N n)
    (hc : ∀ i ∈ pre ++ code ++ post, CondOK i) (fuel : Nat) {s t : LstateMF}
    (h : I.lsemFuelMemF (singletonProgM fn (pre ++ code ++ post)) fuel (pullF τ s) = some t) :
    ∃ t', I.lsemFuelMemF
        (singletonProgM fn (pre ++ code.map (renRM τ) ++ post.map (renRM τ))) fuel s = some t'
      ∧ RelF τ N t t' := by
  obtain ⟨t', ht', hR⟩ := JasminLsemExportRewrites.lsemFuelMemF_map_renRM_calls hle hcl hτ fn
    (pre ++ code ++ post) hn hc fuel (relF_pullF τ N s) h
  refine ⟨t', ?_, hR⟩
  simpa only [List.map_append, hpre] using ht'

/-- **The renamed code on the common names with its result move** is the code on the renamed
    common code and the renamed returned operands, for a renaming that fixes the empty name
    and the target of the result move. -/
theorem regionCoCode_map_renRM (σ : AbiLayout) (t : JasminTy) (codeC : List LinstrRM)
    (res : List LOperand) {τ : String → String} (hτ : τ "" = "")
    (hy : ∀ q ∈ regionRet σ exportReg t res, τ q.2 = q.2) :
    (regionCoCode σ exportReg t codeC res).map (renRM τ)
      = regionCoCode σ exportReg t (codeC.map (renRM τ)) (res.map (renOperand τ)) := by
  simp [regionCoCode, regionRet_moves_renRM σ t res hτ hy]

/-- Renaming the operands of an instruction renames the destination and the operands of its
    shadow reading. -/
theorem shadowCall?_renLinstrR (τ : String → String) (i : LinstrR) :
    LprogIsa.shadowCall? (renLinstrR τ i)
      = (LprogIsa.shadowCall? i).map fun e => (τ e.1, e.2.1, e.2.2.map (renOperand τ)) := by
  cases i with
  | Lopn d o s =>
    rcases d with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · simp [LprogIsa.shadowCall?, renLinstrR]
    · cases x <;> simp [LprogIsa.shadowCall?, renLinstrR, renOperand]
    · simp [LprogIsa.shadowCall?, renLinstrR]
  | _ => simp [LprogIsa.shadowCall?, renLinstrR]

/-- Renaming a copy renames its destination and source. -/
theorem renRM_movI (τ : String → String) (d s : String) :
    renRM τ (LprogCallCut.movI d s) = LprogCallCut.movI (τ d) (τ s) := by
  simp [renRM, LprogCallCut.movI, renLinstrR, renOperand]

/-- Renaming a shadow instruction renames its destination and operands. -/
theorem renRM_callShadow (τ : String → String) (d f : String) (ops : List LOperand) :
    renRM τ (LprogIsa.callShadow d f ops, .reg none)
      = (LprogIsa.callShadow (τ d) f (ops.map (renOperand τ)), .reg none) := by
  simp [renRM, renLinstrR, LprogIsa.callShadow, renOperand]

/-- Renaming the copies of the word arguments of a call. -/
theorem commonPairs_map_renRM (sh : LprogCallCut.CallShape) (τ : String → String)
    (args : List String) (hfix : ∀ a ∈ args, τ a = a) :
    ∀ (i : Nat) (xs : List String),
      ((LprogCallCut.commonPairs sh i args xs).map fun q => LprogCallCut.movI q.1 q.2).map
          (renRM τ)
        = (LprogCallCut.commonPairs sh i args (xs.map τ)).map
          fun q => LprogCallCut.movI q.1 q.2 := by
  induction args with
  | nil => intro i xs; simp [LprogCallCut.commonPairs]
  | cons a as ih =>
    intro i xs
    cases xs with
    | nil => simp [LprogCallCut.commonPairs]
    | cons x xs =>
      have ha := hfix a List.mem_cons_self
      have ih' := ih (fun b hb => hfix b (List.mem_cons_of_mem _ hb)) (i + 1) xs
      by_cases hs : (sh.arrArgs i).isSome <;>
        simp [LprogCallCut.commonPairs, hs, renRM_movI, ha, ih']

/-- Renaming the operands of a call. -/
theorem commonOps_map (sh : LprogCallCut.CallShape) (τ : String → String)
    (args : List String) (hfix : ∀ a ∈ args, τ a = a) :
    ∀ (i : Nat) (xs : List String),
      LprogCallCut.commonOps sh i args (xs.map τ)
        = (LprogCallCut.commonOps sh i args xs).map τ := by
  induction args with
  | nil => intro i xs; simp [LprogCallCut.commonOps]
  | cons a as ih =>
    intro i xs
    cases xs with
    | nil => simp [LprogCallCut.commonOps]
    | cons x xs =>
      have ha := hfix a List.mem_cons_self
      have ih' := ih (fun b hb => hfix b (List.mem_cons_of_mem _ hb)) (i + 1) xs
      by_cases hs : (sh.arrArgs i).isSome <;> simp [LprogCallCut.commonOps, hs, ha, ih']

/-- The rewriting of a shadow instruction commutes with a renaming that fixes the names of
    its entry. -/
theorem commonSeq_map_renRM (sh : LprogCallCut.CallShape) (τ : String → String) (g : String)
    (args : List String) (res d : String) (xs : List String) (hargs : ∀ a ∈ args, τ a = a)
    (hres : τ res = res) :
    (LprogCallCut.commonSeq sh g args res d xs).map (renRM τ)
      = LprogCallCut.commonSeq sh g args res (τ d) (xs.map τ) := by
  unfold LprogCallCut.commonSeq
  have h1 := commonPairs_map_renRM sh τ args hargs 0 xs
  have h2 := commonOps_map sh τ args hargs 0 xs
  by_cases ho : sh.out <;>
    simp [List.map_append, h1, h2, ho, renRM_movI, renRM_callShadow, renOperand, hres,
      List.map_map, Function.comp_def]

/-- The register names of renamed register operands. -/
theorem regNames?_map_renOperand (τ : String → String) (xs : List String) :
    LprogCallCut.regNames? ((xs.map LOperand.reg).map (renOperand τ)) = some (xs.map τ) := by
  induction xs with
  | nil => simp [LprogCallCut.regNames?]
  | cons x xs ih => simp_all [LprogCallCut.regNames?, renOperand]

/-- **The rewriting onto the common names commutes with a renaming that fixes them.** -/
theorem commonCallsT?_map_renRM {T : CalleeTab} {τ : String → String}
    (hfix : ∀ x ∈ LprogCallCut.commonNamesT T.common T.names, τ x = x)
    (hnames : ∀ g e, T.common g = some e → g ∈ T.names)
    {code codeC : List LinstrRM} (h : LprogCallCut.commonCallsT? T.common code = some codeC) :
    LprogCallCut.commonCallsT? T.common (code.map (renRM τ)) = some (codeC.map (renRM τ)) := by
  induction code generalizing codeC with
  | nil => grind [LprogCallCut.commonCallsT?]
  | cons i B ih =>
    simp only [LprogCallCut.commonCallsT?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨is, hi, cs, hB, rfl⟩ := h
    have hi' : LprogCallCut.commonCallT? T.common (renRM τ i) = some (is.map (renRM τ)) := by
      rcases hs : LprogIsa.shadowCall? i.1 with _ | ⟨d, g, srcs⟩
      · have hs' : LprogIsa.shadowCall? (renRM τ i).1 = none := by
          simp [renRM, shadowCall?_renLinstrR, hs]
        have := LprogCallCut.commonCallT?_none hi hs
        subst this
        simp [LprogCallCut.commonCallT?, hs']
      · obtain ⟨sh, args, res, xs, htab, hxs, hlen, rfl⟩ := LprogCallCut.commonCallT?_some hi hs
        have hmem : ∀ x, x ∈ res :: args → τ x = x := fun x hx => hfix x (by
          simp only [LprogCallCut.commonNamesT, List.mem_flatMap]
          exact ⟨g, hnames g _ htab, by simp [htab, hx]⟩)
        have hs' : LprogIsa.shadowCall? (renRM τ i).1
            = some (τ d, g, (xs.map LOperand.reg).map (renOperand τ)) := by
          simp [renRM, shadowCall?_renLinstrR, hs, LprogCallCut.regNames?_eq hxs]
        have hr := regNames?_map_renOperand τ xs
        unfold LprogCallCut.commonCallT?
        rw [hs']
        simp only [htab, hr, List.length_map, hlen, ite_true]
        rw [commonSeq_map_renRM sh τ g args res d xs (fun a ha => hmem a (by simp [ha]))
          (hmem res (by simp))]
    simp [LprogCallCut.commonCallsT?, hi', ih hB]

/-- **The run of the code on the common names along a renaming**: a run of
    `regionCoCode σ nm t codeC res` by `I` from the pullback of `s` along `τ` is matched by a
    run of the code at the renamed common code and returned operands from `s`, into a related
    state. -/
theorem regionCommon_run_frame {I : Isa} {aa : String → Nat → Option Nat}
    {ao : String → Option Nat} (hle : x86Isa.StepLe I) (hcl : I.CallLocal x86Isa aa ao)
    {τ : String → String} {N : String → Prop} (hτ : RenOn τ N) (σ : AbiLayout)
    (nm : String → String) (fn : String) (t : JasminTy) {codeC : List LinstrRM}
    {res : List LOperand}
    (hn : ∀ i ∈ regionCoCode σ nm t codeC res, ∀ n ∈ instrNames i.1, N n)
    (hc : ∀ i ∈ regionCoCode σ nm t codeC res, CondOK i)
    (hco : (regionCoCode σ nm t codeC res).map (renRM τ)
      = regionCoCode σ nm t (codeC.map (renRM τ)) (res.map (renOperand τ)))
    (k : Nat) {s t1 : LstateMF}
    (h : I.lsemFuelMemF (singletonProgM fn (regionCoCode σ nm t codeC res)) k (pullF τ s)
      = some t1) :
    ∃ t1', I.lsemFuelMemF (singletonProgM fn
        (regionCoCode σ nm t (codeC.map (renRM τ)) (res.map (renOperand τ)))) k s = some t1'
      ∧ RelF τ N t1 t1' := by
  obtain ⟨t', ht', hR⟩ := lsemFuelMemF_frameCode_isa hle hcl hτ fn [] _ [] rfl
    (by simpa using hn) (by simpa using hc) k (by simpa using h)
  refine ⟨t', ?_, hR⟩
  simpa [hco] using ht'

/-- **The run of the code on the common names of a table at a renaming.** The virtual run
    of the webs `w` from the pullback of an ABI entry state `S` along `τ` is carried by
    `τ` to a run of the renamed code from `S`; the code `r.code` renamed on the common
    names of the table then runs from `S` as in `regionCommon_run`, into a state `t1` with
    the arrays and the registers of the renamed run `tF` off the common names. -/
theorem regionCommon_run_framed (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 w r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0) {ex : List String} {T : CalleeTab}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = w)
    {τ : String → String} {N : String → Prop} (hτ : RenOn τ N)
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hn : ∀ i ∈ w.code, ∀ n ∈ instrNames i.1, N n) (hc : ∀ i ∈ w.code, CondOK i)
    (hrc : r.code = w.code.map (renRM τ))
    {codeC : List LinstrRM} (hcode : LprogCallCut.commonCallsT? T.common r.code = some codeC)
    (hfresh : regionFreshB σ nm t T r.code r.res = true) {PT : ProcTable}
    (hTab : ∀ g sh args res, T.common g = some (sh, args, res) → ∃ pr, PT g = some pr ∧
      (∀ i, sh.arrArgs i = none → pr.arrArgs i = none) ∧ (sh.out = false → pr.RetWord))
    (hnames : ∀ g e, T.common g = some e → g ∈ T.names)
    (sa : AState) (S : LstateM) (habi : AbiEntryM σ sa S)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) {Ec : CallEnv jasminDialect}
    (hT : ProcsAgree Ec PT)
    (hcl : (x86Isa.withProcs PT).CallLocal x86Isa (calleeAAT (some T)) (calleeAOT (some T)))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [t])
    (hden : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (t1 tF t0 t1v : LstateMF),
      (x86Isa.withProcs PT).lsemFuelMemF
          (singletonProgM fn (regionCoCode σ nm t codeC r.res)) k
        { prog := { base := S, lfn := fn }, zf := false } = some t1
      ∧ ResAgrees Γ.length r0.depth t1v.prog.base r0.res v
      ∧ t0.prog.base.reg.lvm = t1v.prog.base.reg.lvm
      ∧ (∀ x ∈ regionWebsObs ex r0, t0.prog.base.larr x = t1v.prog.base.larr x)
      ∧ RelF τ N t0 tF
      ∧ t1.prog.base.larr = tF.prog.base.larr
      ∧ (∀ y, y ∉ LprogCallCut.commonNamesT T.common T.names →
          y ∉ (regionRet σ nm t r.res).toList.map Prod.snd →
          t1.prog.base.reg.lvm y = tF.prog.base.reg.lvm y)
      ∧ ∀ x y, regionRet σ nm t r.res = some (x, y) →
          t1.prog.base.reg.lvm y = tF.prog.base.reg.lvm x := by
  have hle : x86Isa.StepLe (x86Isa.withProcs PT) :=
    x86Isa.withProcs_stepLe (x86Isa_refusesProcs PT)
  obtain ⟨k0, tv, t0, t1v, hrunV, hag, hlvm, harrO, hnone, -⟩ := regionVirt_run_procs_of_entry
    σ fn hp hr ex none sa (pullM τ S) (abiEntryM_pullM hτa habi) V hV hT hcl fuel v hden
  obtain rfl := hnone rfl
  rw [hw] at hrunV
  simp only [Option.toList_none, movesOf, List.map_nil, List.append_nil] at hrunV
  obtain ⟨tF, hF, hR⟩ := lsemFuelMemF_frameCode_isa hle hcl hτ fn [] w.code [] rfl
    (by simpa using hn) (by simpa using hc) k0
    (s := { prog := { base := S, lfn := fn }, zf := false }) (by simpa [pullF] using hrunV)
  simp only [List.nil_append, List.map_nil, List.append_nil] at hF
  rw [← hrc] at hF
  simp only [regionFreshB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hfresh
  obtain ⟨f', t1, hrun1, harr, hoff, hret⟩ := run_onCommonNamesT_ret (fn := fn)
    (s := { prog := { base := S, lfn := fn }, zf := false }) hTab hnames hcode
    hfresh.1 (regionRet σ nm t r.res) hfresh.2 habi.pc rfl hF
  refine ⟨f', t1, tF, tv, t1v, ?_, hag, hlvm, harrO, hR, harr, hoff, fun x y h => ?_⟩
  · simpa [regionCoCode] using hrun1
  · exact hret (x, y) (by simp [h])

/-! ## 4. The reference run at the gate export -/

/-- **The reference run and image facts at the gate export of a table**: the statement of
    `regionCo_bytes_tab` with the gate at `regionGateExpF a (some T) t w` of the webs `w` and the
    side conditions `regionFrameOkBT` of the frame renaming, at the export names
    `exportReg`. -/
theorem regionCo_bytes_tabF {σ : AbiLayout} {a : AbiNames} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 w r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0)
    {ex : List String} {T : CalleeTab}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = w)
    (hok : regionFrameOkBT σ a T t w = true) (hgx : regionGateExpF a (some T) t w = r)
    {body : Lcmd} {cert : List (String × String)}
    (hg : regionCoB σ exportReg body t r.code r.res cert (some T) fn = true)
    (hfr : regionFreshB σ exportReg t T r.code r.res = true) {d : CoParts}
    (hd : regionCoParts σ exportReg body t (calleeCodeT (some T) r.code) r.res cert (some T) = d)
    {Ec : CallEnv jasminDialect} {PT : ProcTable} (hT : ProcsAgree Ec PT)
    (hk : ∀ f pr, PT f = some pr → pr.Kinded)
    (haa : LprogIsa.Isa.procArrArgs PT = calleeAAT (some T))
    (hao : LprogIsa.Isa.procOut PT = calleeAOT (some T))
    (hc : ∀ f c, T.lookup f = some c → (PT f).isSome)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (u : LstateMF),
      (x86Isa.withProcs PT).lsemFuelMemF (singletonProgM fn d.ref) k
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn },
          zf := false } = some u
      ∧ calleeBodyBT σ exportReg T
          (slotRen (FrameSlotMap.slotArrR σ exportReg body) (renOf d.ps)) d.outs
          body d.ref fn = true
      ∧ X86Backend.ImageAddrSim.ImgSep (frameE body sa)
        (slotRen (FrameSlotMap.slotArrR σ exportReg body) (renOf d.ps))
        (FrameSlotMap.baseRF σ sa d.ps body) (X86Backend.DecodePrintedCFG.frameRsp body sa)
      ∧ (∀ X : List String, X86Backend.ImageAddrCall.ImgRelF (frameE body sa)
        (slotRen (FrameSlotMap.slotArrR σ exportReg body) (renOf d.ps))
        (FrameSlotMap.baseRF σ sa d.ps body)
        (cellBody (slotRen (FrameSlotMap.slotArrR σ exportReg body) (renOf d.ps)) body) X
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
        (entryA σ sa))
      ∧ X86Backend.DecodePrintedAddr.ACorr (X86Backend.DecodePrintedCFG.frameRsp body sa)
        (Ascent.AddrMem.evalInstrA sa (X86Backend.PhysAbiShape.leaFrame
          (-(Int.ofNat (X86Backend.LprogBytesDecode.Params.ofBody body).frame))))
        (entryA σ sa)
      ∧ (entryA σ sa).reg.lpc = 0
      ∧ (∀ f ∈ boundFacts σ exportReg, f.holds (entryV σ (frameE body sa) sa (unren d.ps)).reg.lvm
          (entryV σ (frameE body sa) sa (unren d.ps)).larr)
      ∧ ∀ sa' : AState,
        (∀ q A n, slotArrOf σ exportReg q = some (A, n) →
          ∃ arr, u.prog.base.getArr (renOf d.ps A) 64 n = some arr
            ∧ ∀ j (hj : j < n),
              read64 sa'.mem (cellAt (abiBase (abiReg σ) sa A) j) = arr ⟨j, hj⟩) →
        (∀ y ∈ d.outs, gpOk y = true → (frameMark (frameNames body) y).isNone = true →
          u.prog.base.reg.getW y 64 = some (sa'.regs (phys y))) →
        σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)) := by
  by_cases hnil : regionFrameRoots a (some T) [t] w = []
  · have hrw : r = w := by rw [← hgx]; exact regionGateExpF_of_roots_nil hnil
    subst hrw
    exact regionCo_bytes_tab hp hr hw hg hfr hd hT hk haa hao hc sa V hV hreg fuel hv
  have hne : (regionFrameRoots a (some T) [t] w).isEmpty = false := by simpa using hnil
  have hok1 : regionFrameOkB σ a (some T) t w = true := by
    simp only [regionFrameOkBT, Bool.and_eq_true] at hok
    exact hok.1
  have F := regionFrameOkB_spec hok1 hnil
  have hrc : r.code = w.code.map (renRM (frameRen (regionFrameRoots a (some T) [t] w))) := by
    rw [← hgx]
    exact regionFrameCode_eq_map a (some T) [t] w
  have hrr : r.res = w.res.map (renOperand (frameRen (regionFrameRoots a (some T) [t] w))) := by
    rw [← hgx]
    simp [regionGateExpF, regionFrameRes, hne]
  simp only [regionCoB, regionCopy_some_callee, regionOut, Option.all, Bool.and_eq_true] at hg
  rw [hd] at hg
  obtain ⟨⟨⟨⟨⟨⟨-, hcs⟩, -⟩, hcls0⟩, hco⟩, hfix⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hce⟩, hren⟩, hobs⟩, hret⟩, hres⟩, hmg⟩, hnop⟩, hsite⟩, -⟩, himg⟩⟩ := hg
  obtain ⟨codeC, hcode⟩ := Option.isSome_iff_exists.mp hcs
  have hcc : calleeCodeT (some T) r.code = codeC := by
    simp only [calleeCodeT, hcode, Option.getD_some]
  rw [hcc] at hd hcls0 hco hfix hren hobs hret hres
  have hcells : d.cells = [] := List.isEmpty_iff.mp hce
  have hcellOuts : d.cellOuts = [] := by
    have h1 : d.cellOuts = d.cells.flatMap fun p =>
        if d.obs.contains p.1 then X86Backend.ImageAddrRouteW.outCells p.1 p.2 else [] := by
      rw [← hd]; rfl
    rw [h1, hcells]
    rfl
  rw [hcells, hcellOuts, List.append_nil] at himg
  have RF := renB_spec hren
  have E := entryB_spec (renImageB_entryB himg) sa
  have hSrc := E.argSrc hreg.stackIn
  have hU : ∀ j, j < σ.args.length → unren d.ps (renOf d.ps (argName j)) = argName j :=
    fun j hj => (RF.unr j hj).2
  have hle : x86Isa.StepLe (x86Isa.withProcs PT) :=
    x86Isa.withProcs_stepLe (x86Isa_refusesProcs PT)
  have hcl : (x86Isa.withProcs PT).CallLocal x86Isa (calleeAAT (some T)) (calleeAOT (some T)) := by
    rw [← haa, ← hao]
    exact x86Isa.withProcs_callLocal PT hk
  -- The summaries of the symbols of the table meet the shapes of their calls.
  have hTab : ∀ g sh args res, T.common g = some (sh, args, res) → ∃ pr, PT g = some pr ∧
      (∀ i, sh.arrArgs i = none → pr.arrArgs i = none) ∧ (sh.out = false → pr.RetWord) := by
    intro g sh args res hg'
    obtain ⟨c, hc', he⟩ := Option.map_eq_some_iff.mp hg'
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp (hc g c hc')
    refine ⟨pr, hpr, fun i hi => ?_, fun ho => ?_⟩
    · have h1 := congrFun haa g
      simp only [LprogIsa.Isa.procArrArgs, hpr, calleeAAT, Option.bind_some, hc'] at h1
      rw [h1]
      exact hi
    · have h1 := congrFun hao g
      cases hcr : c.res with
      | reg r =>
          simpa [LprogIsa.Isa.procOut, hpr, calleeAOT, hc', hcr, ProcSummary.RetWord] using h1
      | out n => simp [CalleeData.shape, hcr] at ho
  have hnames : ∀ g e, T.common g = some e → g ∈ T.names := by
    intro g e hg'
    obtain ⟨c, hc', -⟩ := Option.map_eq_some_iff.mp hg'
    have h1 := congrFun T.lookup_isSome g
    simp only [hc', Option.isSome_some] at h1
    simpa using h1.symm
  have hdaa : d.aa = calleeAAT (some T) := by rw [← hd]; rfl
  have hdao : d.ao = calleeAOT (some T) := by rw [← hd]; rfl
  have houts : d.outs = (regionRet σ exportReg t r.res).toList.map Prod.snd := by rw [← hd]; rfl
  -- The run of the exported code on the common names of the table, with the result copy.
  have hw0 : r0.res = w.res := by rw [← hw]; simp
  have hτ := F.ren
  have hτa : ∀ j, j < σ.args.length → frameRen (regionFrameRoots a (some T) [t] w) (argName j)
      = argName j := fun j hj => F.fix _ (by
    simp only [frameFixNames, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
  have hwn : ∀ i ∈ w.code, ∀ n ∈ instrNames i.1, faB n = false := fun i hi n hn =>
    F.names i (by simp [frameBody, hi]) n hn
  have hwc : ∀ i ∈ w.code, CondOK i := fun i hi => F.cond i (by simp [frameBody, hi])
  have h0 : (entryV σ (frameE body sa) sa (unren d.ps)).lpc = 0 := rfl
  obtain ⟨f1, t1, tF, t0, t1v, hrun1, hag, hlvm, harrO, hRF, harr1, -, hmv⟩ :=
    regionCommon_run_framed σ exportReg fn hp hr hw hτ hτa hwn hwc hrc hcode hfr hTab hnames sa _
      (entryV_abiEntry (sa := sa) (un := unren d.ps) E.argF E.argG
        fun j hj => (RF.unr j hj).1) V hV hT hcl fuel v hv
  -- The copies of the parameter registers in front.
  have hclsC : ∀ i ∈ regionCoCode σ exportReg t codeC r.res, CtlOK i := fun i hi =>
    (clsB_ctl_cond (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcls0 i hi)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcls0 i hi)).2).1
  have hlopA : ∀ i ∈ argBind σ exportReg, IsLopn i := movesOf_isLopn _
  obtain ⟨t2, hrun2, hsh2⟩ := JasminLsemMemFlagPrefix.lsemFuelMemF_prepend_calls hle
    hcl fn (argBind σ exportReg) (regionCoCode σ exportReg t codeC r.res) hlopA hclsC _ _ false
    false h0 (argBind_entryV E.argF E.argG hSrc false) f1 t1 hrun1
  -- The coalesced and renamed reference.
  obtain ⟨k1, s1, hrun3, harrs, hregs'⟩ := regionRef_run_calls hle hcl E sa hSrc hclsC hco
    (fun x hx => by simpa using List.all_eq_true.mp hfix x hx) RF _ t2 hrun2
  have hnopE : d.nop = selfNop d.pre.length
      (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) := by
    rw [← hd]; rfl
  have hrefF : d.ref = d.fused := by
    have h1 : d.ref = if d.cells.isEmpty then d.fused
        else d.pre ++ (X86Backend.CellFoldLReg.cellFoldLR d.cells []
          (d.fused.drop d.pre.length)).getD (d.fused.drop d.pre.length) := by
      rw [← hd]; rfl
    rw [h1, hce, ite_eq_left rfl]
  have hfusedE : d.fused
      = if d.sites then d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length) else d.nop := by
    rw [← hd]; rfl
  have hsplit : d.nop = d.pre ++ d.nop.drop d.pre.length := by
    conv_lhs => rw [← List.take_append_drop d.pre.length d.nop]
    rw [hnopE, selfNop_take, List.take_left']
    rfl
  have hobsE : d.obs = (regionCoObs t r.res).map fun A =>
      renOf d.ps (chainAliasO (calleeOutsT (some T))
        (regionCoCode σ exportReg t codeC r.res) A) := by
    rw [← hd]; rfl
  have hpre : d.pre = argBind σ exportReg ++ movesOf d.ps := by rw [← hd]; rfl
  have hren' : d.ren
      = (regionCoBody σ exportReg t codeC r.res (some T)).map (renRM (renOf d.ps)) := by
    rw [← hd]; rfl
  have hmerged : d.merged = d.ren.map (renRM (renOf d.tau)) := by rw [← hd]; rfl
  have harrsM : ∀ A ∈ regionCoObs t r.res,
      renOf d.ps (chainAliasO (calleeOutsT (some T)) (regionCoCode σ exportReg t codeC r.res) A)
          ∈ d.arrs
        ∧ renOf d.ps (chainAliasO (calleeOutsT (some T))
          (regionCoCode σ exportReg t codeC r.res) A) ∈ d.arrsM := by
    intro A hA
    rw [← hd]
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨A, hA, rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨A, hA, rfl⟩)⟩
  have hlop : ∀ i ∈ d.pre, IsLopn i := fun i hi => by
    rw [hpre] at hi
    exact (List.mem_append.mp hi).elim (movesOf_isLopn _ i) (movesOf_isLopn _ i)
  have hagP : ∀ i ∈ d.pre, ∀ (Q : JasminLsemMemLoop.LprogM) (s : LstateMF),
      (x86Isa.withProcs PT).step Q i s = x86Isa.step Q i s := fun i hi => by
    rw [hpre] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact X86Backend.ImageAddrSrcFuel.movesOf_agree hle hcl _ i hi
    · exact X86Backend.ImageAddrSrcFuel.movesOf_agree hle hcl _ i hi
  have h : (x86Isa.withProcs PT).lsemFuelMemF (singletonProgM fn (d.pre ++ d.ren)) k1
      { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
        = some s1 := by
    rw [hpre, hren']
    exact hrun3
  -- The register merge.
  have hrun : ∃ s' : LstateMF,
      (x86Isa.withProcs PT).lsemFuelMemF (singletonProgM fn (d.pre ++ d.merged)) k1
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn },
          zf := false } = some s'
      ∧ (∀ a ∈ d.arrs, s'.prog.base.larr a = s1.prog.base.larr a)
      ∧ ∀ y ∈ d.outs, s'.prog.base.reg.lvm y = s1.prog.base.reg.lvm y := by
    simp only [regionMergeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmg
    rcases hmg with hnil | ⟨hck, hout⟩
    · refine ⟨s1, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      rw [hmerged, hnil, map_renRM_renOf_nil]
      exact h
    · rw [hdaa, hdao] at hck
      obtain ⟨s', hs', hrg, har⟩ := regCo_run_calls hle hcl hlop hagP hck _ rfl false k1 s1 h
      rw [← hmerged] at hs'
      refine ⟨s', hs', har, fun y hy => ?_⟩
      have hy' := List.all_eq_true.mp hout y hy
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hy'
      have := hrg y hy'.1
      rwa [hy'.2] at this
  obtain ⟨s', hs', har, hrg⟩ := hrun
  -- The array self-moves.
  simp only [regionNopB, Bool.and_eq_true] at hnop
  obtain ⟨hck, hout⟩ := hnop
  rw [hdaa, hdao] at hck
  obtain ⟨u0, hu0, hrg2, har2⟩ := selfNop_run_calls hle hcl hlop hagP hck _ rfl false k1 s' hs'
  rw [← hnopE] at hu0
  have hA0 : ∀ A ∈ regionCoObs t r.res, ∀ w n,
      u0.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
          (regionCoCode σ exportReg t codeC r.res) A)) w n
        = s1.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
          (regionCoCode σ exportReg t codeC r.res) A)) w n := by
    intro A hA w n
    unfold LstateM.getArr
    rw [har2 _ (harrsM A hA).2, har _ (harrsM A hA).1]
  have hY0 : ∀ y ∈ d.outs, u0.prog.base.reg.lvm y = s1.prog.base.reg.lvm y := by
    intro y hy
    have hy' := List.all_eq_true.mp hout y hy
    rw [List.contains_eq_mem, decide_eq_true_eq] at hy'
    rw [hrg2 y hy', hrg y hy]
  -- The multiplication fusion.
  obtain ⟨kF, u, hu, hA2, hY2⟩ : ∃ (kF : Nat) (u : LstateMF),
      (x86Isa.withProcs PT).lsemFuelMemF (singletonProgM fn d.ref) kF
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn },
          zf := false } = some u
      ∧ (∀ A ∈ regionCoObs t r.res, ∀ w n,
        u.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
            (regionCoCode σ exportReg t codeC r.res) A)) w n
          = s1.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
            (regionCoCode σ exportReg t codeC r.res) A)) w n)
      ∧ ∀ y ∈ d.outs, u.prog.base.reg.lvm y = s1.prog.base.reg.lvm y := by
    rw [hrefF, hfusedE]
    cases hS : d.sites with
    | false => exact ⟨k1, u0, hu0, hA0, hY0⟩
    | true =>
        simp only [regionSitesB, hS, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsite
        obtain ⟨⟨hfuse, hk1⟩, hk2⟩ := hsite
        rw [hsplit] at hu0
        have habi := entryV_abiEntry (sa := sa) (un := unren d.ps) E.argF E.argG
          fun j hj => (RF.unr j hj).1
        obtain ⟨k', u', -, hrun', hag, -, -⟩ := fuseMulHi_lsemFuelMemF_pre_calls hle
          hcl hfuse fn _ u0 rfl
          (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact e64_of_abiEntryM habi x hx
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
              exact congrArg (·.1) (entryV_srcOf (un := unren d.ps) hSrc ha)) k1 hu0
        refine ⟨k', u', hrun', fun A hA w n => ?_, fun y hy => ?_⟩
        · have hkept : KeptN (renOf d.ps (chainAliasO (calleeOutsT (some T))
              (regionCoCode σ exportReg t codeC r.res) A)) := by
            have hm : renOf d.ps (chainAliasO (calleeOutsT (some T))
                (regionCoCode σ exportReg t codeC r.res) A) ∈ d.obs := by
              rw [hobsE]
              exact List.mem_map.mpr ⟨A, hA, rfl⟩
            simpa [KeptN] using List.all_eq_true.mp hk1 _ hm
          rw [← hA0 A hA w n]
          unfold LstateM.getArr
          rw [hag.arr _ hkept]
        · rw [← hY0 y hy]
          exact hag.reg y (by simpa [KeptN] using List.all_eq_true.mp hk2 y hy)
  -- The states before the reference: the copies in front and the common names.
  have hArr : ∀ A w n, t2.prog.base.getArr A w n = tF.prog.base.getArr A w n := by
    intro A w n
    unfold LstateM.getArr
    rw [hsh2.base, ← harr1]
    rfl
  have hLv : ∀ y, t2.prog.base.reg.lvm y = t1.prog.base.reg.lvm y := by
    intro y
    rw [hsh2.base]
    rfl
  obtain ⟨hsep, -, hacorr, hpc0, hbnd⟩ := renImage_entry_nil himg hU sa hreg fn []
  refine ⟨kF, u, hu, hcb, hsep,
    fun X => (renImage_entry_nil himg hU sa hreg fn X).2.1, hacorr,
    hpc0, hbnd, fun sa' hcellsB hregsB => ?_⟩
  have hopF : ∀ op, r0.res = [op] → ∃ opF, r.res = [opF]
      ∧ operandName opF = frameRen (regionFrameRoots a (some T) [t] w) (operandName op) :=
    fun op hop => ⟨_, by rw [hrr, ← hw0, hop]; rfl, operandName_renOperand hτ.fix op⟩
  cases t with
  | stackArr wd m =>
      obtain ⟨op, hop, harr⟩ := hag.decodeArrM_single
      replace harr := (getArr_of_larr_eq _ _
        (harrO _ (by simp [regionWebsObs, hop]))).trans harr
      have hNop : faB (operandName op) = false :=
        faB_operandName (F.res op (by rw [← hw0, hop]; simp)) hτ.emp
      obtain ⟨opF, hrop, hopn⟩ := hopF op hop
      have hmem : operandName opF ∈ regionCoObs (.stackArr wd m) r.res := by
        simp [regionCoObs, hrop]
      have hN := List.all_eq_true.mp hobs _ hmem
      rw [List.contains_eq_mem, decide_eq_true_eq] at hN
      rw [hrop] at hres
      simp only [regionResultB, List.map] at hres
      split at hres
      · rename_i RA k' op' hσ hop'
        obtain rfl := (List.cons.inj hop').1
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hk⟩, hA⟩, hslot⟩ := hres
        obtain ⟨arr, harr', hww⟩ := hcellsB _ _ _ hslot
        have hgo := (hA2 _ hmem 64 m).trans ((harrs _ hmem hN 64 m).trans (hArr _ 64 m))
        rw [hrop] at hgo
        have hF2 : tF.prog.base.getArr (operandName opF) 64 m
            = t0.prog.base.getArr (operandName op) 64 m := by
          rw [hopn]
          exact hRF.1.getArr hNop 64 m
        have h2 : t0.prog.base.getArr (operandName op) 64 m = some _ := harr
        have harr2 : u.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
            (regionCoCode σ exportReg (.stackArr 64 m) codeC [opF]) (operandName opF))) 64 m
              = some arr :=
          harr'
        rw [hgo, hF2, h2] at harr2
        obtain rfl := Option.some.inj harr2
        have hbase : abiBase (abiReg σ) sa
            (chainAliasO (calleeOutsT (some T))
              (regionCoCode σ exportReg (.stackArr 64 m) codeC [opF]) (operandName opF))
              = sa.regs RA := by
          have hA' : abiReg σ (chainAliasO (calleeOutsT (some T))
              (regionCoCode σ exportReg (.stackArr 64 m) codeC [opF]) (operandName opF))
              = some RA := hA
          simp only [abiBase, hA']
        exact resultOf_words (σ := σ) (sa' := sa') (by rw [hσ, hk])
          fun j hj => by rw [← hbase]; exact hww j hj
      · cases hres
  | reg wd =>
      obtain ⟨op, hop, hval⟩ := hag.getW_single
      replace hval := (show t0.prog.base.reg.getW (operandName op) wd
          = t1v.prog.base.reg.getW (operandName op) wd by
        unfold LstateN.getW
        rw [hlvm]).trans hval
      have hNop : faB (operandName op) = false :=
        faB_operandName (F.res op (by rw [← hw0, hop]; simp)) hτ.emp
      obtain ⟨opF, hrop, hopn⟩ := hopF op hop
      rw [hrop] at hres
      simp only [regionResultB, List.map] at hres
      split at hres
      · rename_i RA op' hσ hop'
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hgp⟩, hph⟩, hfrm⟩ := hres
        have hret' : regionRet σ exportReg (JasminTy.reg 64) r.res
            = some (operandName opF, exportReg RA) := by
          simp only [regionRet, hσ, hrop]
        rw [hret'] at hret
        simp only [Option.toList_some, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hret
        have houtR : exportReg RA ∈ d.outs := by
          rw [houts, hret']
          simp
        have hlvRA : u.prog.base.reg.lvm (exportReg RA)
            = t0.prog.base.reg.lvm (operandName op) := by
          have h3 := hregs' (exportReg RA) hret.1
          rw [hret.2] at h3
          rw [hY2 _ houtR, h3, hLv, hmv _ _ hret', hopn]
          exact hRF.1.1.2 _ hNop
        have hR := hregsB (exportReg RA) houtR hgp hfrm
        unfold LstateN.getW at hR hval
        rw [hlvRA, hval, hph] at hR
        unfold AbiLayout.ResultOf
        rw [hσ]
        simp only [Haxc.ResultKind.read, ← Option.some.inj hR]
        rfl
      · cases hres
  | _ => simp [regionResultB] at hres
/-! ## 5. The results of the back half at the gate export -/

/-- **A result of `regionBackF` at one linked function**: the statement of
    `regionBack_spec_linked` with the gate at `regionGateExpF` of the webs `w` and the side
    conditions `regionFrameOkBT` at the one-entry table. -/
theorem regionBackF_spec_linked {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {c : CalleeData} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBackF σ a p [c] = some (P, bytes))
    (hcf : p.callFree = false) :
    regionExportableB (legalizeRegion p) = true
      ∧ ∃ r0 w b cert, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
      ∧ regionWebs (regionWebsEx σ exportReg) r0 (calleeAA (some c)) (calleeAO (some c)) = w
      ∧ regionFrameOkBT σ a (CalleeTab.one c) t w = true
      ∧ calleeBytes (some (CalleeTab.one c)) b = some bytes
      ∧ regionCoB σ exportReg b t (regionGateExpF a (some (CalleeTab.one c)) t w).code
          (regionGateExpF a (some (CalleeTab.one c)) t w).res cert (some (CalleeTab.one c))
          a.fname = true
      ∧ ∃ P0, regionLprogC a (legalizeRegion p) (some (CalleeTab.one c)) (regionWebsEx σ exportReg)
          = some (P0, cert) := by
  unfold regionBackF at h
  split at h
  · rename_i hB
    split at h
    · rename_i r hr
      split at h
      · rename_i callee hc
        cases callee with
        | none =>
          rw [← legalizeRegion_callFree_eq, regionCallee_callFree hc] at hcf
          cases hcf
        | some T' =>
          obtain rfl := regionCallee_singleton hc
          split at h
          · rename_i P0 cert hP
            obtain ⟨b, hbs, hg⟩ := regionEncode_spec_callee h
            simp only [regionGateOkBF, Bool.and_eq_true] at hg
            exact ⟨hB, r, _, b, cert, hr, rfl, hg.1.1, hbs, hg.1.2, P0, hP⟩
          · cases h
      · cases h
    · cases h
  · cases h

/-- **The table of a result of `regionBackF`**: the statement of `regionBack_spec_callee` at
    `regionBackF`. -/
theorem regionBackF_spec_callee {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {linked : List CalleeData} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBackF σ a p linked = some (P, bytes))
    (hcf : p.callFree = false) :
    ∃ T : CalleeTab, (∃ r0, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
        ∧ regionCallee linked (legalizeRegion p) r0.code = some (some T))
      ∧ T.fns.Sublist linked ∧ T.fns ≠ [] ∧ T.names.Nodup ∧ (∀ c ∈ T.fns, c.bytes ≠ [])
      ∧ ∃ pr : List X86Backend.LprogBytesDecode.RInstr,
        σ.ctCheckRXT T.clobB (T.ctIfc pr.length) T.frame (T.ctDst pr.length) pr = true
        ∧ ∀ q : CalleeData → List X86Backend.LprogBytesDecode.RInstr,
          (∀ c ∈ T.fns, X86Backend.LprogBytesDecode.decodeLprog c.bytes = some (q c)) →
          (∀ c ∈ T.fns, ∀ tg, X86Backend.LprogBytesDecode.RInstr.call tg ∉ q c)
          ∧ X86Backend.LprogBytesLinkReloc.RegionBlocks T.bytes T.names
              (fun g => T.entryOff (T.symPos g)) (fun g => T.entryIdx (T.symPos g))
              (X86Backend.LprogBytesLinkReloc.regionCode (T.regionEntries q))
              (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))
          ∧ X86Backend.LprogBytesDecode.decodeLprog bytes
            = some (pr ++ X86Backend.LprogBytesLink.shiftProg pr.length
              (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries q))) := by
  obtain ⟨T, r0, hr0, hcT, -, w, r, b, cert, -, -, -, hbs, hg, hct, -⟩ := regionBackF_spec_tab h hcf
  have hnd : T.names.Nodup := by
    have hg' := hg
    simp only [regionCoB, Option.all, Bool.and_eq_true] at hg'
    obtain ⟨⟨⟨⟨⟨⟨hnd0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hg'
    exact of_decide_eq_true hnd0
  obtain ⟨pr, hp, hctp⟩ := calleeCtB_tab hct
  obtain ⟨hpr, hnoc⟩ := regionCoB_callee hg
  have hne := regionCallee_fns_ne_nil hcT
  have hneB := (calleeBytes_tab hbs).2.1
  refine ⟨T, ⟨r0, hr0, hcT⟩, regionCallee_sublist hcT, hne, hnd, hneB, pr, hctp,
    fun q hdecq => ?_⟩
  have hnoq : ∀ c ∈ T.fns, ∀ tg, X86Backend.LprogBytesDecode.RInstr.call tg ∉ q c :=
    fun c hc => hnoc c hc _ (hdecq c hc)
  have hR := T.regionBlocks hne q hdecq hneB hnoq T.names (fun _ h => h)
  have hrs : ∀ i ∈ b, ∀ f, X86Backend.LprogBytes.remoteSym i.li_i = some f → f ∈ T.names :=
    regionCoB_remoteSym hg
  obtain ⟨pr', hp', hd⟩ := calleeBytes_decode hbs hpr hrs hR.decode
  rw [hp, Option.some.injEq] at hp'
  subst hp'
  exact ⟨hnoq, hR, hd⟩

section TreeChain

open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (nfCallSig NFCall eventEnv treeAt
  pureReader)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeExport (TSim CallRet)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (AllEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (EvOK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (TSim.siteMono
  tsim_and_of_allEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeWebs (resLen)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (evOK_common tsim_regionWebsOn
  refuseSummary)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesState movesState_larr
  movesState_target movesState_other renOf_of_not_mem)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagNestJoin (runStraightF)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut

/-- The returned operands `res` of a result of type `t` read in `s` as `v`: one operand whose
    register or array holds the value of `v`; no condition at a type without a register or
    array. -/
def ResVal (t : JasminTy) (res : List LOperand) (s : LstateM)
    (v : Ctxt.Valuation (d := jasminDialect) [t]) : Prop :=
  match t, v with
  | .reg w, v => ∃ op, res = [op] ∧ s.reg.getW (operandName op) w
      = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.reg w])
        (t := JasminTy.reg w) .here v)
  | .stackArr w n, v => ∃ op, res = [op]
      ∧ JasminLsemMemSourceTieUncond.decodeArrM s (operandName op) w n
      = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr w n])
        (t := JasminTy.stackArr w n) .here v)
  | _, _ => True

/-- A state that agrees with the returned operands reads them as the value. -/
theorem resVal_of_resAgrees {n D : Nat} {s : LstateM} {ops : List LOperand} {t : JasminTy}
    {v : Ctxt.Valuation (d := jasminDialect) [t]} (h : ResAgrees n D s ops v) :
    ResVal t ops s v := by
  cases t with
  | reg w => exact h.getW_single
  | stackArr w n => exact h.decodeArrM_single
  | _ => trivial

/-- **The end condition of the reference at a stage, over the reading of the result**: some
    state reads the returned operands `res` as `v`, the state `u` holds the array of each
    observed name `x` of `obs` of that state at `g x` and, for each pair `(x, y)` of `R`, the
    register `x` of that state at `y`, and `u` is at the counter `len` of the function `fn`. -/
def EndAtV (fn : String) (t : JasminTy) (res : List LOperand) (obs : List String)
    (g : String → String) (R : List (String × String)) (len : Nat)
    (v : Ctxt.Valuation (d := jasminDialect) [t]) (u : LstateMF) : Prop :=
  ∃ t₁ : LstateMF, ResVal t res t₁.prog.base v
    ∧ (∀ x ∈ obs, u.prog.base.larr (g x) = t₁.prog.base.larr x)
    ∧ (∀ p ∈ R, u.prog.base.reg.lvm p.2 = t₁.prog.base.reg.lvm p.1)
    ∧ u.prog.base.lpc = len ∧ u.prog.lfn = fn

/-- **The rewriting onto common names followed by a register copy, over the reading of the
    result**: `tsim_commonRet` with the end condition `EndAtV`. -/
theorem tsim_commonRetV {T : ProcTable} {tab : String → Option (CallShape × List String × String)}
    {N : List String} {fn : String} {B B' : List LinstrRM} (hB : commonCallsT? tab B = some B')
    (hc : CommonSimT T tab N B) {G : NFCall jasminDialect → Prop}
    (hev : ∀ e, G e → ∀ sh args res, tab e.name = some (sh, args, res) →
        (∀ i, sh.arrArgs i = none → arrArgsOf e.argTys i = none)
        ∧ (sh.out = false → resLen e.resTys = none))
    (ret : Option (String × String)) (hx : ∀ p ∈ ret.toList, p.1 ∉ N)
    {ty : JasminTy} {res : List LOperand} {obs : List String}
    {t : CallTree (nfCallSig jasminDialect) (Option (Ctxt.Valuation (d := jasminDialect) [ty]))}
    (hG : AllEv G t) {s : LstateMF} (h0 : s.prog.base.reg.lpc = 0)
    (h : TSim x86Isa (singletonProgM fn B)
      (fun e u => NFProgCallTreeExport.CallSite (singletonProgM fn B) e u ∧ G e)
      (CallRet (singletonProgM fn B)) t s
      (EndAtV fn ty res obs id (ret.toList.map fun p => (p.1, p.1)) B.length)) :
    TSim x86Isa (singletonProgM fn (B' ++ movesOf ret.toList))
      (fun e u => NFProgCallTreeExport.CallSite (singletonProgM fn (B' ++ movesOf ret.toList))
        e u ∧ G e)
      (CallRet (singletonProgM fn (B' ++ movesOf ret.toList))) t s
      (EndAtV fn ty res obs id ret.toList (B' ++ movesOf ret.toList).length) := by
  have h2 := NFProgCallTreeCommon.tsim_commonOn hB hc hev
    (Post' := EndAtV fn ty res obs id (ret.toList.map fun p => (p.1, p.1)) B'.length)
    (fun x u u' hR hP => by
      obtain ⟨L', hL', rfl⟩ := hR
      obtain ⟨t₁, hres, harr, hreg, hpc, hfn⟩ := hP
      refine ⟨t₁, hres, harr, fun p hp => ?_, ?_, hfn⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        change L' q.1 = _
        rw [hL' _ (hx q hq)]
        exact hreg _ hp
      · change expPosT _ _ u.prog.base.reg.lpc = _
        rw [show u.prog.base.reg.lpc = _ from hpc, ← commonCallsT?_length hB])
    (offRel_entryT _ _ _ h0) h
  have hz : ∀ x : LstateMF, Ascent.IsaCall.shiftPc 0 x = x := fun x => by
    simp only [Ascent.IsaCall.shiftPc, Nat.zero_add]
    rfl
  have h3 := NFProgCallTreeExportTransfer.tsim_relocate (pre := [])
    (Ascent.IsaCall.x86_stepRelocates fn [] B' (movesOf ret.toList))
    (Ascent.IsaCall.labelsFresh_of_labelsFreshB
      (by unfold Ascent.IsaCall.labelsFreshB; simp_all))
    (Post' := EndAtV fn ty res obs id (ret.toList.map fun p => (p.1, p.1)) B'.length)
    (fun x m hP => by rw [List.length_nil, hz]; exact hP)
    (TSim.siteMono (fun _ _ h => h.1) h2)
  rw [List.nil_append, List.length_nil, hz] at h3
  refine NFProgCallTreeExport.TSim.post (fun v m hP => ?_) (tsim_and_of_allEv hG h3)
  obtain ⟨t₁, hres, harr, hreg, hpc, hfn⟩ := hP
  cases ret with
  | none =>
      refine ⟨0, m, Steps.refl _ _ _, t₁, hres, harr, nofun, ?_, hfn⟩
      simp [hpc, movesOf]
  | some q =>
      obtain ⟨x, y⟩ := q
      obtain ⟨m', hs, hat', harr', hl⟩ := steps_movReg (dst := y) (src := x)
        (P := singletonProgM fn (B' ++ movesOf [(x, y)])) (k := B'.length) ⟨hfn, hpc⟩ (by
          change (B' ++ movesOf [(x, y)])[_]? = _
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl)
      refine ⟨1, m', hs, t₁, hres, fun z hz' => by rw [harr']; exact harr z hz',
        fun p hp => ?_, ?_, hat'.1⟩
      · obtain rfl : p = (x, y) := by simpa using hp
        rw [hl, ite_eq_left_of_eq_true _ _ (eq_self y)]
        exact hreg (x, x) (by simp)
      · rw [hat'.2]
        simp [movesOf]

/-- **The call tree of a calling body against the reference, from the call tree of the gate
    export**: the statement of `NFProgCallTreeRefChain.tsim_regionRef` with the call tree of the
    code of the gate export `r` given at the end condition `EndAtV`. -/
theorem tsim_regionRefG {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {r : Exported} {T : CalleeTab} {body : Lcmd}
    {cert : List (String × String)}
    (hg : regionCoB σ nm body t r.code r.res cert (some T) fn = true) {d : CoParts}
    (hd : regionCoParts σ nm body t (calleeCodeT (some T) r.code) r.res cert (some T) = d)
    {G : NFCall jasminDialect → Prop} (hGT : ∀ e, G e → EvOK T e)
    (sa : AState) (V : Ctxt.Valuation Γ) (_hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) (hG : AllEv G (treeAt pureReader eventEnv fuel p V))
    (h1 : TSim x86Isa (singletonProgM fn r.code)
      (fun e u => NFProgCallTreeExport.CallSite (singletonProgM fn r.code) e u ∧ G e)
      (CallRet (singletonProgM fn r.code)) (treeAt pureReader eventEnv fuel p V)
      { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
      (EndAtV fn t r.res (regionCoObs t r.res) id
        ((regionRet σ nm t r.res).toList.map fun q => (q.1, q.1)) r.code.length)) :
    TSim x86Isa (singletonProgM fn d.ref) (NFProgCallTreeExport.CallSite (singletonProgM fn d.ref))
      (CallRet (singletonProgM fn d.ref)) (treeAt pureReader eventEnv fuel p V)
      { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
      fun v u => (∀ sa' : AState,
        (∀ q A n, slotArrOf σ nm q = some (A, n) →
          ∃ arr, u.prog.base.getArr (renOf d.ps A) 64 n = some arr
            ∧ ∀ j (hj : j < n), read64 sa'.mem (cellAt (abiBase (abiReg σ) sa A) j) = arr ⟨j, hj⟩) →
        (∀ y ∈ d.outs, gpOk y = true → (frameMark (frameNames body) y).isNone = true →
          u.prog.base.reg.getW y 64 = some (sa'.regs (phys y))) →
        σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)))
        ∧ u.prog.base.lpc = d.ref.length ∧ u.prog.lfn = fn := by
  have hfr := regionFreshB_of_regionCoB hg
  simp only [regionFreshB, Bool.and_eq_true] at hfr
  have hx : ∀ q ∈ (regionRet σ nm t r.res).toList, q.1 ∉ commonNamesT T.common T.names :=
    fun q hq => by simpa using List.all_eq_true.mp hfr.2 q hq
  simp only [regionCoB, regionCopy_some_callee, regionOut, Option.all, Bool.and_eq_true] at hg
  rw [hd] at hg
  obtain ⟨⟨⟨⟨⟨⟨-, hcs⟩, -⟩, hcls0⟩, hco⟩, hfix⟩,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hce⟩, hren⟩, hobs⟩, hret⟩, hres⟩, hmg⟩, hnop⟩, hsite⟩, -⟩, himg⟩⟩ := hg
  obtain ⟨codeC, hcode⟩ := Option.isSome_iff_exists.mp hcs
  have hcc : calleeCodeT (some T) r.code = codeC := by
    simp only [calleeCodeT, hcode, Option.getD_some]
  rw [hcc] at hd hcls0 hco hfix hren hobs hret hres
  have houts : d.outs = (regionRet σ nm t r.res).toList.map Prod.snd := by rw [← hd]; rfl
  have hcells : d.cells = [] := List.isEmpty_iff.mp hce
  have hcellOuts : d.cellOuts = [] := by
    have h1 : d.cellOuts = d.cells.flatMap fun p =>
        if d.obs.contains p.1 then X86Backend.ImageAddrRouteW.outCells p.1 p.2 else [] := by
      rw [← hd]; rfl
    rw [h1, hcells]
    rfl
  rw [hcells, hcellOuts, List.append_nil] at himg
  have RF := renB_spec hren
  have E := entryB_spec (renImageB_entryB himg) sa
  have hSrc := E.argSrc hreg.stackIn
  have hU : ∀ j, j < σ.args.length → unren d.ps (renOf d.ps (argName j)) = argName j :=
    fun j hj => (RF.unr j hj).2
  have hdaa : d.aa = calleeAAT (some T) := by rw [← hd]; rfl
  have hdao : d.ao = calleeAOT (some T) := by rw [← hd]; rfl
  have hevA : ∀ e, G e → arrArgsOf e.argTys = calleeAAT (some T) e.name
      ∧ resLen e.resTys = calleeAOT (some T) e.name := hGT
  -- The webs of the export.
  have habi := entryV_abiEntry (sa := sa) (un := unren d.ps) E.argF E.argG
    fun j hj => (RF.unr j hj).1
  -- The rewriting onto the common names of the callee, and the result copy.
  have hnames : ∀ g e, T.common g = some e → g ∈ T.names := by
    intro g e hg'
    obtain ⟨c, hc', -⟩ := Option.map_eq_some_iff.mp hg'
    have h1 := congrFun T.lookup_isSome g
    simp only [hc', Option.isSome_some] at h1
    simpa using h1.symm
  have hTc : ∀ g sh args res, T.common g = some (sh, args, res) →
      ∃ pr, (fun _ => some refuseSummary : ProcTable) g = some pr
        ∧ (∀ i, sh.arrArgs i = none → pr.arrArgs i = none) ∧ (sh.out = false → pr.RetWord) :=
    fun _ _ _ _ _ => ⟨refuseSummary, rfl, fun _ _ => rfl, fun _ => rfl⟩
  have hcS := commonSimT_of_commonFreshT hTc hnames hfr.1
  have h2 := tsim_commonRetV hcode hcS (fun e he => evOK_common (hGT e he))
    (regionRet σ nm t r.res) hx hG rfl h1
  rw [show codeC ++ movesOf (regionRet σ nm t r.res).toList
    = regionCoCode σ nm t codeC r.res from rfl] at h2
  -- The coalescing of the array names.
  have h3 := NFProgCallTreeCoalesce.tsim_coalesceOn (LprogIsa.Isa.StepLe.refl _)
    (LprogIsa.Isa.CallLocal.refl x86Isa _ _) hco hevA
    (Post := EndAtV fn t r.res (regionCoObs t r.res) id
      (regionRet σ nm t r.res).toList (regionCoCode σ nm t codeC r.res).length)
    (Post' := EndAtV fn t r.res (regionCoObs t r.res)
      (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res))
      (regionRet σ nm t r.res).toList (regionCoCode σ nm t codeC r.res).length)
    (fun x u u' hR hP => by
      obtain ⟨-, -, -, hR, hfn, -⟩ := hR
      obtain ⟨t₁, hres, harr, hrg, hpc, hfn1⟩ := hP
      rw [hpc] at hR
      refine ⟨t₁, hres, fun y hy => ?_, fun q hq => ?_, ?_, hfn.trans hfn1⟩
      · rw [← harr y hy]
        exact hR.arr y (X86Backend.ImageCoalesceCfg.coCfgB_obs hco y hy)
      · rw [hR.reg]
        exact hrg q hq
      · rw [← hpc]
        exact X86Backend.ImageCoalesceCfg.coRel_lpc hR)
    (s := ⟨⟨entryV σ (frameE body sa) sa (unren d.ps), fn⟩, false⟩)
    (s' := ⟨⟨entryV σ (frameE body sa) sa (unren d.ps), fn⟩, false⟩)
    ⟨rfl, Nat.zero_le _, X86Backend.ConstGuard.guardInv_zero _ rfl,
      ⟨rfl, rfl, rfl, rfl, fun x hx => by
        rw [show _ = x from beq_iff_eq.mp (List.all_eq_true.mp hfix x hx)]⟩, rfl, rfl⟩ h2
  -- The renaming by the pairs, from the state after the copies of the parameter registers.
  have hpre : d.pre = argBind σ nm ++ movesOf d.ps := by rw [← hd]; rfl
  have hren' : d.ren = (regionCoBody σ nm t codeC r.res (some T)).map
      (renRM (renOf d.ps)) := by rw [← hd]; rfl
  set b1 : LstateM := { entryV σ (frameE body sa) sa (unren d.ps) with
    reg := { (entryV σ (frameE body sa) sa (unren d.ps)).reg with lpc := σ.args.length } }
    with hb1e
  have hb1 : runStraightF (argBind σ nm) (entryV σ (frameE body sa) sa (unren d.ps)) false
      = some (b1, false) := argBind_entryV E.argF E.argG hSrc false
  have hst : (argBind σ nm).all noStoreB = true := by
    have := RF.store
    rwa [List.append_nil] at this
  have hA : ∀ y, y ∈ loopNames (regionCoBody σ nm t codeC r.res (some T)) →
      b1.larr (renOf d.ps y) = b1.larr y := by
    intro y _
    rw [runStraightF_larr hst hb1]
    rcases renOf_cases d.ps y with he | ⟨p, hp, rfl, he⟩
    · rw [he]
    · rw [he]
      change entryArr σ (frameE body sa) sa (unren d.ps p.2)
        = entryArr σ (frameE body sa) sa (unren d.ps p.1)
      rw [unren_target RF.nd hp, unren_of_not_target fun q hq => RF.ts p hp q hq]
  have hRel : JasminLsemExportRewrites.RelF (renOf d.ps)
      (· ∈ loopNames (regionCoBody σ nm t codeC r.res (some T)))
      { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
      { prog := { base := (movesState d.ps b1).setLpc 0, lfn := fn }, zf := false } := by
    obtain ⟨hl, hm, hc, ho⟩ := movesState_larr d.ps b1
    refine ⟨⟨⟨rfl, fun y hy => ?_⟩, fun y hy => ?_, hm⟩, rfl, rfl, hc, ho⟩
    · change (movesState d.ps b1).reg.lvm (renOf d.ps y) = b1.reg.lvm y
      by_cases hm' : y ∈ d.ps.map Prod.fst
      · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hm'
        rw [RF.tgt p hp']
        exact movesState_target d.ps RF.nd RF.ts b1 p hp'
      · rw [renOf_of_not_mem hm']
        refine movesState_other d.ps b1 y fun hmem => ?_
        obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
        exact RF.fresh p hp' hy
    · change (movesState d.ps b1).larr (renOf d.ps y) = b1.larr y
      rw [hl]
      exact hA y hy
  have hNobs : ∀ y ∈ regionCoObs t r.res,
      chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res) y
        ∈ loopNames (regionCoBody σ nm t codeC r.res (some T)) := by
    intro y hy
    have := List.all_eq_true.mp hobs y hy
    rwa [List.contains_eq_mem, decide_eq_true_eq] at this
  have hretN : ∀ q ∈ (regionRet σ nm t r.res).toList,
      q.2 ∈ loopNames (regionCoBody σ nm t codeC r.res (some T)) ∧ renOf d.ps q.2 = q.2 := by
    intro q hq
    have := List.all_eq_true.mp hret q hq
    simpa only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq]
      using this
  have h4 := NFProgCallTreeRename.tsim_ren (LprogIsa.Isa.StepLe.refl x86Isa)
    (LprogIsa.Isa.CallLocal.refl x86Isa (fun _ _ => none) (fun _ => none)) RF.ren
    (JasminLsemExportRewrites.renProg_map fn _ (Nat.zero_le 1)
      (fun _ i _ hi => RF.names i (List.mem_of_getElem? hi))
      (fun _ i _ hi => RF.cond i (List.mem_of_getElem? hi)))
    (Post := EndAtV fn t r.res (regionCoObs t r.res)
      (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res))
      (regionRet σ nm t r.res).toList (regionCoCode σ nm t codeC r.res).length)
    (Post' := EndAtV fn t r.res (regionCoObs t r.res) (fun y => renOf d.ps
      (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res) y))
      (regionRet σ nm t r.res).toList (regionCoCode σ nm t codeC r.res).length)
    (fun x u u' hR hP => by
      obtain ⟨t₁, hres, harr, hrg, hpc, hfn⟩ := hP
      refine ⟨t₁, hres, fun y hy => (hR.1.1.2.1 _ (hNobs y hy)).trans (harr y hy),
        fun q hq => ?_, ?_, hR.1.2.1.trans hfn⟩
      · have h := hR.1.1.1.2 q.2 (hretN q hq).1
        rw [(hretN q hq).2] at h
        exact h.trans (hrg q hq)
      · rw [← hpc]
        exact hR.1.1.1.1)
    ⟨hRel, Nat.zero_le _⟩ (TSim.siteMono (fun _ _ h => h.1) h3)
  -- The copies in front.
  have hlop : ∀ i ∈ argBind σ nm ++ movesOf d.ps, IsLopn i := fun i hi =>
    (List.mem_append.mp hi).elim (movesOf_isLopn _ i) (movesOf_isLopn _ i)
  have h5 := NFProgCallTreeExportTransfer.tsim_relocate
    (Ascent.IsaCall.x86_stepRelocates fn (argBind σ nm ++ movesOf d.ps)
      ((regionCoBody σ nm t codeC r.res (some T)).map (renRM (renOf d.ps))) [])
    (Ascent.IsaCall.labelsFresh_of_labelsFreshB (List.all_eq_true.mpr fun i hi => by
      obtain ⟨_, _, _, hd⟩ := hlop i hi
      simp [hd]))
    (Post := EndAtV fn t r.res (regionCoObs t r.res) (fun y => renOf d.ps
      (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res) y))
      (regionRet σ nm t r.res).toList (regionCoCode σ nm t codeC r.res).length)
    (Post' := EndAtV fn t r.res (regionCoObs t r.res) (fun y => renOf d.ps
      (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res) y))
      (regionRet σ nm t r.res).toList (d.pre ++ d.ren).length)
    (fun x u hP => by
      obtain ⟨t₁, hres, harr, hrg, hpc, hfn⟩ := hP
      refine ⟨t₁, hres, harr, hrg, ?_, hfn⟩
      change (argBind σ nm ++ movesOf d.ps).length + u.prog.base.lpc = _
      rw [hpc, hpre, hren']
      simp [regionCoBody, Nat.add_assoc]) h4
  rw [List.append_nil, ← hpre, ← hren'] at h5
  replace h5 := tsim_and_of_allEv hG h5
  -- The state after the copies in front.
  set X : LstateMF := Ascent.IsaCall.shiftPc d.pre.length
    { prog := { base := (movesState d.ps b1).setLpc 0, lfn := fn }, zf := false } with hX
  have hXpc : X.prog.base.lpc = d.pre.length := rfl
  set g : String → String := fun y => renOf d.ps
    (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res) y)
    with hgdef
  have hobsE : ∀ y ∈ regionCoObs t r.res, g y ∈ d.obs := by
    intro y hy
    have h1 : d.obs = (regionCoObs t r.res).map g := by
      rw [hgdef, ← hd]
      rfl
    rw [h1]
    exact List.mem_map.mpr ⟨y, hy, rfl⟩
  have harrs : ∀ y ∈ regionCoObs t r.res, g y ∈ d.arrs ∧ g y ∈ d.arrsM := by
    intro y hy
    have h1 : d.arrs = arrNames d.ren ++ callArrNames d.aa d.ao d.ren ++ d.obs := by
      rw [← hd]; rfl
    have h2 : d.arrsM = arrNames d.merged ++ callArrNames d.aa d.ao d.merged ++ d.obs := by
      rw [← hd]; rfl
    rw [h1, h2]
    exact ⟨List.mem_append_right _ (hobsE y hy), List.mem_append_right _ (hobsE y hy)⟩
  have hlopP : ∀ i ∈ d.pre, IsLopn i := hpre ▸ hlop
  have hmerged : d.merged = d.ren.map (renRM (renOf d.tau)) := by rw [← hd]; rfl
  -- The register merge.
  simp only [regionMergeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmg
  have h6 : TSim x86Isa (singletonProgM fn (d.pre ++ d.merged))
      (fun e u => NFProgCallTreeExport.CallSite (singletonProgM fn (d.pre ++ d.merged)) e u ∧ G e)
      (CallRet (singletonProgM fn (d.pre ++ d.merged))) (treeAt pureReader eventEnv fuel p V) X
      (EndAtV fn t r.res (regionCoObs t r.res) g (regionRet σ nm t r.res).toList
        (d.pre ++ d.merged).length) := by
    rcases hmg with hnil | ⟨hck, hout⟩
    · rw [hmerged, hnil, map_renRM_renOf_nil]
      exact h5
    · rw [hdaa, hdao] at hck
      rw [hmerged]
      have hck' := hck
      simp only [regCoB, Bool.and_eq_true, beq_iff_eq] at hck'
      obtain ⟨⟨⟨-, hAN⟩, hent⟩, -⟩ := hck'
      refine NFProgCallTreeLive.tsim_liveOn (LprogIsa.Isa.StepLe.refl x86Isa)
        (LprogIsa.Isa.CallLocal.refl x86Isa _ _) (liveCert_of_regCoB fn hlopP hck)
        (liveCalls_of_regCoB fn hck) hevA (fun x u u' hR hP => ?_) ?_ h5
      · obtain ⟨t₁, hres, harr, hrg, hpc, hfn⟩ := hP
        refine ⟨t₁, hres, fun y hy => ?_, fun q hq => ?_, ?_, hR.1.2.1.trans hfn⟩
        · have h1 := hR.1.1.2.1 (g y) (harrs y hy).1
          rw [show renOf d.tau (g y) = g y by
            simpa using List.all_eq_true.mp hAN (g y) (harrs y hy).1] at h1
          rw [h1]
          exact harr y hy
        · have hy' := List.all_eq_true.mp hout q.2 (by rw [houts]; exact List.mem_map_of_mem hq)
          simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq]
            at hy'
          have h1 := hR.1.1.1.2 q.2 (by
            simp only [liveAt, hpc, Nat.min_self]
            exact List.mem_cons_of_mem _ hy'.1)
          rw [hy'.2] at h1
          exact h1.trans (hrg q hq)
        · exact hR.1.1.1.1.trans (hpc.trans (by simp))
      · refine ⟨⟨⟨⟨rfl, fun y hy => ?_⟩, fun y hy => ?_, rfl⟩, rfl, rfl, rfl, rfl⟩, hXpc.ge⟩
        · rw [show renOf d.tau y = y by
            simpa using List.all_eq_true.mp hent y (by rwa [hXpc] at hy)]
        · rw [show renOf d.tau y = y by simpa using List.all_eq_true.mp hAN y hy]
  -- The array self-moves.
  have hnopE : d.nop = selfNop d.pre.length
      (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) := by
    rw [← hd]; rfl
  simp only [regionNopB, Bool.and_eq_true] at hnop
  obtain ⟨hck2, hout2⟩ := hnop
  rw [hdaa, hdao] at hck2
  have hlow : ∀ j, j < d.pre.length → selfPairB d.pre.length
      (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) j = false :=
    fun j hj => by simp [selfPairB, Nat.not_le.mpr hj]
  have hsec : (decide (0 < d.pre.length) && selfPairB d.pre.length
      (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged)
        (d.pre.length - 1)) = false := by
    rcases Nat.eq_zero_or_pos d.pre.length with h0 | h0
    · rw [h0]; rfl
    · rw [hlow (d.pre.length - 1) (by omega), Bool.and_false]
  have h7 := NFProgCallTreeSelfNop.tsim_selfNopOn (LprogIsa.Isa.StepLe.refl x86Isa)
    (LprogIsa.Isa.CallLocal.refl x86Isa _ _) (liveCert_of_regCoB fn hlopP hck2)
    (liveCalls_of_regCoB fn hck2) hevA
    (Post := EndAtV fn t r.res (regionCoObs t r.res) g
      (regionRet σ nm t r.res).toList (d.pre ++ d.merged).length)
    (Post' := EndAtV fn t r.res (regionCoObs t r.res) g
      (regionRet σ nm t r.res).toList (d.pre ++ d.merged).length)
    (fun x u u' hR hP => by
      obtain ⟨t₁, hres, harr, hrg, hpc, hfn⟩ := hP
      rcases hR with ⟨hR, -, -, -⟩ | ⟨s₀, s₀', t', a, z, sc, w', n, -, -, -, hj, -, -, hld, -⟩
      · refine ⟨t₁, hres, fun y hy => (hR.1.2.1 (g y) (harrs y hy).2).trans (harr y hy),
          fun q hq => ?_, hR.1.1.1.trans hpc, hR.2.1.trans hfn⟩
        have hy' := List.all_eq_true.mp hout2 q.2 (by rw [houts]; exact List.mem_map_of_mem hq)
        rw [List.contains_eq_mem, decide_eq_true_eq] at hy'
        exact (hR.1.1.2 q.2 (by
          simp only [liveAt, hpc, Nat.min_self]
          exact List.mem_cons_of_mem _ hy')).trans (hrg q hq)
      · exfalso
        have hnx := X86Backend.AllocCheck.LcmdCFG.evalInstrPMemF_next _ _ s₀ u hld
        have hlt := (List.getElem?_eq_some_iff.mp hj).1
        have h2 : u.prog.base.lpc = s₀.prog.base.lpc + 1 := hnx.2
        omega)
    (Or.inl ⟨⟨⟨⟨rfl, fun _ _ => rfl⟩, fun _ _ => rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, hXpc.ge,
      by rw [hXpc]; exact hsec, rfl⟩) h6
  rw [← hnopE] at h7
  -- The steps of the copies in front.
  have hrunPre : runStraightF d.pre (entryV σ (frameE body sa) sa (unren d.ps)) false
      = some (movesState d.ps b1, false) := by
    rw [hpre, JasminLsemAddrMem.runStraightF_append, hb1, Option.bind_some,
      JasminLsemRenameLoop.runStraightF_movesOf]
  have hposN : ∀ j, j < d.pre.length →
      (singletonProgM fn d.nop).body[(entryV σ (frameE body sa) sa (unren d.ps)).lpc + j]?
        = d.pre[j]? := fun j hj => by
    change d.nop[0 + j]? = _
    rw [Nat.zero_add, hnopE, selfNop, List.getElem?_mapIdx, List.getElem?_append_left hj,
      hlow j hj]
    have h1 : (decide (0 < j) && selfPairB d.pre.length
        (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) (j - 1))
        = false := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · rw [hlow (j - 1) (by omega), Bool.and_false]
    rw [h1]
    cases d.pre[j]? <;> rfl
  have hsteps := NFProgCallTreeExpand.steps_of_runStraightF (I := x86Isa)
    (singletonProgM fn d.nop) fn rfl d.pre _ false _ false hlopP (fun _ _ _ _ => rfl) hposN
    hrunPre
  have hXe : X = { prog := { base := movesState d.ps b1, lfn := fn }, zf := false } := by
    have hml : (movesState d.ps b1).lpc = d.pre.length := by
      rw [JasminLsemMemFlagNestJoin.runStraightF_lpc _ _ _ _ _ hrunPre]
      exact Nat.zero_add _
    change goto _ (d.pre.length + 0) = _
    rw [Nat.add_zero, ← hml]
    rfl
  rw [← hXe] at hsteps
  have h8 := NFProgCallTreeExport.TSim.steps hsteps h7
  -- The multiplication fusion.
  have hrefF : d.ref = d.fused := by
    have h1 : d.ref = if d.cells.isEmpty then d.fused
        else d.pre ++ (X86Backend.CellFoldLReg.cellFoldLR d.cells []
          (d.fused.drop d.pre.length)).getD (d.fused.drop d.pre.length) := by
      rw [← hd]; rfl
    rw [h1, hce, ite_eq_left rfl]
  have hfusedE : d.fused
      = if d.sites then d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length) else d.nop := by
    rw [← hd]; rfl
  have hsplit : d.nop = d.pre ++ d.nop.drop d.pre.length := by
    conv_lhs => rw [← List.take_append_drop d.pre.length d.nop]
    rw [hnopE, selfNop_take, List.take_left']
    rfl
  have h9 : TSim x86Isa (singletonProgM fn d.ref)
      (NFProgCallTreeExport.CallSite (singletonProgM fn d.ref))
      (CallRet (singletonProgM fn d.ref)) (treeAt pureReader eventEnv fuel p V)
      { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
      (fun v u => (∃ t₁ : LstateMF, ResVal t r.res t₁.prog.base v
        ∧ (∀ y ∈ regionCoObs t r.res, u.prog.base.larr (g y) = t₁.prog.base.larr y)
        ∧ ∀ q ∈ (regionRet σ nm t r.res).toList,
          u.prog.base.reg.lvm q.2 = t₁.prog.base.reg.lvm q.1)
        ∧ u.prog.base.lpc = d.ref.length ∧ u.prog.lfn = fn) := by
    rw [hrefF, hfusedE]
    replace h8 := TSim.siteMono (fun _ _ h => h.1) h8
    cases hS : d.sites with
    | false =>
        refine NFProgCallTreeExport.TSim.mono
          (fun v u ⟨t₁, hres, harr, hrg, hpc, hfn⟩ => ⟨⟨t₁, hres, harr, hrg⟩, ?_, hfn⟩) h8
        simp only [Bool.false_eq_true, ite_false]
        rw [hpc, hnopE]
        simp [selfNop]
    | true =>
        simp only [regionSitesB, hS, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsite
        obtain ⟨⟨hfuse, hk1⟩, hk2⟩ := hsite
        set loop := d.nop.drop d.pre.length with hloop
        have hw : ∀ i ∈ loop, JasminLsemFuseMulHi.wireOK i.1 = true := fun i hi =>
          JasminLsemFuseMulHi.wireOK_of_fuseOKL hfuse i (List.mem_append_right _ hi)
        have heq : JasminLsemFuseMulHi.expI
            (JasminLsemFuseMulHi.fuseE (JasminLsemFuseMulHi.fuseLoPre d.pre loop))
            (d.pre ++ loop) 0 = d.pre ++ fuseMulHiRM loop := by
          rw [JasminLsemFuseMulHi.expI_append, Nat.zero_add,
            JasminLsemFuseMulHi.fuseMulHiRM_eq loop hw]
          congr 1
          · exact JasminLsemFuseMulHi.expI_fuseE_none d.pre 0 (fun k hk => by
              rw [Nat.zero_add, JasminLsemFuseMulHi.fuseLoPre,
                List.getElem?_append_left (by rw [List.length_replicate]; exact hk)]
              simp [hk])
          · have := JasminLsemFuseMulHi.expI_fuseE_shift
              (L := JasminLsemFuseMulHi.fuseLoPre d.pre loop)
              (L' := JasminLsemFuseMulHi.fuseLo loop) d.pre.length
              (fun k => by simp [JasminLsemFuseMulHi.fuseLoPre, List.getElem?_append_right])
              loop 0
            rwa [Nat.add_zero] at this
        have hL : ∀ (k : Nat) (i : LinstrRM) (dd : String), (d.pre ++ loop)[k]? = some i →
            (JasminLsemFuseMulHi.fuseLoPre d.pre loop)[k]? = some (some dd) →
            LprogIsa.shadowCall? i.1 = none := by
          intro k i dd hk hdd
          by_cases hkp : k < d.pre.length
          · rw [JasminLsemFuseMulHi.fuseLoPre,
              List.getElem?_append_left (by rw [List.length_replicate]; exact hkp)] at hdd
            simp [hkp] at hdd
          · have hkp' : d.pre.length ≤ k := Nat.le_of_not_lt hkp
            rw [JasminLsemFuseMulHi.fuseLoPre,
              List.getElem?_append_right (by rw [List.length_replicate]; exact hkp'),
              List.length_replicate] at hdd
            rw [List.getElem?_append_right hkp'] at hk
            obtain ⟨w', hw', hsw⟩ := JasminLsemFuseMulHi.fuseLoAux_site [] _ _ dd hdd
            rw [List.getElem?_map, hk] at hw'
            obtain rfl := (Option.some.inj hw').symm
            exact hsw
        have hE : JasminLsemFuseMulHi.E64 (fuseRegs σ nm)
            (entryV σ (frameE body sa) sa (unren d.ps)) := fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · exact X86Backend.FuseMulHiAbi.e64_of_abiEntryM habi x hx
          · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            exact congrArg (·.1) (entryV_srcOf (un := unren d.ps) hSrc ha)
        rw [hsplit] at h8
        have hlenN : (d.pre ++ d.merged).length = (d.pre ++ loop).length := by
          rw [← hsplit, hnopE]
          simp [selfNop]
        rw [ite_eq_left rfl, ← heq]
        refine NFProgCallTreeExpand.tsim_fuse hfuse hL
          (fun v u u' hR ⟨t₁, hres, harr, hrg, hpc, hfn⟩ =>
            ⟨⟨t₁, hres, fun y hy => ?_, fun q hq => ?_⟩, ?_, hR.lfn.trans hfn⟩)
          ⟨rfl, rfl, rfl, JasminLsemFuseMulHi.Agree.refl _,
            JasminLsemFuseMulHi.finv_start _ _ 0 _ _ (JasminLsemFuseMulHi.blk_zero _) hE⟩ h8
        · have hkept : JasminLsemFuseMulHi.KeptN (g y) := by
            simpa [JasminLsemFuseMulHi.KeptN] using List.all_eq_true.mp hk1 _ (hobsE y hy)
          rw [hR.base.arr _ hkept]
          exact harr y hy
        · have hkept : JasminLsemFuseMulHi.KeptN q.2 := by
            simpa [JasminLsemFuseMulHi.KeptN] using
              List.all_eq_true.mp hk2 _ (by rw [houts]; exact List.mem_map_of_mem hq)
          rw [hR.base.reg _ hkept]
          exact hrg q hq
        · rw [hR.pc, hpc, hlenN, JasminLsemFuseMulHi.pcI, List.take_of_length_le (le_refl _)]
  refine NFProgCallTreeExport.TSim.mono
    (fun v u ⟨hP, hpc, hfn⟩ => ⟨fun sa' hcellsB hregsB => ?_, hpc, hfn⟩) h9
  obtain ⟨t₁, hagr, harrU, hrgU⟩ := hP
  cases t with
  | stackArr w m =>
      obtain ⟨op, hop, harr⟩ := hagr
      have hmem : operandName op ∈ regionCoObs (.stackArr w m) r.res := by
        simp [regionCoObs, hop]
      rw [hop] at hres
      simp only [regionResultB, List.map] at hres
      split at hres
      · rename_i RA k' op' hσ hop'
        obtain rfl := (List.cons.inj hop').1
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hk⟩, hA⟩, hslot⟩ := hres
        obtain ⟨arr, harr', hw⟩ := hcellsB _ _ _ hslot
        have harr2 : u.prog.base.getArr (g (operandName op)) 64 m = some arr := harr'
        rw [getArr_of_larr_eq _ _ (harrU _ hmem)] at harr2
        have h2 : t₁.prog.base.getArr (operandName op) 64 m = some _ := harr
        rw [h2] at harr2
        obtain rfl := Option.some.inj harr2
        have hbase : abiBase (abiReg σ) sa
            (chainAliasO (calleeOutsT (some T))
              (regionCoCode σ nm (.stackArr 64 m) codeC [op]) (operandName op))
              = sa.regs RA := by
          have hA' : abiReg σ (chainAliasO (calleeOutsT (some T))
              (regionCoCode σ nm (.stackArr 64 m) codeC [op]) (operandName op)) = some RA := hA
          simp only [abiBase, hA']
        exact resultOf_words (σ := σ) (sa' := sa') (by rw [hσ, hk])
          fun j hj => by rw [← hbase]; exact hw j hj
      · cases hres
  | reg w =>
      obtain ⟨op, hop, hval⟩ := hagr
      rw [hop] at hres
      simp only [regionResultB, List.map] at hres
      split at hres
      · rename_i RA op' hσ hop'
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hgp⟩, hph⟩, hfrm⟩ := hres
        have hret' : regionRet σ nm (JasminTy.reg 64) r.res
            = some (operandName op, nm RA) := by
          simp only [regionRet, hσ, hop]
        have houtR : nm RA ∈ d.outs := by
          rw [houts, hret']
          simp
        have hlvRA := hrgU (operandName op, nm RA) (by rw [hret']; simp)
        have hR := hregsB (nm RA) houtR hgp hfrm
        unfold JasminLsemWidthN.LstateN.getW at hR hval
        rw [hlvRA, hval, hph] at hR
        unfold AbiLayout.ResultOf
        rw [hσ]
        simp only [Haxc.ResultKind.read, ← Option.some.inj hR]
        rfl
      · cases hres
  | _ => simp [regionResultB] at hres

/-- **A reading of the result in a state is a reading in a related renamed state**: a state `t₁`
    that agrees with the returned operands `res` at `v`, and a state `m` that has its
    registers and the arrays of the returned names, give the reading `ResVal` of the renamed
    operands in a state `m'` that `RelF` relates to `m`. -/
theorem resVal_ren {τ : String → String} {N : String → Prop} (hren : RenOn τ N)
    {m m' t₁ : LstateMF} (hR : RelF τ N m m') (hlv : m.prog.base.reg.lvm = t₁.prog.base.reg.lvm)
    {res : List LOperand}
    (harr : ∀ x ∈ res.map operandName, m.prog.base.larr x = t₁.prog.base.larr x)
    (hN : ∀ o ∈ res, N (operandName o)) {n D : Nat} {t : JasminTy}
    {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (h : ResAgrees n D t₁.prog.base res v) : ResVal t (res.map (renOperand τ)) m'.prog.base v := by
  cases t with
  | reg w =>
    obtain ⟨op, rfl, hget⟩ := h.getW_single
    refine ⟨renOperand τ op, rfl, ?_⟩
    rw [operandName_renOperand hren.fix, hR.getW_eq (hN op (by simp))]
    grind [LstateN.getW]
  | stackArr w n =>
    obtain ⟨op, rfl, hget⟩ := h.decodeArrM_single
    refine ⟨renOperand τ op, rfl, ?_⟩
    rw [operandName_renOperand hren.fix, hR.decodeArrM_eq (hN op (by simp))]
    have e : JasminLsemMemSourceTieUncond.decodeArrM m.prog.base (operandName op) w n
        = JasminLsemMemSourceTieUncond.decodeArrM t₁.prog.base (operandName op) w n := by
      unfold JasminLsemMemSourceTieUncond.decodeArrM LstateM.getArr
      rw [harr (operandName op) (by simp)]
    rw [e]
    exact hget
  | _ => trivial

/-- **The call tree of the webs of an export, at the frame renaming**: the call tree of a program
    against the code of the webs `w` of its export renamed by `τ`, from a state whose pullback
    along `τ` agrees with the arguments. The end condition is `EndAtV` at the renamed returned
    operands, with the state itself as the witness of the register and array conjuncts. -/
theorem tsim_regionWebsFrame {fn : String} {Γ : Ctxt jasminDialect} {t : JasminTy}
    {p : NFProg jasminDialect Γ [t]} (hp : RegionExportable p) {r0 w r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0) {ex : List String}
    {aa : String → Nat → Option Nat} {ao : String → Option Nat}
    {G : NFCall jasminDialect → Prop}
    (hev : ∀ e, G e → arrArgsOf e.argTys = aa e.name
      ∧ NFProgCallTreeWebs.resLen e.resTys = ao e.name)
    (hw : regionWebs ex r0 aa ao = w) {τ : String → String}
    (hren : RenOn τ (fun x => faB x = false))
    (hn : ∀ i ∈ w.code, ∀ n ∈ JasminLsemExportRewrites.instrNames i.1, faB n = false)
    (hc : ∀ i ∈ w.code, CondOK i)
    (hres : ∀ o ∈ w.res, ∀ n ∈ JasminLsemExportRewrites.opNames o,
      faB n = false)
    (hrc : r.code = w.code.map (renRM τ)) (hrr : r.res = w.res.map (renOperand τ))
    (L : List (String × String)) (fuel : Nat) (V : Ctxt.Valuation Γ)
    (hG : AllEv G (treeAt pureReader eventEnv fuel p V)) (m : LstateMF)
    (hpc : m.prog.base.lpc = 0) (hfn : m.prog.lfn = fn)
    (hag : StoreAgreesM Γ.length Γ.length (pullF τ m).prog.base V) :
    TSim x86Isa (singletonProgM fn r.code)
      (fun e u => NFProgCallTreeExport.CallSite (singletonProgM fn r.code) e u ∧ G e)
      (CallRet (singletonProgM fn r.code)) (treeAt pureReader eventEnv fuel p V) m
      (EndAtV fn t r.res (regionCoObs t r.res) id (L.map fun q => (q.1, q.1))
        r.code.length) := by
  have h1 := NFProgCallTreeRefChain.tsim_regionWebsOn hp hr ex hev fuel V hG (pullF τ m) hpc
    hfn hag
  rw [hw] at h1
  have h2 := NFProgCallTreeEvents.TSim.siteMono (fun _ _ h => h.1) h1
  have hpost : ∀ (x : Ctxt.Valuation (d := jasminDialect) [t]) (m1 m1' : LstateMF),
      NFProgCallTreeRename.RenRel τ (fun x => faB x = false) 0 m1 m1' →
      (∃ t₁ : LstateMF, ResAgrees Γ.length r0.depth t₁.prog.base r0.res x
        ∧ m1.prog.base.reg.lvm = t₁.prog.base.reg.lvm
        ∧ (∀ y ∈ regionWebsObs ex r0, m1.prog.base.larr y = t₁.prog.base.larr y)
        ∧ m1.prog.base.lpc = r0.code.length ∧ m1.prog.lfn = fn) →
      EndAtV fn t r.res (regionCoObs t r.res) id (L.map fun q => (q.1, q.1)) r.code.length
        x m1' := by
    intro x m1 m1' hR ⟨t₁, hres1, hlv, harr, hpc1, hfn1⟩
    refine ⟨m1', ?_, fun _ _ => rfl, fun q hq => ?_, ?_, ?_⟩
    · have hw0 : r0.res = w.res := by rw [← hw]; simp
      have h0 : faB "" = false := hren.emp
      rw [hrr]
      refine resVal_ren hren hR.1 hlv (fun y hy => harr y ?_)
        (fun o ho => faB_operandName (hres o ho) h0) (hw0 ▸ hres1)
      simp only [regionWebsObs, List.mem_append, hw0]
      exact Or.inl hy
    · obtain ⟨q', -, rfl⟩ := List.mem_map.mp hq
      rfl
    · have hlen0 : w.code.length = r0.code.length := by rw [← hw, regionWebs_length]
      rw [hrc, List.length_map, hlen0, ← hpc1]
      exact hR.1.1.1.1
    · rw [hR.1.2.1]
      exact hfn1
  have h3 := NFProgCallTreeRename.tsim_ren (LprogIsa.Isa.StepLe.refl _)
    (LprogIsa.Isa.CallLocal.refl x86Isa aa ao) hren
    (JasminLsemExportRewrites.renProg_map fn w.code (Nat.zero_le 1) (fun k i _ hk => hn i (by
      exact List.mem_of_getElem? hk)) (fun k i _ hk => hc i (List.mem_of_getElem? hk)))
    hpost ⟨relF_pullF τ _ m, Nat.zero_le _⟩ h2
  rw [← hrc] at h3
  exact NFProgCallTreeEvents.tsim_and_of_allEv hG h3

/-- **The call tree of a calling body against the reference at the gate export**: the
    statement of `NFProgCallTreeRefChain.tsim_regionRef` with the gate at
    `regionGateExpF a (some T) t w` of the webs `w` and the side conditions
    `regionFrameOkBT`, at the export names `exportReg`. -/
theorem tsim_regionRefF {σ : AbiLayout} {a : AbiNames} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 w r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0)
    {ex : List String} {T : CalleeTab}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = w)
    (hok : regionFrameOkBT σ a T t w = true) (hgx : regionGateExpF a (some T) t w = r)
    {body : Lcmd} {cert : List (String × String)}
    (hg : regionCoB σ exportReg body t r.code r.res cert (some T) fn = true) {d : CoParts}
    (hd : regionCoParts σ exportReg body t (calleeCodeT (some T) r.code) r.res cert (some T) = d)
    {G : NFCall jasminDialect → Prop} (hGT : ∀ e, G e → EvOK T e)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) (hG : AllEv G (treeAt pureReader eventEnv fuel p V)) :
    TSim x86Isa (singletonProgM fn d.ref) (NFProgCallTreeExport.CallSite (singletonProgM fn d.ref))
      (CallRet (singletonProgM fn d.ref)) (treeAt pureReader eventEnv fuel p V)
      { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
      fun v u => (∀ sa' : AState,
        (∀ q A n, slotArrOf σ exportReg q = some (A, n) →
          ∃ arr, u.prog.base.getArr (renOf d.ps A) 64 n = some arr
            ∧ ∀ j (hj : j < n), read64 sa'.mem (cellAt (abiBase (abiReg σ) sa A) j) = arr ⟨j, hj⟩) →
        (∀ y ∈ d.outs, gpOk y = true → (frameMark (frameNames body) y).isNone = true →
          u.prog.base.reg.getW y 64 = some (sa'.regs (phys y))) →
        σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)))
        ∧ u.prog.base.lpc = d.ref.length ∧ u.prog.lfn = fn := by
  by_cases hnil : regionFrameRoots a (some T) [t] w = []
  · have hrw : r = w := by rw [← hgx]; exact regionGateExpF_of_roots_nil hnil
    subst hrw
    exact NFProgCallTreeRefChain.tsim_regionRef hp hr hw hg hd hGT sa V hV hreg fuel hG
  · refine tsim_regionRefG hg hd hGT sa V hV hreg fuel hG ?_
    have hne : (regionFrameRoots a (some T) [t] w).isEmpty = false := by simpa using hnil
    have hok1 : regionFrameOkB σ a (some T) t w = true := by
      simp only [regionFrameOkBT, Bool.and_eq_true] at hok
      exact hok.1
    have F := regionFrameOkB_spec hok1 hnil
    have hrc : r.code = w.code.map (renRM (frameRen (regionFrameRoots a (some T) [t] w))) := by
      rw [← hgx]
      exact regionFrameCode_eq_map a (some T) [t] w
    have hrr : r.res = w.res.map (renOperand (frameRen (regionFrameRoots a (some T) [t] w))) := by
      rw [← hgx]
      simp [regionGateExpF, regionFrameRes, hne]
    have hevA : ∀ e, G e → arrArgsOf e.argTys = calleeAAT (some T) e.name
        ∧ NFProgCallTreeWebs.resLen e.resTys = calleeAOT (some T) e.name := hGT
    simp only [regionCoB, regionCopy_some_callee, regionOut, Option.all, Bool.and_eq_true] at hg
    rw [hd] at hg
    obtain ⟨⟨⟨⟨⟨⟨-, hcs⟩, -⟩, hcls0⟩, hco⟩, hfix⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hce⟩, hren⟩, hobs⟩, hret⟩, hres⟩, hmg⟩, hnop⟩, hsite⟩, -⟩, himg⟩⟩ := hg
    have hcells : d.cells = [] := List.isEmpty_iff.mp hce
    have hcellOuts : d.cellOuts = [] := by
      have h1 : d.cellOuts = d.cells.flatMap fun p =>
          if d.obs.contains p.1 then X86Backend.ImageAddrRouteW.outCells p.1 p.2 else [] := by
        rw [← hd]; rfl
      rw [h1, hcells]
      rfl
    rw [hcells, hcellOuts, List.append_nil] at himg
    have RF := renB_spec hren
    have E := entryB_spec (renImageB_entryB himg) sa
    have habi := entryV_abiEntry (sa := sa) (un := unren d.ps) E.argF E.argG
      fun j hj => (RF.unr j hj).1
    have hτa : ∀ j, j < σ.args.length →
        frameRen (regionFrameRoots a (some T) [t] w) (argName j) = argName j :=
      fun j hj => F.fix _ (by
        simp only [frameFixNames, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inr ⟨j, hj, rfl⟩)))
    exact tsim_regionWebsFrame hp hr hevA hw F.ren
      (fun i hi n hn => F.names i (by simp [frameBody, hi]) n hn)
      (fun i hi => F.cond i (by simp [frameBody, hi])) F.res hrc hrr
      (regionRet σ exportReg t r.res).toList fuel V hG _ habi.pc rfl
      (X86Backend.ExportCertEntry.storeAgreesM_of_abi hV (abiEntryM_pullM hτa habi))
end TreeChain

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameAtTable
