/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionBackend

/-!
# The web code of a region export at the frame renaming

The allocation stage `regionAllocC` names each frame root of its code by a frame-array name
(`frameRenPairs`). This file defines the web code and the returned operands of a region export
under that renaming (`regionFrameCode`, `regionFrameRes`), which are the code and the operands
of the export when it has no frame root, a decided check `frameRenOkB` under which the renaming
is injective on the names that are no frame-array name, the transfer of a run of the flag
machine along the renaming, and a copy `regionBack'` of the back half whose gate takes the
renamed code, with the checks a result of it passed (`regionBack_spec'`).

## Main definitions

* `regionFrameCode`, `regionFrameRes`: the web code and the returned operands of an export
  under the frame renaming of its allocation; the code and the operands at no frame root.
* `regionFrameOkB`: the side conditions of the frame renaming at the gate.
* `regionGateExp`, `regionGateOkB`: the export the gate checks (the export at the frame
  renaming at no callee table) and the side conditions of the gate.
* `regionBack'`: the back half with the gate at the renamed code.

## Main results

* `lsemFuelMemF_frameCode`: a run of the flag machine transfers along the renaming.
* `regionVirt_run_of_regionExp_of_entry`: the run of the virtual body of an export from any
  entry state with the ABI entry facts and the run of the argument binding.
* `regionVirt_run_frame`: the run of the virtual body at the renamed code.
* `regionGateExp_of_roots_nil`: at no frame root the export the gate checks is the export.
* `regionBack_spec'`: the checks a result of `regionBack'` passed.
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
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM renOperand)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (RenOn RelF RelM RelN
  instrNames opNames CondOK lsemFuelMemF_map_renRM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (lsemFuelMemF LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc

/-! ## 1. The code at the frame renaming -/

/-- The frame roots of the allocation of the exported code `r`: the frame roots, at the
    parameter names of `a`, of the code `regionAllocC` gives to the allocation. -/
def regionFrameRoots (a : AbiNames) (callee : Option CalleeTab) (ts : List JasminTy)
    (r : Exported) : List (String × Nat) :=
  frameRootsOf (abiParamNames a)
    (regionAllocCode (r.code ++ regionLprogCopy a callee ts r.code r.res)
      (calleeOutsT callee) (resAliasOf callee (some a.outArg) ts r.res))

/-- The frame renaming of a list of roots: each root to its frame-array name. -/
abbrev frameRen (roots : List (String × Nat)) : String → String :=
  renOf (frameRenPairs roots)

/-- **The web code at the frame renaming**: the code of `r` with each frame root of the
    allocation under its frame-array name; the code of `r` when there is no frame root. -/
def regionFrameCode (a : AbiNames) (callee : Option CalleeTab) (ts : List JasminTy)
    (r : Exported) : List LinstrRM :=
  if (regionFrameRoots a callee ts r).isEmpty then r.code
  else r.code.map (renRM (frameRen (regionFrameRoots a callee ts r)))

/-- **The returned operands at the frame renaming**; the operands of `r` when there is no
    frame root. -/
def regionFrameRes (a : AbiNames) (callee : Option CalleeTab) (ts : List JasminTy)
    (r : Exported) : List LOperand :=
  if (regionFrameRoots a callee ts r).isEmpty then r.res
  else r.res.map (renOperand (frameRen (regionFrameRoots a callee ts r)))

/-- **At no frame root the code at the frame renaming is the code.** -/
theorem regionFrameCode_of_roots_nil {a : AbiNames} {callee : Option CalleeTab}
    {ts : List JasminTy} {r : Exported} (h : regionFrameRoots a callee ts r = []) :
    regionFrameCode a callee ts r = r.code := by
  simp [regionFrameCode, h]

/-- **At no frame root the operands at the frame renaming are the operands.** -/
theorem regionFrameRes_of_roots_nil {a : AbiNames} {callee : Option CalleeTab}
    {ts : List JasminTy} {r : Exported} (h : regionFrameRoots a callee ts r = []) :
    regionFrameRes a callee ts r = r.res := by
  simp [regionFrameRes, h]

/-- The code at the frame renaming is the image of the code under the frame renaming. -/
theorem regionFrameCode_eq_map (a : AbiNames) (callee : Option CalleeTab) (ts : List JasminTy)
    (r : Exported) :
    regionFrameCode a callee ts r
      = r.code.map (renRM (frameRen (regionFrameRoots a callee ts r))) := by
  unfold regionFrameCode
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    exact (map_renRM_renOf_nil r.code).symm
  · rfl

/-! ## 2. The frame renaming is usable on the names that are no frame-array name -/

/-- **The decided side conditions of a frame renaming** on a body: no root is the empty
    name, the roots are distinct, their frame-array names are distinct and are frame-array
    names (`faB`), and every instruction of the body mentions no frame-array name and
    passes `condOKB`. -/
def frameRenOkB (roots : List (String × Nat)) (body : List LinstrRM) : Bool :=
  !((frameRenPairs roots).map Prod.fst).contains ""
    && decide ((frameRenPairs roots).map Prod.fst).Nodup
    && decide ((frameRenPairs roots).map Prod.snd).Nodup
    && ((frameRenPairs roots).map Prod.snd).all faB
    && body.all fun i => (instrNames i.1).all (fun n => !faB n) && condOKB i

/-- The frame renaming fixes a name that is no first component of its pairs. -/
theorem frameRen_of_not_mem {roots : List (String × Nat)} {x : String}
    (h : x ∉ (frameRenPairs roots).map Prod.fst) : frameRen roots x = x :=
  renOf_of_not_mem h

/-- The frame renaming sends a first component of its pairs to a second component. -/
theorem frameRen_mem {ps : List (String × String)} {x : String} (h : x ∈ ps.map Prod.fst) :
    (x, renOf ps x) ∈ ps := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
      by_cases hx : p.1 = x
      · subst hx
        simp [renOf]
      · have hx' : x ∈ ps.map Prod.fst := by grind
        have := ih hx'
        have hr : renOf (p :: ps) x = renOf ps x := by
          simp [renOf, hx]
        rw [hr]
        exact List.mem_cons_of_mem _ this

/-- **The frame renaming is usable on the names that are no frame-array name**, under the
    decided side conditions `frameRenOkB`. -/
theorem frameRen_renOn {roots : List (String × Nat)} {body : List LinstrRM}
    (h : frameRenOkB roots body = true) :
    RenOn (frameRen roots) (fun x => faB x = false) := by
  simp only [frameRenOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hemp, hnd1⟩, hnd2⟩, hfa⟩, -⟩ := h
  refine ⟨fun x y hx hy hxy => ?_, by decide, ?_⟩
  · by_cases h1 : x ∈ (frameRenPairs roots).map Prod.fst
    · by_cases h2 : y ∈ (frameRenPairs roots).map Prod.fst
      · have m1 := frameRen_mem h1
        have m2 := frameRen_mem h2
        grind only [List.inj_on_of_nodup_map]
      · have m1 := frameRen_mem h1
        rw [frameRen_of_not_mem h2] at hxy
        grind
    · by_cases h2 : y ∈ (frameRenPairs roots).map Prod.fst
      · have m2 := frameRen_mem h2
        rw [frameRen_of_not_mem h1] at hxy
        grind
      · rwa [frameRen_of_not_mem h1, frameRen_of_not_mem h2] at hxy
  · refine frameRen_of_not_mem ?_
    simpa using hemp

/-! ## 3. The transfer of a run along a renaming -/

/-- The state whose registers and arrays at a name are those of `s` at the renamed name. -/
def pullM (τ : String → String) (s : LstateM) : LstateM :=
  { s with reg := { s.reg with lvm := fun x => s.reg.lvm (τ x) }, larr := fun x => s.larr (τ x) }

/-- The flag-machine state over `pullM`. -/
def pullF (τ : String → String) (s : LstateMF) : LstateMF :=
  { s with prog := { s.prog with base := pullM τ s.prog.base } }

/-- A state is related to its pullback along a renaming, on every name set. -/
theorem relF_pullF (τ : String → String) (N : String → Prop) (s : LstateMF) :
    RelF τ N (pullF τ s) s := by
  simp [RelF, RelM, RelN, pullF, pullM]

/-- **The run of a renamed code between a fixed prefix and a renamed suffix.** For a renaming
    `τ` usable on `N` that fixes the instructions of `pre`, and a body `pre ++ code ++ post`
    whose instructions mention names of `N` only and pass `CondOK`: every halting run of the
    body from the pullback of a state `s` along `τ` is matched, with the same fuel, by a
    halting run of `pre ++ code.map (renRM τ) ++ post.map (renRM τ)` from `s`, into a related
    state. -/
theorem lsemFuelMemF_frameCode {τ : String → String} {N : String → Prop} (hτ : RenOn τ N)
    (fn : String) (pre code post : List LinstrRM) (hpre : pre.map (renRM τ) = pre)
    (hn : ∀ i ∈ pre ++ code ++ post, ∀ n ∈ instrNames i.1, N n)
    (hc : ∀ i ∈ pre ++ code ++ post, CondOK i) (fuel : Nat) {s t : LstateMF}
    (h : lsemFuelMemF (singletonProgM fn (pre ++ code ++ post)) fuel (pullF τ s) = some t) :
    ∃ t', lsemFuelMemF
        (singletonProgM fn (pre ++ code.map (renRM τ) ++ post.map (renRM τ))) fuel s = some t'
      ∧ RelF τ N t t' := by
  obtain ⟨t', ht', hR⟩ :=
    lsemFuelMemF_map_renRM hτ fn (pre ++ code ++ post) hn hc fuel (relF_pullF τ N s) h
  refine ⟨t', ?_, hR⟩
  rw [List.map_append, List.map_append, hpre] at ht'
  exact ht'

section EntryState

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagNestJoin (lsemFuelMemF_segF
  runStraightF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf_isLopn movesOf_length)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiEntryM storeAgreesM_of_abi)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.X86Isa (x86Isa)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg

/-- An entry state shifted by the copies of the parameter registers is the entry state at the
    counter `σ.args.length`. -/
theorem shiftPc_argBind_of_entry {σ : AbiLayout} {nm : String → String} {sa : AState}
    {s0 : LstateM} {fn : String} (habi : AbiEntryM σ sa s0) :
    Ascent.IsaCall.shiftPc (argBind σ nm).length
        { prog := { base := s0, lfn := fn }, zf := false }
      = { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
          zf := false } := by
  unfold Ascent.IsaCall.shiftPc
  rw [habi.pc]
  simp [argBind, movesOf_length, argPairs]
  rfl

/-- **The run of the virtual body of a region export from an entry state** `s0`: the
    statement of `regionVirt_run` at an ABI entry `s0` of `sa` on which the copies of the
    parameter registers change only the program counter. -/
theorem regionVirt_run_of_entry (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ret : Option (String × String))
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM)
    (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) ts)
    (hden : p.denote fuel V = some v) :
    ∃ (k : Nat) (t t0 : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ ResAgrees Γ.length r.depth t0.prog.base r.res v
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ k ≤ (argBind σ nm).length + tripFactor fuel p * r.code.length + 1 := by
  have hag0 := storeAgreesM_of_abi hV habi
  have hag1 : StoreAgreesM Γ.length Γ.length
      ({ s0 with reg := { s0.reg with lpc := σ.args.length } } : LstateM) V :=
    StoreAgreesM.of_regionFrame (n := 0) rfl hag0
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hlen : (argBind σ nm).length = σ.args.length := by
    simp [argBind, movesOf_length, argPairs]
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨k, t0, hs, hat, hres, -, hle⟩ := exportR_sim Γ.length fn hp Γ.length 0 r hr rfl le_rfl
    (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) (argBind σ nm)
    (movesOf ret.toList) rfl rfl
    (fun l _ => (findLabelMem_eq_none_iff l _).mpr (by rw [labelsOf_of_isLopn hlop]; simp))
    fuel V v
    { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
      zf := false }
    hden ⟨rfl, hlen.symm⟩ hag1
  obtain ⟨n, t, hst, hhalt, h1, h2, hn⟩ : ∃ (n : Nat) (t : LstateMF),
      Steps x86Isa (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) n
        { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
          zf := false } t
      ∧ Halted (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) t
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ n ≤ k + 1 := by
    cases ret with
    | none =>
        exact ⟨k, t0, hs, halted_of_atPc hat (by simp [singletonProgM, movesOf]),
          fun _ => rfl, fun _ _ h => (by cases h), Nat.le_succ k⟩
    | some q =>
        obtain ⟨x, y⟩ := q
        obtain ⟨t1, hs1, hat1, -, hl⟩ := steps_movReg (dst := y) (src := x) hat (by
          change (argBind σ nm ++ r.code ++ movesOf [(x, y)])[_]? = _
          rw [← List.length_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl)
        refine ⟨k + 1, t1, hs.trans hs1,
          halted_of_atPc hat1 (by simp [singletonProgM, movesOf, Nat.add_assoc]), nofun,
          fun x' y' h => ?_, Nat.le_refl _⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hl, ite_eq_left rfl]
  have hfin := lsemFuelMemF_of_steps x86Isa _ hst hhalt 0
  rw [X86Backend.X86Isa.x86Isa_lsemFuelMemF] at hfin
  refine ⟨(argBind σ nm).length + (n + 0), t, t0, ?_, hres, h1, h2, by omega⟩
  rw [lsemFuelMemF_segF _ fn rfl (argBind σ nm) s0 false (n + 0) hlop
    (fun j hj => by
      rw [habi.pc]
      change (argBind σ nm ++ r.code ++ movesOf ret.toList)[0 + j]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hj]), hpre,
    Option.bind_some]
  exact hfin

/-- **The steps of the webs of a region export behind the parameter copies, from an entry
    state** `s0`: the statement of `regionVirt_steps_webs` at an ABI entry `s0` of `sa`. -/
theorem regionVirt_steps_webs_of_entry (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ex : List String)
    (post : List LinstrRM) (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V)
    (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) ts)
    (hden : p.denote fuel V = some v) :
    ∃ (n : Nat) (t0 t1 : LstateMF),
      Steps x86Isa (singletonProgM fn (argBind σ nm ++ (regionWebs ex r).code ++ post)) n
        { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
          zf := false } t0
      ∧ atPc (singletonProgM fn (argBind σ nm ++ (regionWebs ex r).code ++ post))
          (argBind σ nm ++ (regionWebs ex r).code).length t0
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ RegionFrame Γ.length 0 s0 t1.prog.base
      ∧ (∀ x, t0.prog.base.reg.lvm x = t1.prog.base.reg.lvm x)
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ n ≤ tripFactor fuel p * r.code.length := by
  have hag0 := storeAgreesM_of_abi hV habi
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨k, t1, hrun1, hat1, hres, hfrm, hle⟩ := exportRSim_lsemFuelMemF
    (exportR_sim Γ.length fn hp) hr rfl le_rfl fuel V v hden s0 false habi.pc hag0
  obtain ⟨t', hw, hwpc, hwfn, hwreg, hwarr⟩ := regionWebs_run (LprogIsa.Isa.StepLe.refl x86Isa)
    (LprogIsa.Isa.CallLocal.refl x86Isa (fun _ _ => none)) LprogCallCut.fnStable_x86Isa ex r k
    (s := { prog := { base := s0, lfn := fn }, zf := false }) rfl habi.pc
    (by rw [X86Backend.X86Isa.x86Isa_lsemFuelMemF]; simpa using hrun1 0) hat1.2
  obtain ⟨n0, hn0, hst0, -⟩ := Ascent.IsaCall.steps_of_lsemFuelMemF x86Isa _ k _ t' hw
  have hst := Ascent.IsaCall.steps_relocate x86Isa fn post
    (Ascent.IsaCall.x86_stepRelocates fn _ _ _)
    (fun l _ _ => (findLabelMem_eq_none_iff l _).mpr (by rw [labelsOf_of_isLopn hlop]; simp))
    hst0
  rw [shiftPc_argBind_of_entry habi] at hst
  exact ⟨n0, _, t1, hst, ⟨hwfn, by simp [hwpc]⟩, hres, hfrm, congrFun hwreg, hwarr,
    by omega⟩

/-- **The run of the virtual body of the webs of a region export from an entry state** `s0`:
    the statement of `regionVirt_run_webs` at an ABI entry `s0` of `sa` on which the copies
    of the parameter registers change only the program counter. -/
theorem regionVirt_run_webs_of_entry (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ex : List String)
    (ret : Option (String × String)) (sa : AState) (V : Ctxt.Valuation Γ)
    (hV : AbiValOf σ sa V) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) ts)
    (hden : p.denote fuel V = some v) :
    ∃ (k : Nat) (t t0 t1 : LstateMF),
      lsemFuelMemF (singletonProgM fn
          (argBind σ nm ++ (regionWebs ex r).code ++ movesOf ret.toList)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ (∀ x, t0.prog.base.reg.lvm x = t1.prog.base.reg.lvm x)
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ k ≤ (argBind σ nm).length + tripFactor fuel p * r.code.length + 1 := by
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨n0, t0, t1, hst, hat, hres, -, hlvm0, harr0, hle⟩ := regionVirt_steps_webs_of_entry σ
    nm fn hp hr ex (movesOf ret.toList) sa V hV s0 habi fuel v hden
  obtain ⟨n, t, hst2, hhalt, h1, h2, hn⟩ : ∃ (n : Nat) (t : LstateMF),
      Steps x86Isa (singletonProgM fn
          (argBind σ nm ++ (regionWebs ex r).code ++ movesOf ret.toList)) n
        { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
          zf := false } t
      ∧ Halted (singletonProgM fn
          (argBind σ nm ++ (regionWebs ex r).code ++ movesOf ret.toList)) t
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ n ≤ n0 + 1 := by
    cases ret with
    | none =>
        exact ⟨n0, t0, hst, halted_of_atPc hat (by simp [singletonProgM, movesOf]),
          fun _ => rfl, fun _ _ h => (by cases h), Nat.le_succ n0⟩
    | some q =>
        obtain ⟨x, y⟩ := q
        obtain ⟨t2, hs1, hat1, -, hl⟩ := steps_movReg (dst := y) (src := x) hat (by
          change (argBind σ nm ++ (regionWebs ex r).code ++ movesOf [(x, y)])[_]? = _
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl)
        refine ⟨n0 + 1, t2, hst.trans hs1,
          halted_of_atPc hat1 (by simp [singletonProgM, movesOf, Nat.add_assoc]), nofun,
          fun x' y' h => ?_, Nat.le_refl _⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hl, ite_eq_left rfl]
  have hfin := lsemFuelMemF_of_steps x86Isa _ hst2 hhalt 0
  rw [X86Backend.X86Isa.x86Isa_lsemFuelMemF] at hfin
  refine ⟨(argBind σ nm).length + (n + 0), t, t0, t1, ?_, hres, hlvm0, harr0, h1, h2,
    by omega⟩
  rw [lsemFuelMemF_segF _ fn rfl (argBind σ nm) s0 false (n + 0) hlop
    (fun j hj => by
      rw [habi.pc]
      change (argBind σ nm ++ (regionWebs ex r).code ++ movesOf ret.toList)[0 + j]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hj]), hpre,
    Option.bind_some]
  exact hfin

/-- **The run of the virtual body of an exported code from an entry state** `s0`: the
    statement of `regionVirt_run_of_regionExp` at an ABI entry `s0` of `sa` on which the
    copies of the parameter registers change only the program counter. -/
theorem regionVirt_run_of_regionExp_of_entry (σ : AbiLayout) (nm : String → String)
    (fn : String) {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {ex : List String} {r : Exported}
    (hr : RegionExp fn p ex r) (ret : Option (String × String)) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) ts)
    (hden : p.denote fuel V = some v) :
    ∃ (k : Nat) (t t0 t1 : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ (∀ x, t0.prog.base.reg.lvm x = t1.prog.base.reg.lvm x)
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ k ≤ (argBind σ nm).length + tripFactor fuel p * r.code.length + 1 := by
  obtain ⟨r0, hr0, rfl | rfl⟩ := hr
  · obtain ⟨k, t, t0, hrun, hag, hnone, hmv, hk⟩ :=
      regionVirt_run_of_entry σ nm fn hp hr0 ret sa V hV s0 habi hpre fuel v hden
    exact ⟨k, t, t0, t0, hrun, hag, fun _ => rfl, fun _ _ => rfl, hnone, hmv, hk⟩
  · have hobs : regionWebsObs ex (regionWebs ex r0) = regionWebsObs ex r0 := by
      simp [regionWebsObs]
    rw [hobs, regionWebs_res, regionWebs_depth, regionWebs_length]
    exact regionVirt_run_webs_of_entry σ nm fn hp hr0 ex ret sa V hV s0 habi hpre fuel v hden

/-- The pullback of an ABI entry along a renaming that fixes the argument names is an ABI
    entry. -/
theorem abiEntryM_pullM {σ : AbiLayout} {sa : AState} {τ : String → String} {s : LstateM}
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j) (h : AbiEntryM σ sa s) :
    AbiEntryM σ sa (pullM τ s) where
  pc := h.pc
  reg := fun j a hj => by
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    have he : (pullM τ s).reg.getW (argName j) 64 = s.reg.getW (argName j) 64 :=
      JasminLsemExportCanon.getW_congr_cell (show s.reg.lvm (τ (argName j)) = _ by
        rw [hτa j hl]) 64
    rw [he]
    exact h.reg j a hj
  arr := fun j a n hj hk => by
    have hl := (List.getElem?_eq_some_iff.mp hj).1
    have he : (pullM τ s).getArr (argName j) 64 n = s.getArr (argName j) 64 n :=
      JasminLsemExportCanon.getArr_congr_cell (show s.larr (τ (argName j)) = _ by
        rw [hτa j hl]) 64 n
    rw [he]
    exact h.arr j a n hj hk

/-- **The copies of the parameter registers leave the pullback of `entryV` unchanged** but for
    the program counter, along a renaming that fixes the names of the copies. -/
theorem argBind_pull_entryV {σ : AbiLayout} {nm : String → String}
    {fr : String → Option (BitVec 64)} {sa : AState} {un : String → String}
    {τ : String → String}
    (hF : ∀ j, j < σ.args.length → fr (argName j) = none)
    (hG : ∀ j, j < σ.args.length → gpOk (argName j) = false)
    (hR : ArgSrc σ nm fr sa)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n) :
    runStraightF (argBind σ nm) (pullM τ (entryV σ fr sa un)) false
      = some ({ pullM τ (entryV σ fr sa un) with reg := { (pullM τ (entryV σ fr sa un)).reg with
          lpc := σ.args.length } }, false) := by
  have hmem : ∀ q ∈ argPairs σ nm,
      (JasminLsemExportLower.movWire q.2 q.1 "MOV:64", MemTag.reg none) ∈ argBind σ nm :=
    fun q hq => List.mem_map_of_mem hq
  unfold argBind
  rw [JasminLsemRenameLoop.runStraightF_movesOf, movesState_same]
  · simp [argPairs, pullM, entryV]
  · intro q hq
    have hn := hτb _ (hmem q hq)
    simp only [argPairs, List.mem_mapIdx] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have ha : σ.args[j]? = some σ.args[j] := List.getElem?_eq_getElem hj
    simp only [pullM]
    rw [hn (argName j) (by simp [JasminLsemExportLower.movWire, instrNames, opNames]),
      hn _ (by simp [JasminLsemExportLower.movWire, instrNames, opNames]),
      entryV_argName ha (hF j hj) (hG j hj), entryV_srcOf hR (List.getElem_mem hj)]

end EntryState

/-- **The run of the virtual body of an exported code from the pullback of the entry state**
    along a renaming `τ` that fixes the argument names and the names of the argument
    binding: the statement of `regionVirt_run_of_regionExp` at the entry state
    `pullM τ (entryV σ fr sa un)`. Expected proof: `regionVirt_run`, `regionVirt_run_webs`
    restated over an entry state `s0` with `AbiEntryM σ sa s0` (`entryV_abiEntry`) and the
    run of the argument binding (`argBind_entryV`), the two facts their proofs read of
    `entryV`; both hold of the pullback since `τ` fixes the names they mention. -/
theorem regionVirt_run_pull (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {ex : List String} {r : Exported}
    (hr : RegionExp fn p ex r) (ret : Option (String × String))
    {fr : String → Option (BitVec 64)}
    (E : EntryFacts σ nm fr) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j)
    (τ : String → String) (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hS : ArgSrc σ nm fr sa)
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) ts)
    (hden : p.denote fuel V = some v) :
    ∃ (k : Nat) (t t0 t1 : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ r.code ++ movesOf ret.toList)) k
        (pullF τ { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false }) = some t
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ (∀ x, t0.prog.base.reg.lvm x = t1.prog.base.reg.lvm x)
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ k ≤ (argBind σ nm).length + tripFactor fuel p * r.code.length + 1 :=
  regionVirt_run_of_regionExp_of_entry σ nm fn hp hr ret sa V hV _
    (abiEntryM_pullM hτa (entryV_abiEntry E.argF E.argG hU))
    (argBind_pull_entryV E.argF E.argG hS hτb) fuel v hden

/-- **The run of the virtual body of an exported code at a renaming.** For a renaming `τ`
    usable on `N` that fixes the argument names and the instructions of the argument binding,
    and an exported code whose virtual body mentions names of `N` only and passes `CondOK`:
    the virtual body at the renamed code and the renamed result move has a halting run from
    the entry state, into a state related by `τ` to the final state of a run of the virtual
    body of `regionVirt_run_pull`. -/
theorem regionVirt_run_frame (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {ex : List String} {r : Exported}
    (hr : RegionExp fn p ex r) (ret : Option (String × String))
    {fr : String → Option (BitVec 64)}
    (E : EntryFacts σ nm fr) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j)
    {τ : String → String} {N : String → Prop} (hτ : RenOn τ N)
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n)
    (hpre : (argBind σ nm).map (renRM τ) = argBind σ nm)
    (hn : ∀ i ∈ argBind σ nm ++ r.code ++ movesOf ret.toList, ∀ n ∈ instrNames i.1, N n)
    (hc : ∀ i ∈ argBind σ nm ++ r.code ++ movesOf ret.toList, CondOK i) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hS : ArgSrc σ nm fr sa)
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) ts)
    (hden : p.denote fuel V = some v) :
    ∃ (k : Nat) (t' t t0 t1 : LstateMF),
      lsemFuelMemF (singletonProgM fn
          (argBind σ nm ++ r.code.map (renRM τ) ++ (movesOf ret.toList).map (renRM τ))) k
        { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false } = some t'
      ∧ RelF τ N t t'
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ (∀ x, t0.prog.base.reg.lvm x = t1.prog.base.reg.lvm x)
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x)
      ∧ k ≤ (argBind σ nm).length + tripFactor fuel p * r.code.length + 1 := by
  obtain ⟨k, t, t0, t1, hrun, hag, h01, harr, hnone, hmv, hk⟩ :=
    regionVirt_run_pull σ nm fn hp hr ret E un hU τ hτa hτb sa V hV hS fuel v hden
  obtain ⟨t', ht', hR⟩ := lsemFuelMemF_frameCode hτ fn _ _ _ hpre hn hc k hrun
  exact ⟨k, t', t, t0, t1, ht', hR, hag, h01, harr, hnone, hmv, hk⟩

/-! ## 4. The back half with the gate at the frame renaming -/

/-- The result copy of the single returned operand of `res` into the result buffer of `σ`;
    no instruction when `σ` has no result buffer or `res` is not one operand. -/
def frameCopyCode (σ : AbiLayout) (res : List LOperand) : List LinstrRM :=
  match regionResBuf σ exportReg, res with
  | some (D, n), [op] => resCopyCode (JasminLsemWidthN.operandName op) D n
  | _, _ => []

/-- The body the frame renaming is checked on: the argument binding, the code of `r`, the
    result move `regionRet` and the result copy `frameCopyCode`. -/
def frameBody (σ : AbiLayout) (t : JasminTy) (r : Exported) : List LinstrRM :=
  argBind σ exportReg ++ r.code ++ movesOf (regionRet σ exportReg t r.res).toList
    ++ frameCopyCode σ r.res

/-- The names the frame renaming fixes: the names of the argument binding, the argument
    names, the target of the result move, and the index, scratch and version names of the
    result copy into the result buffer of `σ`. -/
def frameFixNames (σ : AbiLayout) (t : JasminTy) (r : Exported) : List String :=
  (argBind σ exportReg).flatMap (fun i => instrNames i.1)
    ++ (List.range σ.args.length).map argName
    ++ (regionRet σ exportReg t r.res).toList.map Prod.snd
    ++ (match regionResBuf σ exportReg with
        | some (D, n) => copyIdx :: copyTmp :: (List.range (n + 1)).map (copyName D)
        | none => [])

/-- The side conditions of the frame renaming of the exported code `r` at the gate: none at
    no frame root; otherwise `frameRenOkB` on `frameBody`, the returned operands mention no
    frame-array name, `frameBody` has no compile-time array operand, and every name of
    `frameFixNames` is no frame-array name and no frame root. -/
def regionFrameOkB (σ : AbiLayout) (a : AbiNames) (callee : Option CalleeTab) (t : JasminTy)
    (r : Exported) : Bool :=
  (regionFrameRoots a callee [t] r).isEmpty
    || (frameRenOkB (regionFrameRoots a callee [t] r) (frameBody σ t r)
      && r.res.all (fun o => (opNames o).all fun n => !faB n)
      && (frameBody σ t r).all constArrFreeB
      && (frameFixNames σ t r).all fun x =>
        !faB x && !((frameRenPairs (regionFrameRoots a callee [t] r)).map Prod.fst).contains x)

/-- The facts the side conditions of the frame renaming of `r` at the roots `roots` give. -/
structure FrameOk (σ : AbiLayout) (roots : List (String × Nat)) (t : JasminTy) (r : Exported) :
    Prop where
  /-- The frame renaming is usable on the names that are no frame-array name. -/
  ren : RenOn (frameRen roots) (fun x => faB x = false)
  /-- The body mentions no frame-array name. -/
  names : ∀ i ∈ frameBody σ t r, ∀ n ∈ instrNames i.1, faB n = false
  /-- The body branches on the zero flag only and reads no implicit register. -/
  cond : ∀ i ∈ frameBody σ t r, CondOK i
  /-- The body has no compile-time array operand. -/
  carr : ∀ i ∈ frameBody σ t r, X86Backend.ImageAddrLeak.NoCArr i.1
  /-- The returned operands mention no frame-array name. -/
  res : ∀ o ∈ r.res, ∀ n ∈ opNames o, faB n = false
  /-- The fixed names are no frame-array name. -/
  fixN : ∀ x ∈ frameFixNames σ t r, faB x = false
  /-- The frame renaming fixes the fixed names. -/
  fix : ∀ x ∈ frameFixNames σ t r, frameRen roots x = x

/-- **The side conditions give their facts** at a nonempty list of frame roots. -/
theorem regionFrameOkB_spec {σ : AbiLayout} {a : AbiNames} {callee : Option CalleeTab}
    {t : JasminTy} {r : Exported} (h : regionFrameOkB σ a callee t r = true)
    (hne : regionFrameRoots a callee [t] r ≠ []) :
    FrameOk σ (regionFrameRoots a callee [t] r) t r := by
  have hne' : (regionFrameRoots a callee [t] r).isEmpty = false := by
    simpa using hne
  simp only [regionFrameOkB, hne', Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hren, hres⟩, hca⟩, hfix⟩ := h
  have hren' := hren
  simp only [frameRenOkB, Bool.and_eq_true, List.all_eq_true] at hren'
  obtain ⟨-, hbody⟩ := hren'
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hres hfix
  refine ⟨frameRen_renOn hren, fun i hi n hn => ?_, fun i hi => condOKB_spec (hbody i hi).2,
    fun i hi => noCArr_of_constArrFreeB (List.all_eq_true.mp hca i hi),
    fun o ho n hn => ?_, fun x hx => (hfix x hx).1, fun x hx => frameRen_of_not_mem ?_⟩
  · have := (hbody i hi).1
    simp only [Bool.not_eq_true'] at this
    exact this n hn
  · simpa using hres o ho n hn
  · simpa using (hfix x hx).2

/-- At no frame root the side conditions of the frame renaming hold. -/
theorem regionFrameOkB_of_roots_nil (σ : AbiLayout) {a : AbiNames} {callee : Option CalleeTab}
    {t : JasminTy} {r : Exported} (h : regionFrameRoots a callee [t] r = []) :
    regionFrameOkB σ a callee t r = true := by
  simp [regionFrameOkB, h]

/-- **The export the gate checks** of the exported code `r` of result type `t`: at no callee
    table, `r` with its code and returned operands at the frame renaming of its allocation
    (`regionFrameCode`, `regionFrameRes`); at a callee table, `r`. -/
def regionGateExp (a : AbiNames) (callee : Option CalleeTab) (t : JasminTy) (r : Exported) :
    Exported :=
  match callee with
  | none => { r with code := regionFrameCode a none [t] r, res := regionFrameRes a none [t] r }
  | some _ => r

/-- The side conditions of the gate on the exported code `r`: `regionFrameOkB` at no callee
    table, none at a callee table. -/
def regionGateOkB (σ : AbiLayout) (a : AbiNames) (callee : Option CalleeTab) (t : JasminTy)
    (r : Exported) : Bool :=
  match callee with
  | none => regionFrameOkB σ a none t r
  | some _ => true

/-- **At no frame root the export the gate checks is the export.** -/
theorem regionGateExp_of_roots_nil {a : AbiNames} {t : JasminTy} {r : Exported}
    (h : regionFrameRoots a none [t] r = []) : regionGateExp a none t r = r := by
  simp [regionGateExp, regionFrameCode_of_roots_nil h, regionFrameRes_of_roots_nil h]

/-- **The stages of the back half with the gate at the frame renaming**: the stages of
    `regionBack`, with the checks `regionCoB` and `calleeCtB` taken at the web code and the
    returned operands under the frame renaming of the allocation (`regionFrameCode`,
    `regionFrameRes`), and the side conditions `regionFrameOkB` of that renaming. -/
def regionBack' (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData := []) :
    Option (Lprog × List (BitVec 8)) :=
  if regionExportableB (legalizeRegion p) = true then
    match exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 with
    | some r0 =>
        match regionCallee linked (legalizeRegion p) r0.code with
        | some callee =>
            let r := regionWebsAt (regionWebsEx σ exportReg) callee r0
            match regionLprogC a (legalizeRegion p) callee (regionWebsEx σ exportReg) with
            | some (P, cert) =>
                regionEncode P (fun b =>
                    regionFrameOkB σ a callee t r
                      && regionCoB σ exportReg b t (regionFrameCode a callee [t] r)
                        (regionFrameRes a callee [t] r) cert callee a.fname
                      && calleeCtB σ exportReg callee b t (regionFrameCode a callee [t] r)
                        (regionFrameRes a callee [t] r) cert)
                  callee
            | none => none
        | none => none
    | none => none
  else none

/-- **At no frame root the back half with the gate at the frame renaming is the back
    half.** -/
theorem regionBack'_eq_of_roots_nil (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} (p : NFProg jasminDialect Γ [t]) (linked : List CalleeData)
    (h : ∀ r0 callee, exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0 →
      regionFrameRoots a callee [t] (regionWebsAt (regionWebsEx σ exportReg) callee r0) = []) :
    regionBack' σ a p linked = regionBack σ a p linked := by
  unfold regionBack' regionBack
  cases hr0 : exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 with
  | none => simp only
  | some r0 =>
      cases hc : regionCallee linked (legalizeRegion p) r0.code with
      | none => simp only [hc]
      | some callee =>
          simp only [hc, regionFrameOkB_of_roots_nil σ (h r0 callee hr0),
            regionFrameCode_of_roots_nil (h r0 callee hr0),
            regionFrameRes_of_roots_nil (h r0 callee hr0), Bool.true_and]
          rfl

/-- Every result of `regionBack'` on `p` comes from a legalised program that passes
    `regionExportableB`, with an export `r0`, its webs `r`, a printed body whose gated
    encoder's bytes are the result's bytes, and an allocation certificate `cert` of
    `regionLprogC`, such that the side conditions `regionFrameOkB` hold of `r`, and the code
    and the returned operands of `r` at the frame renaming pass `regionCoB` against the
    printed body at `cert` and the printed body passes `regionCtB` at them and `cert`. -/
theorem regionBack_spec' {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} {P : Lprog}
    {bytes : List (BitVec 8)} (h : regionBack' σ a p = some (P, bytes)) :
    regionExportableB (legalizeRegion p) = true ∧ ∃ r0 r b cert,
      exportR Γ.length a.fname (legalizeRegion p) Γ.length 0 = some r0
      ∧ r = regionWebsAt (regionWebsEx σ exportReg) none r0
      ∧ X86Backend.LprogBytes.encodeLfundefBytesChecked b = some bytes
      ∧ regionFrameOkB σ a none t r = true
      ∧ regionCoB σ exportReg b t (regionFrameCode a none [t] r) (regionFrameRes a none [t] r)
          cert = true
      ∧ regionCtB σ exportReg b t (regionFrameCode a none [t] r) (regionFrameRes a none [t] r)
          cert = true
      ∧ ∃ P0, regionLprogC a (legalizeRegion p) none (regionWebsEx σ exportReg)
        = some (P0, cert) := by
  unfold regionBack' at h
  split at h
  · rename_i hB
    split at h
    · rename_i r hr
      split at h
      · rename_i callee hc
        obtain rfl := regionCallee_nil hc
        split at h
        · rename_i P0 cert hP
          obtain ⟨b, hbs, hg⟩ := regionEncode_spec h
          simp only [Bool.and_eq_true] at hg
          refine ⟨hB, r, _, b, cert, hr, rfl, hbs, hg.1.1, ?_, hg.2, P0, hP⟩
          rw [← regionCoB_none_fn σ exportReg b t _ _ cert a.fname]
          exact hg.1.2
        · cases h
      · cases h
    · cases h
  · cases h

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
