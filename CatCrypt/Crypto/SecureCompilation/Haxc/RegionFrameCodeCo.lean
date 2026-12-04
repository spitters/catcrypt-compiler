/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionCoRefRun

/-!
# The byte theorem of a region export with the gate at the frame renaming

`regionCo_bytes_of_frame` is the statement of `RegionCoRefRun.regionCo_bytes_of_regionExp`
with the gate
`regionCoB` taken at the web code and the returned operands under the frame renaming of the
allocation (`regionFrameCode`, `regionFrameRes`) and the side conditions `regionFrameOkB`.
The run of the virtual body at the renamed code and operands (`regionVirtRun_frame`) is the
run of `regionVirt_run_frame`, or at an array result copy the run of the copy at the pullback
of the entry state (`regionVirt_run_copy_frame`), transferred along the renaming.

## Main results

* `regionVirt_run_copy_frame`: the run of the virtual body with an array result copy at the
  renamed code.
* `regionVirtRun_frame`: the run hypothesis `RegionVirtRun` at the renamed code and operands.
* `regionVirtRun_gateExp`: the run hypothesis `RegionVirtRun` at the export the gate checks.
* `regionCo_bytes_of_frame_virt`: the decoded bytes of a body that passes the gate at the
  export the gate checks halt with the result of the source program, keep the stack register,
  the callee-saved registers and the memory outside the frame, with the virtual run behind the
  final state.
* `regionCo_bytes_of_frame`: the same without the virtual run.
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
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionCoRefRun (RegionRunOut RegionVirtRun
  regionCo_bytes_run)

/-! ## 1. Renaming lemmas of the code shape -/

/-- A renaming that fixes the names of an operand fixes the operand. -/
theorem renOperand_eq_self {τ : String → String} {o : LOperand}
    (h : ∀ n ∈ opNames o, τ n = n) : renOperand τ o = o := by
  cases o <;> simp_all [renOperand, opNames]

/-- A renaming that fixes the names of an instruction fixes the instruction. -/
theorem renRM_eq_self {τ : String → String} {i : LinstrRM}
    (h : ∀ n ∈ instrNames i.1, τ n = n) : renRM τ i = i := by
  obtain ⟨w, tag⟩ := i
  cases w with
  | Lopn d o s =>
      have hd : d.map (renOperand τ) = d :=
        (List.map_congr_left fun x hx => renOperand_eq_self fun n hn =>
          h n (by simp only [instrNames, List.mem_flatMap, List.mem_append]
                  exact ⟨x, Or.inl hx, hn⟩)).trans (List.map_id _)
      have hs : s.map (renOperand τ) = s :=
        (List.map_congr_left fun x hx => renOperand_eq_self fun n hn =>
          h n (by simp only [instrNames, List.mem_flatMap, List.mem_append]
                  exact ⟨x, Or.inr hx, hn⟩)).trans (List.map_id _)
      simp only [renRM, renLinstrR, hd, hs]
  | _ => rfl

/-- The name of a renamed operand is the renamed name, for a renaming that fixes the empty
    name. -/
theorem operandName_renOperand {τ : String → String} (hτ : τ "" = "") (o : LOperand) :
    operandName (renOperand τ o) = τ (operandName o) := by
  cases o <;> simp [renOperand, operandName, hτ]

/-- An operand whose names are no frame-array name names no frame-array name. -/
theorem faB_operandName {o : LOperand} (h : ∀ n ∈ opNames o, faB n = false)
    (h0 : faB "" = false) : faB (operandName o) = false := by
  cases o <;> simp_all [operandName, opNames]

/-- The result move of renamed operands is the renamed result move. -/
theorem regionRet_map_renOperand (σ : AbiLayout) (nm : String → String) (t : JasminTy)
    {τ : String → String} (hτ : τ "" = "") (res : List LOperand) :
    regionRet σ nm t (res.map (renOperand τ))
      = (regionRet σ nm t res).map fun p => (τ p.1, p.2) := by
  unfold regionRet
  cases t <;> try rfl
  rcases res with _ | ⟨o, _ | ⟨o2, res⟩⟩ <;> cases σ.result <;>
    simp [operandName_renOperand hτ]

/-- The copies of renamed pairs are the renamed copies. -/
theorem movesOf_map_renRM (τ : String → String) (ps : List (String × String)) :
    (movesOf ps).map (renRM τ) = movesOf (ps.map fun p => (τ p.1, τ p.2)) := by
  simp [movesOf, renRM, renLinstrR, JasminLsemExportLower.movWire, renOperand]

/-- **The renamed result move** of a renaming that fixes the target of the move is the result
    move of the renamed operands. -/
theorem regionRet_moves_renRM (σ : AbiLayout) (t : JasminTy) (res : List LOperand)
    {τ : String → String} (hτ : τ "" = "")
    (hy : ∀ p ∈ regionRet σ exportReg t res, τ p.2 = p.2) :
    (movesOf (regionRet σ exportReg t res).toList).map (renRM τ)
      = movesOf (regionRet σ exportReg t (res.map (renOperand τ))).toList := by
  rw [movesOf_map_renRM, regionRet_map_renOperand _ _ _ hτ]
  cases h : regionRet σ exportReg t res with
  | none => rfl
  | some p => simp [hy p (by simp [h])]

/-- **The renamed result copy** of a renaming that fixes its index, scratch and version
    names is the result copy of the renamed source. -/
theorem resCopyCode_map_renRM {τ : String → String} {src D : String} {m : Nat}
    (hi : τ copyIdx = copyIdx) (ht : τ copyTmp = copyTmp)
    (hc : ∀ j, j ≤ m → τ (copyName D j) = copyName D j) :
    (resCopyCode src D m).map (renRM τ) = resCopyCode (τ src) D m := by
  unfold resCopyCode
  rw [List.map_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  have hj' := List.mem_range.mp hj
  simp [resCopyStep, renRM, renLinstrR, renOperand, movImmI, movI, hi, ht, hc j (by omega),
    hc (j + 1) (by omega)]

/-- The result buffer of an array result copy chosen by `regionCopy` without a callee is the
    buffer of the copy, at the length of the copy. -/
theorem regionCopy_resBuf {σ : AbiLayout} {nm : String → String} {t : JasminTy}
    {code : List LinstrRM} {res : List LOperand} {src D : String} {m : Nat}
    (h : regionCopy σ nm t none code res = some (src, D, m)) :
    regionResBuf σ nm = some (D, m) := by
  unfold regionCopy at h
  split at h
  · rename_i D' n hb
    simp only [Option.filter_eq_some_iff, beq_iff_eq] at h
    obtain ⟨hc, hn⟩ := h
    unfold resCopyOf at hc
    split at hc
    · split at hc
      · simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨-, rfl, -⟩ := hc
        grind
      · cases hc
    · cases hc
  · cases h

/-! ## 2. The run of the result copy from an entry state -/

section EntryCopy

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagNestJoin (lsemFuelMemF_segF
  runStraightF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf_isLopn movesOf_length)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiEntryM storeAgreesM_of_abi)
open CatCrypt.Crypto.SecureCompilation.X86Backend.X86Isa (x86Isa)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg

/-- **The run of the virtual body of a region export with a result copy from an entry
    state** `s0`: the statement of `regionVirt_run_copy` at an ABI entry `s0` of `sa` on
    which the copies of the parameter registers change only the program counter. -/
theorem regionVirt_run_copy_of_entry (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {m : Nat} {p : NFProg jasminDialect Γ [.stackArr 64 m]}
    (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [.stackArr 64 m])
    (hden : p.denote fuel V = some v) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) :
    ∃ (k : Nat) (t : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ t.prog.base.getArr (copyName D m) 64 m
        = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [.stackArr 64 m])
          (t := .stackArr 64 m) .here v) := by
  have hag0 := storeAgreesM_of_abi hV habi
  have hag1 : StoreAgreesM Γ.length Γ.length
      ({ s0 with reg := { s0.reg with lpc := σ.args.length } } : LstateM) V :=
    StoreAgreesM.of_regionFrame (n := 0) rfl hag0
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  have hlen : (argBind σ nm).length = σ.args.length := by
    simp [argBind, movesOf_length, argPairs]
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨k, t0, hs, hat, hres, hfrm, -⟩ := exportR_sim Γ.length fn hp Γ.length 0 r hr rfl
    le_rfl (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m)) (argBind σ nm)
    (resCopyCode src D m) rfl rfl
    (fun l _ => (findLabelMem_eq_none_iff l _).mpr (by rw [labelsOf_of_isLopn hlop]; simp))
    fuel V v
    { prog := { base := { s0 with reg := { s0.reg with lpc := σ.args.length } }, lfn := fn },
      zf := false }
    hden ⟨rfl, hlen.symm⟩ hag1
  obtain ⟨op, hop, harr⟩ := hres.decodeArrM_single
  have harr' : t0.prog.base.getArr src 64 m = some (Ctxt.Var.lookup (d := jasminDialect)
      (Γ := [.stackArr 64 m]) (t := .stackArr 64 m) .here v) := by
    rw [← hsrc op hop]; exact harr
  obtain ⟨a0, hD0⟩ : ∃ a0, t0.prog.base.getArr D 64 m = some a0 := by
    obtain ⟨j, a, hj, hk, rfl⟩ := hD
    rw [hfrm.2 (argName j) 64 m (fun i _ => (JasminLsemSimulation.regName_ne_argName i j).symm)
      (fun l _ => (JasminLsemExportTransfer.loopCtr_ne_argName l j).symm)]
    exact ⟨_, habi.arr j a m hj hk⟩
  obtain ⟨u, hsu, hatu, hu⟩ := steps_resCopy
    (P := singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m)) hm
    (argBind σ nm ++ r.code) [] t0 (by simp [singletonProgM])
    (by rw [List.length_append]; exact hat) harr' hD0 hfr
  have hhalt := halted_of_atPc hatu (by
    simp [singletonProgM, resCopyCode, List.length_flatMap, resCopyStep]; omega)
  have hfin := lsemFuelMemF_of_steps x86Isa _ (hs.trans hsu.1) hhalt 0
  rw [X86Backend.X86Isa.x86Isa_lsemFuelMemF] at hfin
  refine ⟨(argBind σ nm).length + (k + 3 * m + 0), u, ?_, hu⟩
  rw [lsemFuelMemF_segF _ fn rfl (argBind σ nm) s0 false (k + 3 * m + 0) hlop
    (fun i hi => by
      rw [habi.pc]
      change (argBind σ nm ++ r.code ++ resCopyCode src D m)[0 + i]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hi]), hpre,
    Option.bind_some]
  exact hfin

/-- **The run of the virtual body of the webs of a region export with a result copy from an
    entry state** `s0`: the statement of `regionVirt_run_copy_webs` at an ABI entry `s0` of
    `sa` on which the copies of the parameter registers change only the program counter. -/
theorem regionVirt_run_copy_webs_of_entry (σ : AbiLayout) (nm : String → String)
    (fn : String) {Γ : Ctxt jasminDialect} {m : Nat}
    {p : NFProg jasminDialect Γ [.stackArr 64 m]} (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ex : List String) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [.stackArr 64 m])
    (hden : p.denote fuel V = some v) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j) (hDex : D ∈ ex)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) :
    ∃ (k : Nat) (t : LstateMF),
      lsemFuelMemF (singletonProgM fn
          (argBind σ nm ++ (regionWebs ex r).code ++ resCopyCode src D m)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ t.prog.base.getArr (copyName D m) 64 m
        = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [.stackArr 64 m])
          (t := .stackArr 64 m) .here v) := by
  have hlop : ∀ i ∈ argBind σ nm, JasminLsemMemLoop.IsLopn i := movesOf_isLopn _
  obtain ⟨n0, t0, t1, hst, hat, hres, hfrm, -, harr0, -⟩ := regionVirt_steps_webs_of_entry σ nm
    fn hp hr ex (resCopyCode src D m) sa V hV s0 habi fuel v hden
  obtain ⟨op, hop, harr⟩ := hres.decodeArrM_single
  have hsrcO : src ∈ regionWebsObs ex r := by
    rw [← hsrc op hop]
    simp [regionWebsObs, hop]
  have harr' : t0.prog.base.getArr src 64 m = some (Ctxt.Var.lookup (d := jasminDialect)
      (Γ := [.stackArr 64 m]) (t := .stackArr 64 m) .here v) := by
    have h1 : t1.prog.base.getArr src 64 m = some (Ctxt.Var.lookup (d := jasminDialect)
        (Γ := [.stackArr 64 m]) (t := .stackArr 64 m) .here v) := by
      rw [← hsrc op hop]; exact harr
    unfold LstateM.getArr at h1 ⊢
    rw [harr0 src hsrcO]
    exact h1
  obtain ⟨a0, hD0⟩ : ∃ a0, t0.prog.base.getArr D 64 m = some a0 := by
    have hD1 : ∃ a0, t1.prog.base.getArr D 64 m = some a0 := by
      obtain ⟨j, a, hj, hk, rfl⟩ := hD
      rw [hfrm.2 (argName j) 64 m (fun i _ => (JasminLsemSimulation.regName_ne_argName i j).symm)
        (fun l _ => (JasminLsemExportTransfer.loopCtr_ne_argName l j).symm)]
      exact ⟨_, habi.arr j a m hj hk⟩
    obtain ⟨a0, h1⟩ := hD1
    refine ⟨a0, ?_⟩
    unfold LstateM.getArr at h1 ⊢
    rw [harr0 D (List.mem_append_right _ hDex)]
    exact h1
  obtain ⟨u, hsu, hatu, hu⟩ := steps_resCopy
    (P := singletonProgM fn (argBind σ nm ++ (regionWebs ex r).code ++ resCopyCode src D m)) hm
    (argBind σ nm ++ (regionWebs ex r).code) [] t0 (by simp [singletonProgM]) hat harr' hD0 hfr
  have hhalt := halted_of_atPc hatu (by
    simp [singletonProgM, resCopyCode, List.length_flatMap, resCopyStep]; omega)
  have hfin := lsemFuelMemF_of_steps x86Isa _ (hst.trans hsu.1) hhalt 0
  rw [X86Backend.X86Isa.x86Isa_lsemFuelMemF] at hfin
  refine ⟨(argBind σ nm).length + (n0 + 3 * m + 0), u, ?_, hu⟩
  rw [lsemFuelMemF_segF _ fn rfl (argBind σ nm) s0 false (n0 + 3 * m + 0) hlop
    (fun i hi => by
      rw [habi.pc]
      change (argBind σ nm ++ (regionWebs ex r).code ++ resCopyCode src D m)[0 + i]? = _
      rw [Nat.zero_add, List.append_assoc, List.getElem?_append_left hi]), hpre,
    Option.bind_some]
  exact hfin

/-- **The run of the virtual body of an exported code with a result copy from an entry
    state** `s0`: the statement of `regionVirt_run_copy_of_regionExp` at an ABI entry `s0` of
    `sa` on which the copies of the parameter registers change only the program counter. -/
theorem regionVirt_run_copy_of_regionExp_of_entry (σ : AbiLayout) (nm : String → String)
    (fn : String) {Γ : Ctxt jasminDialect} {m : Nat}
    {p : NFProg jasminDialect Γ [.stackArr 64 m]} (hp : RegionExportable p) {ex : List String}
    {r : Exported} (hr : RegionExp fn p ex r) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (s0 : LstateM) (habi : AbiEntryM σ sa s0)
    (hpre : runStraightF (argBind σ nm) s0 false
      = some ({ s0 with reg := { s0.reg with lpc := σ.args.length } }, false))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [.stackArr 64 m])
    (hden : p.denote fuel V = some v) {src D : String}
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j) (hDex : D ∈ ex)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) :
    ∃ (k : Nat) (t : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ r.code ++ resCopyCode src D m)) k
        { prog := { base := s0, lfn := fn }, zf := false } = some t
      ∧ t.prog.base.getArr (copyName D m) 64 m
        = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [.stackArr 64 m])
          (t := .stackArr 64 m) .here v) := by
  obtain ⟨r0, hr0, rfl | rfl⟩ := hr
  · exact regionVirt_run_copy_of_entry σ nm fn hp hr0 sa V hV s0 habi hpre fuel v hden hsrc hD
      hm hfr
  · rw [regionWebs_res] at hsrc
    exact regionVirt_run_copy_webs_of_entry σ nm fn hp hr0 ex sa V hV s0 habi hpre fuel v hden
      hsrc hD hDex hm hfr

end EntryCopy

/-- **The run of the virtual body with a result copy at a renaming.** For a renaming `τ`
    usable on `N` that fixes the argument names and the instructions of the argument binding,
    and an exported code whose virtual body with the result copy mentions names of `N` only
    and passes `CondOK`: the argument binding, the renamed code and the renamed result copy
    have a halting run from the entry state, into a state related by `τ` to a state in which
    `copyName D m` holds the result. -/
theorem regionVirt_run_copy_frame (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {m : Nat} {p : NFProg jasminDialect Γ [.stackArr 64 m]}
    (hp : RegionExportable p) {ex : List String} {r : Exported}
    (hr : RegionExp fn p ex r) {fr : String → Option (BitVec 64)}
    (E : EntryFacts σ nm fr) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j)
    {τ : String → String} {N : String → Prop} (hτ : RenOn τ N)
    (hτa : ∀ j, j < σ.args.length → τ (argName j) = argName j)
    (hτb : ∀ i ∈ argBind σ nm, ∀ n ∈ instrNames i.1, τ n = n)
    (hpre : (argBind σ nm).map (renRM τ) = argBind σ nm) {src D : String}
    (hn : ∀ i ∈ argBind σ nm ++ r.code ++ resCopyCode src D m, ∀ n ∈ instrNames i.1, N n)
    (hc : ∀ i ∈ argBind σ nm ++ r.code ++ resCopyCode src D m, CondOK i) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hS : ArgSrc σ nm fr sa)
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [.stackArr 64 m])
    (hden : p.denote fuel V = some v)
    (hsrc : ∀ op, r.res = [op] → operandName op = src)
    (hD : ∃ j a, σ.args[j]? = some a ∧ a.kind = .words m ∧ D = argName j) (hDex : D ∈ ex)
    (hm : m < 2 ^ 64) (hfr : ∀ i, i < m → src ≠ copyName D (i + 1)) :
    ∃ (k : Nat) (t t' : LstateMF),
      lsemFuelMemF (singletonProgM fn
          (argBind σ nm ++ r.code.map (renRM τ) ++ (resCopyCode src D m).map (renRM τ))) k
        { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false } = some t'
      ∧ RelF τ N t t'
      ∧ t.prog.base.getArr (copyName D m) 64 m
        = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [.stackArr 64 m])
          (t := .stackArr 64 m) .here v) := by
  obtain ⟨k, t, hrun, harr⟩ := regionVirt_run_copy_of_regionExp_of_entry σ nm fn hp hr sa V hV
    _ (abiEntryM_pullM hτa (entryV_abiEntry E.argF E.argG hU))
    (argBind_pull_entryV E.argF E.argG hS hτb) fuel v hden hsrc hD hDex hm hfr
  let s0 : LstateMF := { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false }
  obtain ⟨t', ht', hR⟩ := lsemFuelMemF_frameCode (s := s0) hτ fn _ _ _ hpre hn hc k hrun
  exact ⟨k, t, t', ht', hR, harr⟩

/-! ## 3. The run of the virtual body at the frame renaming -/

/-- **The renamed code and operands of an exported code have the run of their virtual
    body**: under the facts `FrameOk` of the frame renaming at `roots`, the code and the
    returned operands of an exported code `r`, renamed by `frameRen roots`, satisfy
    `RegionVirtRun` at the array result copy `regionCopy` of the renamed code. -/
theorem regionVirtRun_frame {σ : AbiLayout} {fn : String} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp fn p (regionWebsEx σ exportReg) r) {roots : List (String × Nat)}
    (F : FrameOk σ roots t r) (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    RegionVirtRun σ exportReg fn t (r.code.map (renRM (frameRen roots)))
      (r.res.map (renOperand (frameRen roots)))
      (regionCopy σ exportReg t none (r.code.map (renRM (frameRen roots)))
        (r.res.map (renOperand (frameRen roots)))) sa v := by
  intro fr E un hU hS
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
      obtain ⟨k, s', s, s0, s1, hrun, hR, hag, hlvm, harr1, hnone, hmv, -⟩ :=
        regionVirt_run_frame σ exportReg fn hp hr (regionRet σ exportReg t r.res) E un hU hτ
          hτa hτb hpre (fun i hi => F.names i (hbody i hi)) (fun i hi => F.cond i (hbody i hi))
          sa V hV hS fuel v hv
      have hmoves := regionRet_moves_renRM σ t r.res hτ.fix (fun q hq => F.fix _ (by
        simp only [frameFixNames, List.mem_append, List.mem_map, Option.mem_toList]
        exact Or.inl (Or.inr ⟨q, hq, rfl⟩)))
      refine ⟨k, s', ?_, ?_⟩
      · rw [regionCoCode, ← hmoves, ← List.append_assoc]
        exact hrun
      · simp only [regionOut]
        cases t with
        | reg w =>
            intro x y hxy
            rw [regionRet_map_renOperand _ _ _ hτ.fix] at hxy
            obtain ⟨⟨x0, y0⟩, h0, he⟩ := Option.map_eq_some_iff.mp hxy
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            obtain ⟨op, hop, hval⟩ := hag.getW_single
            have hx : x0 = operandName op := by
              simp only [regionRet, hop] at h0
              split at h0
              · simp only [Option.some.injEq, Prod.mk.injEq] at h0
                grind
              · cases h0
            subst hx
            have hmem : y0 ∈ frameFixNames σ (.reg w) r := by
              simp only [frameFixNames, List.mem_append, List.mem_map, Option.mem_toList]
              exact Or.inl (Or.inr ⟨_, h0, rfl⟩)
            rw [← F.fix _ hmem, RelF.getW_eq hR (F.fixN _ hmem)]
            unfold LstateN.getW at hval ⊢
            rw [hmv _ y0 h0, hlvm]
            exact hval
        | stackArr w n =>
            intro op' hop'
            obtain rfl : s = s0 := hnone (by simp [regionRet])
            obtain ⟨op, hop, harr⟩ := hag.decodeArrM_single
            rw [hop] at hop'
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hop'
            subst hop'
            have hN : faB (operandName op) = false :=
              faB_operandName (F.res op (by simp [hop])) hτ.emp
            rw [operandName_renOperand hτ.fix, hR.1.getArr hN]
            unfold LstateM.getArr
            rw [harr1 _ (by simp [regionWebsObs, hop])]
            exact harr
        | inlineInt => trivial
        | bool => trivial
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
      obtain ⟨k, s, s', hrun, hR, harr⟩ := regionVirt_run_copy_frame σ exportReg fn hp hr E un hU
        hτ hτa hτb hpre (fun i hi => F.names i (hbody2 i hi))
        (fun i hi => F.cond i (hbody2 i hi)) sa V hV hS fuel v hv
        (fun o h => by rw [hop] at h; obtain rfl := (List.cons.inj h).1; rfl) hD hDex hm hfr
      have hfx : ∀ x ∈ copyIdx :: copyTmp :: (List.range (m + 1)).map (copyName D),
          frameRen roots x = x := fun x hx => F.fix x (hfixC x hx)
      rw [resCopyCode_map_renRM (hfx _ (by simp)) (hfx _ (by simp))
        (fun j hj => hfx _ (by simp only [List.mem_cons, List.mem_map, List.mem_range]; grind))]
        at hrun
      refine ⟨k, s', ?_, ?_⟩
      · rw [← hsrc', operandName_renOperand hτ.fix]
        simpa [regionCoCode, regionRet, movesOf, List.append_assoc] using hrun
      · intro o ho
        simp only [regionOut, List.cons.injEq, and_true] at ho
        subst ho
        have hmem := hfixC (copyName D m) (by simp; grind)
        have h1 := hR.1.getArr (F.fixN _ hmem) 64 m
        rw [F.fix _ hmem] at h1
        change s'.prog.base.getArr (copyName D m) 64 m = _
        rw [h1]
        exact harr

/-- **A region export on the decoded bytes through the reference of the gate at the frame
    renaming, at a frame root**: `regionCo_bytes_of_frame` at a nonempty list of frame
    roots, from `regionCo_bytes_run` and `regionVirtRun_frame`. -/
theorem regionCo_bytes_of_frame_ok {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp a.fname p (regionWebsEx σ exportReg) r) {body : Lcmd}
    {cert : List (String × String)} (hok : regionFrameOkB σ a none t r = true)
    (hnil : regionFrameRoots a none [t] r ≠ [])
    (hg : regionCoB σ exportReg body t (regionFrameCode a none [t] r)
      (regionFrameRes a none [t] r) cert = true)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', X86Backend.LprogBytesDecode.decodeLprog
        (X86Backend.LprogBytes.encodeLfundefBytes body) = some prog
      ∧ X86Backend.RInstrSemantics.Halts Ascent.RInstrAddrMem.aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)) := by
  have F := regionFrameOkB_spec hok hnil
  have hne : (regionFrameRoots a none [t] r).isEmpty = false := by simpa using hnil
  have hres : regionFrameRes a none [t] r
      = r.res.map (renOperand (frameRen (regionFrameRoots a none [t] r))) := by
    simp [regionFrameRes, hne]
  rw [regionFrameCode_eq_map, hres] at hg
  obtain ⟨prog, sa', hd, hh, hR, -⟩ := regionCo_bytes_run (fn := a.fname) hg sa hreg
    (regionVirtRun_frame hp hr F sa V hV fuel hv)
  exact ⟨prog, sa', hd, hh, hR⟩

section GateBytes

open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (RunSafe)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun (runA)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (AccessIn)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionCoRefRun (regionCo_bytes_run_virt
  regionVirtRun_of_regionExp)

/-- **The export the gate checks has the run of its virtual body**: under the side conditions
    `regionFrameOkB`, the code and the returned operands of `regionGateExp a none t r` satisfy
    `RegionVirtRun` at their array result copy `regionCopy`: `regionVirtRun_of_regionExp` at
    no frame root, `regionVirtRun_frame` otherwise. -/
theorem regionVirtRun_gateExp {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]} (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp a.fname p (regionWebsEx σ exportReg) r)
    (hok : regionFrameOkB σ a none t r = true) (sa : AState) (V : Ctxt.Valuation Γ)
    (hV : AbiValOf σ sa V) (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    RegionVirtRun σ exportReg a.fname t (regionGateExp a none t r).code
      (regionGateExp a none t r).res
      (regionCopy σ exportReg t none (regionGateExp a none t r).code
        (regionGateExp a none t r).res) sa v := by
  by_cases hnil : regionFrameRoots a none [t] r = []
  · rw [regionGateExp_of_roots_nil hnil]
    exact regionVirtRun_of_regionExp hp hr rfl sa V hV fuel hv
  · have hne : (regionFrameRoots a none [t] r).isEmpty = false := by simpa using hnil
    have hres : regionFrameRes a none [t] r
        = r.res.map (renOperand (frameRen (regionFrameRoots a none [t] r))) := by
      simp [regionFrameRes, hne]
    change RegionVirtRun σ exportReg a.fname t (regionFrameCode a none [t] r)
      (regionFrameRes a none [t] r)
      (regionCopy σ exportReg t none (regionFrameCode a none [t] r)
        (regionFrameRes a none [t] r)) sa v
    rw [regionFrameCode_eq_map, hres]
    exact regionVirtRun_frame hp hr (regionFrameOkB_spec hok hnil) sa V hV fuel hv

/-- **A region export on the decoded bytes through the reference of the gate at the frame
    renaming, with the virtual run**: the statement of
    `RegionCoRefRun.regionCo_bytes_of_regionExp`, with the run of the virtual body behind the
    final state (`RegionVirtCells`), with the gate `regionCoB` at the code and the operands of
    the export the gate checks
    (`regionGateExp`), under the side conditions `regionFrameOkB`; from
    `regionCo_bytes_run_virt` and `regionVirtRun_gateExp`. -/
theorem regionCo_bytes_of_frame_virt {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp a.fname p (regionWebsEx σ exportReg) r) {body : Lcmd}
    {cert : List (String × String)} (hok : regionFrameOkB σ a none t r = true)
    (hg : regionCoB σ exportReg body t (regionGateExp a none t r).code
      (regionGateExp a none t r).res cert = true)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', X86Backend.LprogBytesDecode.decodeLprog
        (X86Backend.LprogBytes.encodeLfundefBytes body) = some prog
      ∧ X86Backend.RInstrSemantics.Halts Ascent.RInstrAddrMem.aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ RegionVirtCells σ exportReg
          (regionCoParts σ exportReg body t (regionGateExp a none t r).code
            (regionGateExp a none t r).res cert).ps
          (regionCoParts σ exportReg body t (regionGateExp a none t r).code
            (regionGateExp a none t r).res cert).cells body
          (regionCoParts σ exportReg body t (regionGateExp a none t r).code
            (regionGateExp a none t r).res cert).ref a.fname sa sa'
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false :=
  regionCo_bytes_run_virt hg sa hreg (regionVirtRun_gateExp hp hr hok sa V hV fuel hv)

/-- **A region export on the decoded bytes through the reference of the gate at the frame
    renaming**: the statement of `RegionCoRefRun.regionCo_bytes_of_regionExp` with the gate
    `regionCoB` at
    the code and the operands of the export the gate checks (`regionGateExp`), under the side
    conditions `regionFrameOkB`; `regionCo_bytes_of_frame_virt` without the virtual run. -/
theorem regionCo_bytes_of_frame {σ : AbiLayout} {a : AbiNames}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp a.fname p (regionWebsEx σ exportReg) r) {body : Lcmd}
    {cert : List (String × String)} (hok : regionFrameOkB σ a none t r = true)
    (hg : regionCoB σ exportReg body t (regionGateExp a none t r).code
      (regionGateExp a none t r).res cert = true)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', X86Backend.LprogBytesDecode.decodeLprog
        (X86Backend.LprogBytes.encodeLfundefBytes body) = some prog
      ∧ X86Backend.RInstrSemantics.Halts Ascent.RInstrAddrMem.aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  obtain ⟨prog, sa', hd, hh, hR, hsp, hcs, hkeep, -, hA⟩ :=
    regionCo_bytes_of_frame_virt hp hr hok hg sa V hV hreg fuel hv
  exact ⟨prog, sa', hd, hh, hR, hsp, hcs, hkeep, hA⟩

end GateBytes

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
