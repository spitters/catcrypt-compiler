/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionGate

/-!
# The byte theorems of the gate over a run of the virtual body

The byte theorems of the gate at an exported code `r` of `RegionExp` read `r` only through a
run of its virtual body from the entry state `entryV`. This file states that run as a property
`RegionVirtRun` of an arbitrary code and returned operands: from every entry state of the
layout, the argument binding followed by the code with its result copies (`regionCoCode`)
halts in a state that holds the result at the returned operands (`RegionRunOut`). The byte
theorems hold at every code and operands that pass the gate and have such a run
(`coRef_bytes_run`, `coRef_bytes_copy_run`, `regionCo_bytes_run`). An exported code of
`RegionExp` has the run (`regionVirtRun_of_regionExp`), and the byte theorems at an exported
code follow (`coRef_bytes_of_regionExp`, `coRef_bytes_copy_of_regionExp`,
`regionCo_bytes_of_regionExp`).

## Main definitions

* `RegionRunOut`: the final state holds the result at the returned operands.
* `RegionVirtRun`: from every entry state, the virtual body of a code halts in such a state.

## Main results

* `regionVirtRun_of_regionExp`: an exported code of `RegionExp` has the run.
* `coRef_bytes_run`, `coRef_bytes_copy_run`: the byte references of the gate over the run.
* `regionCo_bytes_run`: the decoded bytes of a body that passes the gate and has the run halt
  with the result of the source program.
* `coRef_bytes_of_regionExp`, `coRef_bytes_copy_of_regionExp`, `regionCo_bytes_of_regionExp`:
  the same at an exported code of `RegionExp`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionCoRefRun

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (lsemFuelMemF LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf_isLopn movesOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf AbiEntryM)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg abiBase)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes (encodeLfundefBytes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (cellAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState read64)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCellFold (Slots isArrB isCellB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCells (cellIdx)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CellFoldLReg (cellFoldLR)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (RunSafe)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun (runA)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (AccessIn)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagPrefix (lsemFuelMemF_prepend)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemFuseMulHi (clsB fuseMulHiRM KeptN
  fuseMulHi_lsemFuelMemF_pre)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHiAbi (e64_of_abiEntryM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (mulxFree)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCoalesceCfg (coCfgB renArr)

/-! ## 1. The run of the virtual body as a property of a code -/

/-- **The result held by a final state** `s` at the returned operands `res` of result type
    `t`: for a register result, the target `y` of the result copy `regionRet` holds the
    result; for an array result, the array named by the single returned operand holds it. -/
def RegionRunOut (σ : AbiLayout) (nm : String → String) :
    (t : JasminTy) → List LOperand → Ctxt.Valuation (d := jasminDialect) [t] → LstateM → Prop
  | .reg w, res, v, s => ∀ x y, regionRet σ nm (.reg w) res = some (x, y) →
      s.reg.getW y w = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.reg w])
        (t := JasminTy.reg w) .here v)
  | .stackArr w n, res, v, s => ∀ op, res = [op] →
      s.getArr (operandName op) w n = some (Ctxt.Var.lookup (d := jasminDialect)
        (Γ := [JasminTy.stackArr w n]) (t := JasminTy.stackArr w n) .here v)
  | _, _, _, _ => True

/-- **The run of the virtual body of a code** `code` with returned operands `res` at the
    array result copy `cp`: from the entry state `entryV σ fr sa un` of every frame `fr` and
    renaming `un` satisfying the entry facts of `σ`, the argument binding followed by
    `regionCoCode σ nm t code res cp` halts in a state that holds the value `v` at the
    returned operands `regionOut cp res` (`RegionRunOut`). -/
def RegionVirtRun (σ : AbiLayout) (nm : String → String) (fn : String) (t : JasminTy)
    (code : List LinstrRM) (res : List LOperand) (cp : Option (String × String × Nat))
    (sa : AState) (v : Ctxt.Valuation (d := jasminDialect) [t]) : Prop :=
  ∀ (fr : String → Option (BitVec 64)), EntryFacts σ nm fr → ∀ un : String → String,
    (∀ j, j < σ.args.length → un (argName j) = argName j) → ArgSrc σ nm fr sa →
    ∃ (k : Nat) (s : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ regionCoCode σ nm t code res cp)) k
        { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false } = some s
      ∧ RegionRunOut σ nm t (regionOut cp res) v s.prog.base

/-- **An exported code has the run of its virtual body**: for an exported code `r` of
    `RegionExp fn p (regionWebsEx σ nm) r` and its array result copy `cp` of `regionCopy`, at
    a valuation `V` that `σ` reads off `sa` at which `p` denotes `v`, the code and the
    returned operands of `r` satisfy `RegionVirtRun` (`regionVirt_run_of_regionExp`,
    `regionVirt_run_copy_of_regionExp`). -/
theorem regionVirtRun_of_regionExp {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp fn p (regionWebsEx σ nm) r)
    {cp : Option (String × String × Nat)} (hcp : regionCopy σ nm t none r.code r.res = cp)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    RegionVirtRun σ nm fn t r.code r.res cp sa v := by
  intro fr E un hU hS
  rcases cp with _ | ⟨src, D, m⟩
  · obtain ⟨k, s, s0, su, hrun, hag, hlvm, harr1, hnone, hmv, -⟩ :=
      regionVirt_run_of_regionExp σ nm fn hp hr (regionRet σ nm t r.res) E un hU sa V hV hS
        fuel v hv
    refine ⟨k, s, by simpa only [regionCoCode, List.append_assoc] using hrun, ?_⟩
    cases t with
    | reg w =>
        intro x y hxy
        obtain ⟨op, hop, hval⟩ := hag.getW_single
        have hx : x = operandName op := by
          simp only [regionOut, regionRet, hop] at hxy
          split at hxy
          · simp only [Option.some.injEq, Prod.mk.injEq] at hxy
            grind
          · cases hxy
        subst hx
        unfold LstateN.getW at hval ⊢
        rw [hmv _ y hxy, hlvm]
        exact hval
    | stackArr w n =>
        intro op hop
        obtain rfl : s = s0 := hnone rfl
        obtain ⟨op', hop', harr⟩ := hag.decodeArrM_single
        have hop0 : r.res = [op] := hop
        rw [hop0] at hop'
        obtain rfl := (List.cons.inj hop').1
        unfold LstateM.getArr
        rw [harr1 _ (by simp [regionWebsObs, hop0])]
        exact harr
    | inlineInt => trivial
    | bool => trivial
  · obtain ⟨-, rfl, ⟨op, hop, hsrc⟩, hD, hm, hfr⟩ := regionCopy_some hcp
    obtain ⟨k, s, hrun, harr⟩ := regionVirt_run_copy_of_regionExp σ nm fn hp hr E un hU sa V hV
      hS fuel v hv
      (fun op' h => by rw [hop] at h; obtain rfl := (List.cons.inj h).1; exact hsrc) hD
      (regionCopy_mem_regionWebsEx hcp) hm hfr
    refine ⟨k, s, by simpa [regionCoCode, regionRet, movesOf, List.append_assoc] using hrun, ?_⟩
    intro op' hop'
    obtain rfl := (List.cons.inj hop').1
    exact harr

/-! ## 2. The byte theorems over the run -/

/-- **`coRef_bytes_run` at an array result copy.** The statement of
    `coRef_bytes_copy_of_regionExp` at a code `code` with returned operands `res`, with the
    run of the virtual body `RegionVirtRun` in place of the exported code of `RegionExp`. -/
theorem coRef_bytes_copy_run {σ : AbiLayout} {nm : String → String} {fn : String}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {body : Lcmd}
    {ps : List (String × String)} {R : Slots} {outs : List String} {B : List LinstrRM}
    {cp : Option (String × String × Nat)} (hcp : regionCopy σ nm t none code res = cp)
    {src D : String} {m : Nat} (hcs : cp = some (src, D, m))
    (hcl : (regionCoCode σ nm t code res cp).all (fun i => clsB i && mulxFree i) = true)
    (hco : coCfgB (regionAliasN σ nm t res (regionCoCode σ nm t code res cp))
      (regionCoCode σ nm t code res cp)
      (liveArrCert (regionCoCode σ nm t code res cp) (regionCoObs t (regionOut cp res)))
      (regionCoObs t (regionOut cp res)) = true)
    (hfix : (liveArrCert (regionCoCode σ nm t code res cp)
      (regionCoObs t (regionOut cp res)) 0).all
      (fun x => regionAliasN σ nm t res (regionCoCode σ nm t code res cp) x == x) = true)
    (hren : renB σ nm [] (regionCoBodyC σ nm t code res cp) ps = true)
    (hobs : (regionCoObs t (regionOut cp res)).all (fun A =>
      (loopNames (regionCoBodyC σ nm t code res cp)).contains
        (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A)) = true)
    (hres : regionResultB σ nm body t ((regionOut cp res).map fun op =>
      .reg (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) (operandName op)))
        = true)
    (himg : renImageB σ nm ps R outs body B = true)
    (houtC : ∀ A ∈ regionCoObs t (regionOut cp res), ∀ p ∈ R,
      p.1 = renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A) →
      ∀ j, j < p.2 → memName p.1 (8 * j) ∈ outs)
    (hB : ∀ (sa : AState), σ.Regions sa → ∀ (k : Nat) (s : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ movesOf ps
          ++ (regionCoBodyC σ nm t code res cp).map (renRM (renOf ps)))) k
        { prog := { base := entryV σ (frameE body sa) sa (unren ps), lfn := fn }, zf := false }
          = some s →
      ∃ (k' : Nat) (s' : LstateMF),
        lsemFuelMemF (singletonProgM fn B) k'
          { prog := { base := emptiedEntry σ ps R body sa, lfn := fn }, zf := false } = some s'
        ∧ (∀ A ∈ regionCoObs t (regionOut cp res),
          isArrB R (renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A))
            = false →
          ∀ w n, s'.prog.base.getArr
              (renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A)) w n
            = s.prog.base.getArr
              (renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A)) w n)
        ∧ (∀ A ∈ regionCoObs t (regionOut cp res), ∀ p ∈ R,
          p.1 = renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A) →
          ∃ arr : Fin p.2 → BitVec 64, s.prog.base.getArr p.1 64 p.2 = some arr
            ∧ ∀ j (hj : j < p.2),
              s'.prog.base.reg.lvm (memName p.1 (8 * j)) = ⟨64, arr ⟨j, hj⟩⟩)
        ∧ ∀ y ∈ (regionRet σ nm t res).toList.map Prod.snd, isCellB R y = false →
          s'.prog.base.reg.lvm y = s.prog.base.reg.lvm y)
    (sa : AState) (hreg : σ.Regions sa) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hvr : RegionVirtRun σ nm fn t code res cp sa v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ RegionVirtCells σ nm ps R body B fn sa sa'
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  subst hcs
  obtain ⟨-, rfl, -, -, -, -⟩ := regionCopy_some hcp
  have RF := renB_spec hren
  have E := entryB_spec (renImageB_entryB himg) sa
  have hI := himg
  simp only [renImageB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hI
  have hlen := hI.2
  have hS := E.argSrc hreg.stackIn
  obtain ⟨k, s, hrun0, hout⟩ := hvr _ E (unren ps) (fun j hj => (RF.unr j hj).1) hS
  have harr : s.prog.base.getArr (copyName D m) 64 m
      = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr 64 m])
        (t := JasminTy.stackArr 64 m) .here v) := hout _ rfl
  set C := regionCoCode σ nm (.stackArr 64 m) code res (some (src, D, m)) with hC
  obtain ⟨k1, s1, hrun1, harrs, -⟩ := regionRef_run (C := C)
    E sa hS (fun i hi => (clsB_ctl_cond
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcl i hi)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcl i hi)).2).1) hco
    (fun x hx => by simpa using List.all_eq_true.mp hfix x hx) RF k s hrun0
  obtain ⟨k', s', hrun', hA2, hC2, -⟩ := hB sa hreg k1 s1 hrun1
  obtain ⟨prog, sa', hd, hh, hcells, hcellR, -, hsp, hcs, hkeep, hA⟩ := renImage_bytes himg
    (fun j hj => (RF.unr j hj).2) sa hreg fn k' s' hrun'
  refine ⟨prog, sa', hd, hh, ?_, hsp, hcs, hkeep, ⟨k', s', hrun', hcells⟩, hA⟩
  have hmem : copyName D m
      ∈ regionCoObs (.stackArr 64 m) (regionOut (some (src, D, m)) res) :=
    List.mem_singleton_self _
  have hN := List.all_eq_true.mp hobs _ hmem
  rw [List.contains_eq_mem, decide_eq_true_eq] at hN
  simp only [regionResultB, regionOut, List.map] at hres
  split at hres
  · rename_i RA k'' op' hσ hop'
    obtain rfl := (List.cons.inj hop').1
    simp only [Bool.and_eq_true, beq_iff_eq] at hres
    obtain ⟨⟨⟨-, hk⟩, hA⟩, hslot⟩ := hres
    have hunA : unren ps (renOf ps (regionAliasN σ nm (.stackArr 64 m) res C (copyName D m)))
        = regionAliasN σ nm (.stackArr 64 m) res C (copyName D m) := by
      obtain ⟨j, a, hj, -, he, -⟩ := slotArrOf_some hslot
      have he' : regionAliasN σ nm (.stackArr 64 m) res C (copyName D m) = argName j := he
      rw [he']
      exact (RF.unr j (List.getElem?_eq_some_iff.mp hj).1).2
    have h2 := harr
    have hw : ∀ j (hj : j < m), read64 sa'.mem (cellAt (abiBase (abiReg σ) sa
        (regionAliasN σ nm (.stackArr 64 m) res C (copyName D m))) j)
          = (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr 64 m])
            (t := JasminTy.stackArr 64 m) .here v) ⟨j, hj⟩ := by
      cases hAR : isArrB R (renOf ps (regionAliasN σ nm (.stackArr 64 m) res C (copyName D m)))
        with
      | false =>
          obtain ⟨arr, harr', hw⟩ := hcells _ _ _ hslot hAR
          have hgo := (hA2 _ hmem hAR 64 m).trans (harrs _ hmem hN 64 m)
          rw [← hgo] at h2
          obtain rfl := Option.some.inj (harr'.symm.trans h2)
          exact hw
      | true =>
          obtain ⟨p, hpR, hpe⟩ := List.any_eq_true.mp hAR
          have hpe' : p.1
              = renOf ps (regionAliasN σ nm (.stackArr 64 m) res C (copyName D m)) := by
            simpa using hpe
          have hpl : p.2 = m := by
            rw [← (hlen p hpR).1, hpe', hunA]
            exact E.len _ _ _ hslot
          obtain ⟨pA, pn⟩ := p
          obtain rfl : pA = _ := hpe'
          obtain rfl : pn = m := hpl
          obtain ⟨arr, harr', hcl⟩ := hC2 _ hmem _ hpR rfl
          obtain rfl := Option.some.inj
            (harr'.symm.trans ((harrs _ hmem hN 64 _).trans h2))
          intro j hj
          have h4 := (hcl j hj).symm.trans
            (hcellR _ hpR j hj (houtC _ hmem _ hpR rfl j hj))
          have h5 := eq_of_heq (Sigma.mk.inj h4).2
          simp only [hunA] at h5
          exact h5.symm
    have hbase : abiBase (abiReg σ) sa
        (regionAliasN σ nm (.stackArr 64 m) res C (copyName D m)) = sa.regs RA := by
      have hA' : abiReg σ (regionAliasN σ nm (.stackArr 64 m) res C (copyName D m))
          = some RA := hA
      simp [abiBase, hA']
    have hw' : ∀ j (hj : j < m), read64 sa'.mem (cellAt (sa.regs RA) j)
        = (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr 64 m])
          (t := JasminTy.stackArr 64 m) .here v) ⟨j, hj⟩ :=
      fun j hj => by rw [← hbase]; exact hw j hj
    exact resultOf_words (σ := σ) (sa' := sa') (by rw [hσ, hk]) hw'
  · cases hres

/-- **A code on the decoded bytes through a reference behind the coalesced and renamed one,
    over the run of its virtual body.** The statement of `coRef_bytes_of_regionExp` at a code
    `code` with returned operands `res`, with the run of the virtual body `RegionVirtRun` in
    place of the exported code of `RegionExp`. -/
theorem coRef_bytes_run {σ : AbiLayout} {nm : String → String} {fn : String}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {body : Lcmd}
    {ps : List (String × String)} {R : Slots} {outs : List String} {B : List LinstrRM}
    {cp : Option (String × String × Nat)} (hcp : regionCopy σ nm t none code res = cp)
    (hcl : (regionCoCode σ nm t code res cp).all (fun i => clsB i && mulxFree i) = true)
    (hco : coCfgB (regionAliasN σ nm t res (regionCoCode σ nm t code res cp))
      (regionCoCode σ nm t code res cp)
      (liveArrCert (regionCoCode σ nm t code res cp) (regionCoObs t (regionOut cp res)))
      (regionCoObs t (regionOut cp res)) = true)
    (hfix : (liveArrCert (regionCoCode σ nm t code res cp)
      (regionCoObs t (regionOut cp res)) 0).all
      (fun x => regionAliasN σ nm t res (regionCoCode σ nm t code res cp) x == x) = true)
    (hren : renB σ nm [] (regionCoBodyC σ nm t code res cp) ps = true)
    (hobs : (regionCoObs t (regionOut cp res)).all (fun A =>
      (loopNames (regionCoBodyC σ nm t code res cp)).contains
        (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A)) = true)
    (hret : (regionRet σ nm t res).toList.all (fun q =>
      (loopNames (regionCoBodyC σ nm t code res cp)).contains q.2
        && renOf ps q.2 == q.2) = true)
    (hres : regionResultB σ nm body t ((regionOut cp res).map fun op =>
      .reg (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) (operandName op)))
        = true)
    (himg : renImageB σ nm ps R outs body B = true)
    (houtR : ∀ y ∈ (regionRet σ nm t res).toList.map Prod.snd, y ∈ outs)
    (houtC : ∀ A ∈ regionCoObs t (regionOut cp res), ∀ p ∈ R,
      p.1 = renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A) →
      ∀ j, j < p.2 → memName p.1 (8 * j) ∈ outs)
    (hB : ∀ (sa : AState), σ.Regions sa → ∀ (k : Nat) (s : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ movesOf ps
          ++ (regionCoBodyC σ nm t code res cp).map (renRM (renOf ps)))) k
        { prog := { base := entryV σ (frameE body sa) sa (unren ps), lfn := fn }, zf := false }
          = some s →
      ∃ (k' : Nat) (s' : LstateMF),
        lsemFuelMemF (singletonProgM fn B) k'
          { prog := { base := emptiedEntry σ ps R body sa, lfn := fn }, zf := false } = some s'
        ∧ (∀ A ∈ regionCoObs t (regionOut cp res),
          isArrB R (renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A))
            = false →
          ∀ w n, s'.prog.base.getArr
              (renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A)) w n
            = s.prog.base.getArr
              (renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A)) w n)
        ∧ (∀ A ∈ regionCoObs t (regionOut cp res), ∀ p ∈ R,
          p.1 = renOf ps (regionAliasN σ nm t res (regionCoCode σ nm t code res cp) A) →
          ∃ arr : Fin p.2 → BitVec 64, s.prog.base.getArr p.1 64 p.2 = some arr
            ∧ ∀ j (hj : j < p.2),
              s'.prog.base.reg.lvm (memName p.1 (8 * j)) = ⟨64, arr ⟨j, hj⟩⟩)
        ∧ ∀ y ∈ (regionRet σ nm t res).toList.map Prod.snd, isCellB R y = false →
          s'.prog.base.reg.lvm y = s.prog.base.reg.lvm y)
    (sa : AState) (hreg : σ.Regions sa) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hvr : RegionVirtRun σ nm fn t code res cp sa v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ RegionVirtCells σ nm ps R body B fn sa sa'
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  have RF := renB_spec hren
  have E := entryB_spec (renImageB_entryB himg) sa
  have hI := himg
  simp only [renImageB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hI
  have N := X86Backend.ImageAddrRouteW.cellNamesRB_spec (cellsFrameB_spec hI.1.2).1
  have hlen := hI.2
  rcases cp with _ | ⟨src, D, m⟩
  swap
  · exact coRef_bytes_copy_run hcp rfl hcl hco hfix hren hobs hres himg houtC hB sa hreg hvr
  simp only [regionOut] at hco hfix hobs hres houtC hB
  have hS := E.argSrc hreg.stackIn
  obtain ⟨k, s, hrun, hout⟩ := hvr _ E (unren ps) (fun j hj => (RF.unr j hj).1) hS
  obtain ⟨k1, s1, hrun1, harrs, hregs'⟩ := regionRef_run (C := regionCoCode σ nm t code res)
    E sa hS (fun i hi => (clsB_ctl_cond
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcl i hi)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcl i hi)).2).1) hco
    (fun x hx => by simpa using List.all_eq_true.mp hfix x hx) RF k s hrun
  obtain ⟨k', s', hrun', hA2, hC2, hR2⟩ := hB sa hreg k1 s1 hrun1
  obtain ⟨prog, sa', hd, hh, hcells, hcellR, hregs, hsp, hcs, hkeep, hA⟩ := renImage_bytes himg
    (fun j hj => (RF.unr j hj).2) sa hreg fn k' s' hrun'
  refine ⟨prog, sa', hd, hh, ?_, hsp, hcs, hkeep, ⟨k', s', hrun', hcells⟩, hA⟩
  cases t with
  | stackArr w m =>
      simp only [regionResultB] at hres
      split at hres
      · rename_i RA k' op' hσ hop'
        obtain ⟨op, hop, rfl⟩ := List.map_eq_singleton_iff.mp hop'
        have hmem : operandName op ∈ regionCoObs (.stackArr w m) res := by
          simp [regionCoObs, hop]
        have hN := List.all_eq_true.mp hobs _ hmem
        rw [List.contains_eq_mem, decide_eq_true_eq] at hN
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hk⟩, hA⟩, hslot⟩ := hres
        have hunA : unren ps (renOf ps
            (regionAliasN σ nm (.stackArr 64 m) res (regionCoCode σ nm (.stackArr 64 m) code res)
              (operandName op)))
              = regionAliasN σ nm (.stackArr 64 m) res
                (regionCoCode σ nm (.stackArr 64 m) code res) (operandName op) := by
          obtain ⟨j, a, hj, -, he, -⟩ := slotArrOf_some hslot
          have he' : regionAliasN σ nm (.stackArr 64 m) res
              (regionCoCode σ nm (.stackArr 64 m) code res) (operandName op) = argName j := he
          rw [he']
          exact (RF.unr j (List.getElem?_eq_some_iff.mp hj).1).2
        have h2 : s.prog.base.getArr (operandName op) 64 m
            = some (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr 64 m])
              (t := JasminTy.stackArr 64 m) .here v) := hout op hop
        have hw : ∀ j (hj : j < m), read64 sa'.mem (cellAt (abiBase (abiReg σ) sa
            (regionAliasN σ nm (.stackArr 64 m) res (regionCoCode σ nm (.stackArr 64 m) code res)
              (operandName op))) j)
              = (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr 64 m])
                (t := JasminTy.stackArr 64 m) .here v) ⟨j, hj⟩ := by
          cases hAR : isArrB R (renOf ps
              (regionAliasN σ nm (.stackArr 64 m) res
                (regionCoCode σ nm (.stackArr 64 m) code res) (operandName op))) with
          | false =>
              obtain ⟨arr, harr', hw⟩ := hcells _ _ _ hslot hAR
              have hgo := (hA2 _ hmem hAR 64 m).trans (harrs _ hmem hN 64 m)
              rw [← hgo] at h2
              obtain rfl := Option.some.inj (harr'.symm.trans h2)
              exact hw
          | true =>
              obtain ⟨p, hpR, hpe⟩ := List.any_eq_true.mp hAR
              have hpe' : p.1 = renOf ps (regionAliasN σ nm (.stackArr 64 m) res
                  (regionCoCode σ nm (.stackArr 64 m) code res) (operandName op)) := by
                simpa using hpe
              have hpl : p.2 = m := by
                rw [← (hlen p hpR).1, hpe', hunA]
                exact E.len _ _ _ hslot
              obtain ⟨pA, pn⟩ := p
              obtain rfl : pA = _ := hpe'
              obtain rfl : pn = m := hpl
              obtain ⟨arr, harr', hcl⟩ := hC2 _ hmem _ hpR rfl
              obtain rfl := Option.some.inj
                (harr'.symm.trans ((harrs _ hmem hN 64 _).trans h2))
              intro j hj
              have h4 := (hcl j hj).symm.trans
                (hcellR _ hpR j hj (houtC _ hmem _ hpR rfl j hj))
              have h5 := eq_of_heq (Sigma.mk.inj h4).2
              simp only [hunA] at h5
              exact h5.symm
        have hbase : abiBase (abiReg σ) sa
            (regionAliasN σ nm (.stackArr 64 m) res (regionCoCode σ nm (.stackArr 64 m) code res)
              (operandName op))
              = sa.regs RA := by
          have hA' : abiReg σ
              (regionAliasN σ nm (.stackArr 64 m) res
                (regionCoCode σ nm (.stackArr 64 m) code res) (operandName op))
                = some RA := hA
          simp [abiBase, hA']
        have hw' : ∀ j (hj : j < m), read64 sa'.mem (cellAt (sa.regs RA) j)
            = (Ctxt.Var.lookup (d := jasminDialect) (Γ := [JasminTy.stackArr 64 m])
              (t := JasminTy.stackArr 64 m) .here v) ⟨j, hj⟩ :=
          fun j hj => by rw [← hbase]; exact hw j hj
        exact resultOf_words (σ := σ) (sa' := sa') (by rw [hσ, hk]) hw'
      · cases hres
  | reg w =>
      simp only [regionResultB] at hres
      split at hres
      · rename_i RA op' hσ hop'
        obtain ⟨op, hop, -⟩ := List.map_eq_singleton_iff.mp hop'
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hgp⟩, hph⟩, hfr⟩ := hres
        have hret' : regionRet σ nm (JasminTy.reg 64) res
            = some (operandName op, nm RA) := by
          simp only [regionRet, hσ, hop]
        have hval := hout _ _ hret'
        rw [hret'] at hret houtR hR2
        simp only [Option.toList_some, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hret
        have hnc : isCellB R (nm RA) = false := by
          rw [X86Backend.ImageStraightCells.isCellB_eq]
          cases hc : cellIdx R (nm RA) with
          | none => rfl
          | some _ =>
              have := N.gp (nm RA) (by rw [hc]; rfl)
              rw [hgp] at this
              cases this
        have hR := hregs (nm RA) (houtR (nm RA) (by simp)) hgp hfr
        have hlv := hregs' (nm RA) hret.1
        rw [hret.2] at hlv
        have hlv2 := hR2 (nm RA) (by simp) hnc
        unfold LstateN.getW at hR hval
        rw [hlv2, hlv, hval, hph] at hR
        unfold AbiLayout.ResultOf
        rw [hσ]
        simp only [Haxc.ResultKind.read, ← Option.some.inj hR]
        rfl
      · cases hres
  | _ => simp [regionResultB] at hres

/-- **A code on the decoded bytes through the reference of the gate, over the run of its
    virtual body.** The statement of `regionCo_bytes_of_regionExp`, with the run of `B`
    behind the final state (`RegionVirtCells`) at the parts of the gate, at a code `code` with
    returned operands `res` that pass `regionCoB`, with the run of the virtual body
    `RegionVirtRun` at the array result copy `regionCopy` in place of the exported code of
    `RegionExp`. -/
theorem regionCo_bytes_run_virt {σ : AbiLayout} {nm : String → String} {fn : String}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (sa : AState) (hreg : σ.Regions sa) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hvr : RegionVirtRun σ nm fn t code res (regionCopy σ nm t none code res) sa v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ RegionVirtCells σ nm (regionCoParts σ nm body t code res cert).ps
          (regionCoParts σ nm body t code res cert).cells body
          (regionCoParts σ nm body t code res cert).ref fn sa sa'
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  rw [regionCoB_none] at hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hcl, hco⟩, hfix⟩,
    ⟨⟨⟨⟨⟨⟨⟨hren, hobs⟩, hret⟩, hres⟩, hmg⟩, hnop⟩, hsite⟩, hfold⟩, himg⟩ := hg
  have hcellsSub := regionCoParts_cells_sub σ nm body t code res cert none
  generalize hd : regionCoParts σ nm body t code res cert = d
    at hren hret hmg hnop hsite hfold himg hcellsSub ⊢
  have hnopE : d.nop = selfNop d.pre.length
      (liveAt (tabAt d.liveM) (d.pre ++ d.merged).length) (d.pre ++ d.merged) := by
    rw [← hd]; rfl
  have hfusedE : d.fused
      = if d.sites then d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length) else d.nop := by
    rw [← hd]; rfl
  have hrefE : d.ref = if d.cells.isEmpty then d.fused
      else d.pre ++ (cellFoldLR d.cells [] (d.fused.drop d.pre.length)).getD
        (d.fused.drop d.pre.length) := by
    rw [← hd]; rfl
  have hcellOuts : d.cellOuts = d.cells.flatMap fun p =>
      if d.obs.contains p.1 then X86Backend.ImageAddrRouteW.outCells p.1 p.2 else [] := by
    rw [← hd]; rfl
  have hobsE : d.obs = (regionCoObs t (regionOutN σ nm t code res)).map fun A =>
      renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A) := by
    rw [← hd]; rfl
  have hpre : d.pre = argBind σ nm ++ movesOf d.ps := by rw [← hd]; rfl
  have hren' : d.ren = (regionCoBody σ nm t code res).map (renRM (renOf d.ps)) := by
    rw [← hd]; rfl
  have hmerged : d.merged = d.ren.map (renRM (renOf d.tau)) := by rw [← hd]; rfl
  have houts : d.outs = (regionRet σ nm t res).toList.map Prod.snd := by rw [← hd]; rfl
  have harrs : ∀ A ∈ regionCoObs t (regionOutN σ nm t code res),
      renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A) ∈ d.arrs
        ∧ renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)
          ∈ d.arrsM := by
    intro A hA
    rw [← hd]
    exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨A, hA, rfl⟩),
      List.mem_append_right _ (List.mem_map.mpr ⟨A, hA, rfl⟩)⟩
  have hlop : ∀ i ∈ d.pre, IsLopn i := fun i hi => by
    rw [hpre] at hi
    exact (List.mem_append.mp hi).elim (movesOf_isLopn _ i) (movesOf_isLopn _ i)
  have hsplit : d.nop = d.pre ++ d.nop.drop d.pre.length := by
    conv_lhs => rw [← List.take_append_drop d.pre.length d.nop]
    rw [hnopE, selfNop_take, List.take_left']
    rfl
  refine coRef_bytes_run rfl hcl hco hfix hren hobs hret hres himg
    (fun y hy => List.mem_append_left _ (by rw [houts]; exact hy))
    (fun A hA p hp hpe j hj => List.mem_append_right _ (by
      rw [hcellOuts]
      refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
      have hin : d.obs.contains p.1 = true := by
        rw [List.contains_eq_mem, decide_eq_true_eq, hpe, hobsE]
        exact List.mem_map.mpr ⟨A, hA, rfl⟩
      rw [ite_eq_left hin]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
    (fun sa1 hreg1 k s h => ?_) sa hreg hvr
  rw [← hpre] at h
  replace h : lsemFuelMemF (singletonProgM fn (d.pre ++ d.ren)) k
      { prog := { base := entryV σ (frameE body sa1) sa1 (unren d.ps), lfn := fn },
        zf := false } = some s := by
    rw [hren']
    exact h
  have hrun : ∃ s' : LstateMF,
      lsemFuelMemF (singletonProgM fn (d.pre ++ d.merged)) k
        { prog := { base := (entryV σ (frameE body sa1) sa1 (unren d.ps)), lfn := fn },
          zf := false } = some s'
      ∧ (∀ a ∈ d.arrs, s'.prog.base.larr a = s.prog.base.larr a)
      ∧ ∀ y ∈ d.outs, s'.prog.base.reg.lvm y = s.prog.base.reg.lvm y := by
    simp only [regionMergeB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmg
    rcases hmg with hnil | ⟨hck, hout⟩
    · refine ⟨s, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      rw [hmerged, hnil, map_renRM_renOf_nil]
      exact h
    · obtain ⟨s', hs', hrg, har⟩ := regCo_run (fn := fn) hlop hck _ rfl false k s h
      rw [← hmerged] at hs'
      refine ⟨s', hs', har, fun y hy => ?_⟩
      have hy' := List.all_eq_true.mp hout y hy
      simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hy'
      have := hrg y hy'.1
      rwa [hy'.2] at this
  obtain ⟨s', hs', har, hrg⟩ := hrun
  simp only [regionNopB, Bool.and_eq_true] at hnop
  obtain ⟨hck, hout⟩ := hnop
  obtain ⟨s'', hs'', hrg2, har2⟩ := selfNop_run (fn := fn) hlop hck _ rfl false k s' hs'
  rw [← hnopE] at hs''
  have hA2 : ∀ A ∈ regionCoObs t (regionOutN σ nm t code res), ∀ w n,
      s''.prog.base.getArr
          (renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)) w n
        = s.prog.base.getArr
          (renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)) w n := by
    intro A hA w n
    unfold LstateM.getArr
    rw [har2 _ (harrs A hA).2, har _ (harrs A hA).1]
  have hY2 : ∀ y ∈ d.outs, s''.prog.base.reg.lvm y = s.prog.base.reg.lvm y := by
    intro y hy
    have hy' := List.all_eq_true.mp hout y hy
    rw [List.contains_eq_mem, decide_eq_true_eq] at hy'
    rw [hrg2 y hy', hrg y hy]
  have RF := renB_spec hren
  have E := entryB_spec (renImageB_entryB himg) sa1
  have hS1 := E.argSrc hreg1.stackIn
  have hF : ∃ (kF : Nat) (u : LstateMF),
      lsemFuelMemF (singletonProgM fn d.fused) kF
        { prog := { base := entryV σ (frameE body sa1) sa1 (unren d.ps), lfn := fn },
          zf := false } = some u
      ∧ (∀ A ∈ regionCoObs t (regionOutN σ nm t code res), ∀ w n,
        u.prog.base.getArr
            (renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)) w n
          = s.prog.base.getArr
            (renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)) w n)
      ∧ ∀ y ∈ d.outs, u.prog.base.reg.lvm y = s.prog.base.reg.lvm y := by
    rw [hfusedE]
    cases hS : d.sites with
    | false => exact ⟨k, s'', hs'', hA2, hY2⟩
    | true =>
        simp only [regionSitesB, hS, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsite
        obtain ⟨⟨hfuse, hk1⟩, hk2⟩ := hsite
        rw [hsplit] at hs''
        have habi := entryV_abiEntry (sa := sa1) (un := unren d.ps) E.argF E.argG
          fun j hj => (RF.unr j hj).1
        obtain ⟨k', u, -, hrun', hag, -, -⟩ := fuseMulHi_lsemFuelMemF_pre hfuse fn _ s'' rfl
          (fun x hx => by
            rcases List.mem_append.mp hx with hx | hx
            · exact e64_of_abiEntryM habi x hx
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
              exact congrArg (·.1) (entryV_srcOf (un := unren d.ps) hS1 ha)) k hs''
        refine ⟨k', u, hrun', fun A hA w n => ?_, fun y hy => ?_⟩
        · have hkept : KeptN
              (renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)) := by
            have hm : renOf d.ps (regionAliasN σ nm t res (regionCoCodeN σ nm t code res) A)
                ∈ d.obs := by
              rw [hobsE]
              exact List.mem_map.mpr ⟨A, hA, rfl⟩
            simpa [KeptN] using List.all_eq_true.mp hk1 _ hm
          rw [← hA2 A hA w n]
          unfold LstateM.getArr
          rw [hag.arr _ hkept]
        · rw [← hY2 y hy]
          exact hag.reg y (by simpa [KeptN] using List.all_eq_true.mp hk2 y hy)
  obtain ⟨kF, u, hu, hAF, hYF⟩ := hF
  by_cases hce : d.cells = []
  · rw [hrefE, hce]
    exact ⟨kF, u, hu, fun A hA _ w n => hAF A hA w n,
      fun A hA p hp => (List.not_mem_nil hp).elim, fun y hy _ => hYF y (houts ▸ hy)⟩
  · have hne : d.cells.isEmpty = false := by
      cases hc : d.cells with
      | nil => exact absurd hc hce
      | cons _ _ => rfl
    simp only [regionFoldB, hne, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hfold
    obtain ⟨hfS, hpsC⟩ := hfold
    obtain ⟨L2, hL2⟩ := Option.isSome_iff_exists.mp hfS
    have hrefC : d.ref = d.pre ++ L2 := by
      rw [hrefE, hne, hL2]
      rfl
    have hsplitF : d.fused = d.pre ++ d.fused.drop d.pre.length := by
      rw [hfusedE]
      cases d.sites with
      | true =>
          change d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length)
            = d.pre ++ (d.pre ++ fuseMulHiRM (d.nop.drop d.pre.length)).drop d.pre.length
          rw [List.drop_left']
          rfl
      | false => exact hsplit
    have hI := himg
    simp only [renImageB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hI
    have N := X86Backend.ImageAddrRouteW.cellNamesRB_spec (cellsFrameB_spec hI.1.2).1
    have hXL := X86Backend.CellFoldLReg.ctlOK_of_cellFoldLR _ _ _ hL2
    rw [hsplitF] at hu
    obtain ⟨b1, z1, tX, hb1run, hXrun, rfl⟩ :=
      X86Backend.ImageAddrRouteW.strip_prefix fn _ _ hlop hXL.1 _ false rfl kF u hu
    obtain ⟨b1C, hb1C, hC1⟩ := X86Backend.ImageAddrRouteW.subCells_prefix (nm := nm)
      (seeds := []) hcellsSub E hS1 N (fun j hj => (RF.unr j hj).2) rfl hpsC
      (by rw [List.append_nil, ← hpre]; exact hb1run)
    rw [List.append_nil, ← hpre] at hb1C
    have hCF : X86Backend.CellFoldL.CellRelF d.cells []
        { prog := { base := b1.setLpc 0, lfn := fn }, zf := z1 }
        { prog := { base := b1C.setLpc 0, lfn := fn }, zf := z1 } :=
      ⟨X86Backend.CellFoldL.cellRel_setLpc hC1 0, rfl, rfl⟩
    obtain ⟨t2, ht2, hCt⟩ := X86Backend.CellFoldLReg.lsemFuelMemF_cellFoldLR N.slots N.dist hL2
      fn kF (s := { prog := { base := b1.setLpc 0, lfn := fn }, zf := z1 })
      (s' := { prog := { base := b1C.setLpc 0, lfn := fn }, zf := z1 }) hCF hXrun
    obtain ⟨t2', ht2', hSh⟩ := lsemFuelMemF_prepend fn d.pre L2 hlop hXL.2
      (emptiedEntry σ d.ps d.cells body sa1) b1C false z1 rfl hb1C kF t2 ht2
    have hlv2 : ∀ x, t2'.prog.base.reg.lvm x = t2.prog.base.reg.lvm x := fun x => by
      rw [hSh.base]
      rfl
    have hla2 : ∀ x, t2'.prog.base.larr x = t2.prog.base.larr x := fun x => by
      rw [hSh.base]
      rfl
    rw [hrefC]
    refine ⟨_, t2', ht2', fun A hA hnA w n => ?_, fun A hA p hp hpe => ?_,
      fun y hy hny => ?_⟩
    · rw [← hAF A hA w n]
      unfold LstateM.getArr
      rw [hla2, hCt.base.arr _ hnA]
      rfl
    · obtain ⟨arr, ha, hcl⟩ := hCt.base.cells p hp
      refine ⟨arr, ?_, fun j hj => by rw [hlv2]; exact hcl j hj⟩
      have h1 := hAF A hA 64 p.2
      rw [← hpe] at h1
      rw [← h1]
      exact ha
    · rw [hlv2, hCt.base.reg y hny, ← hYF y (houts ▸ hy)]
      rfl

/-- **A code on the decoded bytes through the reference of the gate, over the run of its
    virtual body**: `regionCo_bytes_run_virt` without the virtual run behind the final
    state. -/
theorem regionCo_bytes_run {σ : AbiLayout} {nm : String → String} {fn : String}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t code res cert = true)
    (sa : AState) (hreg : σ.Regions sa) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hvr : RegionVirtRun σ nm fn t code res (regionCopy σ nm t none code res) sa v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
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
    regionCo_bytes_run_virt (fn := fn) hg sa hreg hvr
  exact ⟨prog, sa', hd, hh, hR, hsp, hcs, hkeep, hA⟩

/-! ## 3. The byte theorems of an exported code as corollaries -/

/-- **The byte reference of the gate at an array result copy.** Let `p` be region-exportable
    with an exported code `r` of `RegionExp fn p (regionWebsEx σ nm) r`, and let its code and
    returned operands, with the array result copy `cp = some (src, D, m)` of `regionCopy`,
    pass the conjuncts of `regionCoB` at pairs `ps`, the virtual body `B` pass `renImageB`
    against `body`, and every halting run of the renamed reference be matched by a halting
    run of `B` (`hB`). From every entry state `sa` satisfying `σ.Regions`, at every valuation
    `V` that `σ` reads off `sa` at which `p` denotes `v`, the decoded bytes of `body` halt on
    the machine in a state from which `σ` reads back the source value of the result, with the
    stack register, the memory and the run of the address machine of `renImage_bytes` and the
    run of `B` behind the final state (`RegionVirtCells`): `coRef_bytes_copy_run` at the run
    `regionVirtRun_of_regionExp`. -/
theorem coRef_bytes_copy_of_regionExp {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp fn p (regionWebsEx σ nm) r) {body : Lcmd}
    {ps : List (String × String)} {R : Slots} {outs : List String} {B : List LinstrRM}
    {cp : Option (String × String × Nat)} (hcp : regionCopy σ nm t none r.code r.res = cp)
    {src D : String} {m : Nat} (hcs : cp = some (src, D, m))
    (hcl : (regionCoCode σ nm t r.code r.res cp).all (fun i => clsB i && mulxFree i) = true)
    (hco : coCfgB (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp))
      (regionCoCode σ nm t r.code r.res cp)
      (liveArrCert (regionCoCode σ nm t r.code r.res cp) (regionCoObs t (regionOut cp r.res)))
      (regionCoObs t (regionOut cp r.res)) = true)
    (hfix : (liveArrCert (regionCoCode σ nm t r.code r.res cp)
      (regionCoObs t (regionOut cp r.res)) 0).all
      (fun x => regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) x == x) = true)
    (hren : renB σ nm [] (regionCoBodyC σ nm t r.code r.res cp) ps = true)
    (hobs : (regionCoObs t (regionOut cp r.res)).all (fun A =>
      (loopNames (regionCoBodyC σ nm t r.code r.res cp)).contains
        (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) = true)
    (hres : regionResultB σ nm body t ((regionOut cp r.res).map fun op =>
      .reg (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp)
        (operandName op))) = true)
    (himg : renImageB σ nm ps R outs body B = true)
    (houtC : ∀ A ∈ regionCoObs t (regionOut cp r.res), ∀ p ∈ R,
      p.1 = renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A) →
      ∀ j, j < p.2 → memName p.1 (8 * j) ∈ outs)
    (hB : ∀ (sa : AState), σ.Regions sa → ∀ (k : Nat) (s : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ movesOf ps
          ++ (regionCoBodyC σ nm t r.code r.res cp).map (renRM (renOf ps)))) k
        { prog := { base := entryV σ (frameE body sa) sa (unren ps), lfn := fn }, zf := false }
          = some s →
      ∃ (k' : Nat) (s' : LstateMF),
        lsemFuelMemF (singletonProgM fn B) k'
          { prog := { base := emptiedEntry σ ps R body sa, lfn := fn }, zf := false } = some s'
        ∧ (∀ A ∈ regionCoObs t (regionOut cp r.res),
          isArrB R (renOf ps
            (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) = false →
          ∀ w n, s'.prog.base.getArr
              (renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) w n
            = s.prog.base.getArr
              (renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) w n)
        ∧ (∀ A ∈ regionCoObs t (regionOut cp r.res), ∀ p ∈ R,
          p.1 = renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A) →
          ∃ arr : Fin p.2 → BitVec 64, s.prog.base.getArr p.1 64 p.2 = some arr
            ∧ ∀ j (hj : j < p.2),
              s'.prog.base.reg.lvm (memName p.1 (8 * j)) = ⟨64, arr ⟨j, hj⟩⟩)
        ∧ ∀ y ∈ (regionRet σ nm t r.res).toList.map Prod.snd, isCellB R y = false →
          s'.prog.base.reg.lvm y = s.prog.base.reg.lvm y)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ RegionVirtCells σ nm ps R body B fn sa sa'
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false :=
  coRef_bytes_copy_run hcp hcs hcl hco hfix hren hobs hres himg houtC hB sa hreg
    (regionVirtRun_of_regionExp hp hr hcp sa V hV fuel hv)

/-- **The byte reference of the gate.** Under the hypotheses of
    `coRef_bytes_copy_of_regionExp` without the array result copy, where `outs` holds the
    target of the result copy (`houtR`) and the target is a loop name of the reference that
    the renaming fixes (`hret`), the decoded bytes of `body` halt on the machine with the
    source value of the result read back, with the facts of `renImage_bytes` and the run of
    `B` behind the final state (`RegionVirtCells`): `coRef_bytes_run` at the run
    `regionVirtRun_of_regionExp`. -/
theorem coRef_bytes_of_regionExp {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp fn p (regionWebsEx σ nm) r) {body : Lcmd}
    {ps : List (String × String)} {R : Slots} {outs : List String} {B : List LinstrRM}
    {cp : Option (String × String × Nat)} (hcp : regionCopy σ nm t none r.code r.res = cp)
    (hcl : (regionCoCode σ nm t r.code r.res cp).all (fun i => clsB i && mulxFree i) = true)
    (hco : coCfgB (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp))
      (regionCoCode σ nm t r.code r.res cp)
      (liveArrCert (regionCoCode σ nm t r.code r.res cp) (regionCoObs t (regionOut cp r.res)))
      (regionCoObs t (regionOut cp r.res)) = true)
    (hfix : (liveArrCert (regionCoCode σ nm t r.code r.res cp)
      (regionCoObs t (regionOut cp r.res)) 0).all
      (fun x => regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) x == x) = true)
    (hren : renB σ nm [] (regionCoBodyC σ nm t r.code r.res cp) ps = true)
    (hobs : (regionCoObs t (regionOut cp r.res)).all (fun A =>
      (loopNames (regionCoBodyC σ nm t r.code r.res cp)).contains
        (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) = true)
    (hret : (regionRet σ nm t r.res).toList.all (fun q =>
      (loopNames (regionCoBodyC σ nm t r.code r.res cp)).contains q.2
        && renOf ps q.2 == q.2) = true)
    (hres : regionResultB σ nm body t ((regionOut cp r.res).map fun op =>
      .reg (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp)
        (operandName op))) = true)
    (himg : renImageB σ nm ps R outs body B = true)
    (houtR : ∀ y ∈ (regionRet σ nm t r.res).toList.map Prod.snd, y ∈ outs)
    (houtC : ∀ A ∈ regionCoObs t (regionOut cp r.res), ∀ p ∈ R,
      p.1 = renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A) →
      ∀ j, j < p.2 → memName p.1 (8 * j) ∈ outs)
    (hB : ∀ (sa : AState), σ.Regions sa → ∀ (k : Nat) (s : LstateMF),
      lsemFuelMemF (singletonProgM fn (argBind σ nm ++ movesOf ps
          ++ (regionCoBodyC σ nm t r.code r.res cp).map (renRM (renOf ps)))) k
        { prog := { base := entryV σ (frameE body sa) sa (unren ps), lfn := fn }, zf := false }
          = some s →
      ∃ (k' : Nat) (s' : LstateMF),
        lsemFuelMemF (singletonProgM fn B) k'
          { prog := { base := emptiedEntry σ ps R body sa, lfn := fn }, zf := false } = some s'
        ∧ (∀ A ∈ regionCoObs t (regionOut cp r.res),
          isArrB R (renOf ps
            (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) = false →
          ∀ w n, s'.prog.base.getArr
              (renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) w n
            = s.prog.base.getArr
              (renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A)) w n)
        ∧ (∀ A ∈ regionCoObs t (regionOut cp r.res), ∀ p ∈ R,
          p.1 = renOf ps (regionAliasN σ nm t r.res (regionCoCode σ nm t r.code r.res cp) A) →
          ∃ arr : Fin p.2 → BitVec 64, s.prog.base.getArr p.1 64 p.2 = some arr
            ∧ ∀ j (hj : j < p.2),
              s'.prog.base.reg.lvm (memName p.1 (8 * j)) = ⟨64, arr ⟨j, hj⟩⟩)
        ∧ ∀ y ∈ (regionRet σ nm t r.res).toList.map Prod.snd, isCellB R y = false →
          s'.prog.base.reg.lvm y = s.prog.base.reg.lvm y)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ RegionVirtCells σ nm ps R body B fn sa sa'
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false :=
  coRef_bytes_run hcp hcl hco hfix hren hobs hret hres himg houtR houtC hB sa hreg
    (regionVirtRun_of_regionExp hp hr hcp sa V hV fuel hv)

/-- **A region export on the decoded bytes through the reference of the gate.** Let `p` be
    region-exportable with an exported code `r` of `RegionExp fn p (regionWebsEx σ nm) r`,
    and let a printed body `body` pass the gate `regionCoB` at the code and returned operands
    of `r` and a certificate `cert`. From every entry state `sa` satisfying `σ.Regions`, at
    every valuation `V` that `σ` reads off `sa` at which `p` denotes `v`, the decoded bytes of
    `body` halt on the machine in a state from which `σ` reads back the source value of the
    result, with the stack register, the callee-saved registers, the memory outside the frame
    and the pointer regions, and a safe run of the address machine on `body`:
    `regionCo_bytes_run` at the run `regionVirtRun_of_regionExp`. -/
theorem regionCo_bytes_of_regionExp {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r : Exported}
    (hr : RegionExp fn p (regionWebsEx σ nm) r) {body : Lcmd}
    {cert : List (String × String)} (hg : regionCoB σ nm body t r.code r.res cert = true)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denote fuel V = some v) :
    ∃ prog sa', decodeLprog (encodeLfundefBytes body) = some prog
      ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v))
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x ∈ X86Backend.DecodedCT.calleeSaved, sa'.regs x = sa.regs x)
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false :=
  regionCo_bytes_run hg sa hreg (regionVirtRun_of_regionExp hp hr rfl sa V hV fuel hv)

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionCoRefRun
