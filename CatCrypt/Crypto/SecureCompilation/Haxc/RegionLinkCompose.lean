/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionKernel
public import CatCrypt.Crypto.SecureCompilation.X86Backend.CallTableCongr
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnCallee
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCodeCo
public import CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck
import Mathlib.Tactic.Linter.Style

@[expose] public section

set_option autoImplicit false

/-!
# The checks of a calling body at the table of the linked functions

The checks `calleeBodyB` of a calling body read the procedure table of the callee
`CalleeData.tab`, which holds the one symbol of the callee with a summary that refuses
every argument list. The checks read the table only through which symbols it holds and at
which arity (`CallTableCongr`), so a body that passes them at this table passes them at
every table that gives the symbol of the callee a summary of the same arity, and the image
run of the calling body (`calleeBody_imgRun`) holds at such a table. A region-compiled
kernel packaged as `LinkedFn.ofRegion` whose layout passes the arguments and the result in
general-purpose registers is a word callee of the image call step
(`ImageAddrCall.WordCallee`), with the specification of its code at the word interface.

## Main results

* `calleeCutB_congr`, `calleeCutB_of_domEq`: the cut checks `calleeCutB` are equal at
  tables that agree on the body, so they transfer to every such table.
* `calleeTab_domEq`: a body whose calls are calls of the symbol of a callee has agreeing
  tables when the tables agree on that symbol.
* `shadowAt_img_of_calleeSegB`: a shadow instruction at a site of `ref` is one of the image
  under the checks of the segments.
* `calleeBody_imgRun_at`: `calleeBody_imgRun` at every table that gives the symbol of the
  callee a summary of its arity; `calleeBody_imgRun_wordSummary` at the summary
  `LinkedFnCallee.wordSummary` of a linked function.
* `wordLayout_ofRegion`: `LinkedFnCallee.WordLayout` of `LinkedFn.ofRegion` from its region
  layout.
* `regionCallee_word`, `regionCallee_wordSpec`: a region-compiled linked function with a
  word layout is a `WordCallee` at `LinkedFnCallee.wordSig`, and its code meets that
  interface; these are the callee hypotheses of `ImageAddrCall.call_reestablishes_word`.
* `outLayout_ofRegion`, `regionCallee_out`: the out layout `LinkedFnCallee.OutLayout` of a
  region-compiled linked function from its region layout, and its code meets the out
  interface `LinkedFnCallee.outSig`; these are the callee hypotheses of
  `ImageAddrCallOutChain.haltsC_of_linkedChecks_out`.
* `regionCallee_wordSpec_of_compile`, `regionCallee_out_of_compile`: the same at a result of
  `compileRegion` over a context of 64-bit words.
* `commonCalls?_append`, `commonCalls?_movesOf`: the rewriting onto common names of a
  concatenation and of copies.
* `fnStable_withProcs`: the steps of `x86Isa.withProcs T` stay in the function.
* `regionVirt_run_procs`: the run of the webbed exported code and the register copy at
  `x86Isa.withProcs T` for a table that agrees with the call environment.
* `regionFreshB_of_commonFreshT`, `regionFreshB_of_regionCoB`: the common-name check
  `regionFreshB` from the check of the exported code with the result move, and from the
  check of `regionCoB`.
* `run_onCommonNamesT_ret`, `regionCommon_run`: the run on the common names of a table of
  a body followed by a register copy, and of the exported code with the result move.
* `regionCo_bytes_callee`: for a calling body accepted by `regionCoB` at a callee, a
  halting run of the reference at the table, the image entry facts and the read-back of the
  result: `regionCo_bytes_tabWebs` at the table of the callee.
* `shadowCall?_callImg`, `callSymsB_callImg`, `calleeTab_domEqT`, `calleeBody_imgRun_tab`:
  the shadow instructions of the image of a calling body are the calls of its sites, and the
  image run at a table of callees.
* `commonCallsT?_append`, `commonCallsT?_movesOf`, `regionCo_bytes_tabWebs`: the rewriting onto
  the common names of a table, and the reference of a calling body at a table of callees.
* `regionVirt_run_procs_of_entry`, `regionCommon_run_of_entry`: the runs of the webbed code and
  of the code on the common names from any ABI entry state.
* `lsemFuelMemF_frameCode_isa`, `regionCoCode_map_renRM`, `commonCallsT?_map_renRM`,
  `regionCommon_run_frame`, `regionCommon_run_framed`: the transfer of the run on the common
  names along a renaming.
* `regionCo_bytes_tab`: the reference run at the export the gate checks, `regionGateExp` of the
  webs at a table.
-/

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (ProcTable ProcSummary)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CallTableCongr
open CatCrypt.Crypto.SecureCompilation.X86Backend.IdxInvCheck (boundFacts)

/-! ## 1. The cut checks at agreeing tables -/

/-- **The cut checks are equal at tables that agree on the body.** -/
theorem calleeCutB_congr {T T' : ProcTable} {fin : LLabel} {B : List LinstrRM}
    (h : ProcTable.DomEq T T' B) : calleeCutB T fin B = calleeCutB T' fin B := by
  simp only [calleeCutB, cutOkB_congr h, sites_congr h]
  congr 1
  exact List.all_congr rfl fun e => List.all_congr rfl fun x =>
    isCutRevB_congr h (domEq_cutAt h e x) x _

/-- **The cut checks transfer to an agreeing table.** If `B` passes `calleeCutB` at the
    table `T` and the table `T'` agrees with `T` on `B`, then `B` passes the cut checks at
    `T'`. -/
theorem calleeCutB_of_domEq {T T' : ProcTable} {fin : LLabel} {B : List LinstrRM}
    (h : calleeCutB T fin B = true) (hD : ProcTable.DomEq T T' B) :
    calleeCutB T' fin B = true :=
  (calleeCutB_congr hD).symm.trans h

/-! ## 2. Tables that agree on the symbol of the callee -/

/-- **The table of a callee agrees with every table that gives its symbol a summary of its
    arity**, on a body whose calls are calls of that symbol. -/
theorem calleeTab_domEq {c : CalleeData} {T : ProcTable} {pr : ProcSummary}
    (hT : T c.name = some pr) (ha : pr.arity = c.args.length) {B : List LinstrRM}
    (h : X86Backend.CalleeSegCheck.callSymsB (· == c.name) B = true) :
    ProcTable.DomEq c.tab T B :=
  domEq_of_symsB h fun f hf => by
    obtain rfl := beq_iff_eq.mp hf
    simp [CalleeData.tab, hT, ha]

/-- **A shadow instruction at a site of `ref` is a shadow instruction of the image.** If
    the checks of the segments `calleeSegB T₀` accept `ref` and `img`, every shadow
    instruction of `ref` at a position `p` whose symbol has a summary in `T₀` is the shadow
    instruction of `img` at some position. -/
theorem shadowAt_img_of_calleeSegB {T₀ : ProcTable} {arr : String → Nat → Bool} {fn : String}
    {fin : LLabel} {ins : Option Nat → List String} {outs : List String} {ref img : List LinstrRM}
    (h : X86Backend.CalleeSegCheck.calleeSegB T₀ arr fn fin ins outs ref img = true) {p : Nat}
    {x : String × String × List LOperand}
    (hp : X86Backend.CalleeSegCheck.shadowAt ref p = some x) (hx : (T₀ x.2.1).isSome) :
    ∃ q, X86Backend.CalleeSegCheck.shadowAt img q = some x := by
  simp only [X86Backend.CalleeSegCheck.calleeSegB, Bool.and_eq_true, beq_iff_eq] at h
  have hmem : p ∈ LprogCallCut.sites T₀ ref := by
    simp only [LprogCallCut.sites, List.mem_filter, List.mem_range]
    cases hr : ref[p]? with
    | none => simp [X86Backend.CalleeSegCheck.shadowAt, hr] at hp
    | some i =>
      simp only [X86Backend.CalleeSegCheck.shadowAt, hr, Option.bind_some] at hp
      refine ⟨(List.getElem?_eq_some_iff.mp hr).1, ?_⟩
      simp [LprogCallCut.isProcB, LprogIsa.procCall?, hp, hx]
  have hin : some x ∈ (LprogCallCut.sites T₀ img).map
      (X86Backend.CalleeSegCheck.shadowAt img) := by
    rw [← h.1.1]
    exact hp ▸ List.mem_map_of_mem hmem
  obtain ⟨q, -, hq⟩ := List.mem_map.mp hin
  exact ⟨q, hq⟩

/-- **The image run of a calling body at a table of the callee's arity.** If the printed
    body `body` passes the checks `calleeBodyB` against the reference `ref` at the function
    name `fn`, and the table `T` gives the symbol of `c` a summary `pr` of the arity of `c`
    that has no word-array result or at whose call sites `calleeSiteAt` the destination is
    among the operands, and an array argument at every array position of `c`,
    every halting run of `x86Isa.withProcs T` on `ref`, from a state of `fn` at pc `0` whose
    registers satisfy the entry facts `boundFacts σ nm`, is matched by a halting run of
    `CheckedIsaCall.x86IsaK.withProcs T` on the image `ImageAddrCall.callImg` of `body` at
    those call sites from
    the same state, the end states agreeing on the registers `outs`, the arrays and the word
    memory. -/
theorem calleeBody_imgRun_at {σ : AbiLayout} {nm : String → String} {c : CalleeData}
    {sl : String → Option (String × Nat)} {outs : List String} {body : Lcmd}
    {ref : List LinstrRM} {fn : String} (h : calleeBodyB σ nm c sl outs body ref fn = true)
    {T : ProcTable} {pr : ProcSummary} (hT : T c.name = some pr)
    (ha : pr.arity = c.args.length) (harr : ∀ i, c.arrArgs i ≠ none → pr.arrArgs i ≠ none)
    (s t : LstateMF) (hfn : s.prog.lfn = fn) (hpc : s.prog.base.reg.lpc = 0)
    (hent : ∀ f ∈ boundFacts σ nm, f.holds s.prog.base.reg.lvm s.prog.base.larr) (fuel : Nat)
    (hrun : (X86Backend.X86Isa.x86Isa.withProcs T).lsemFuelMemF (singletonProgM fn ref)
      fuel s = some t)
    (hres : pr.RetWord ∨
      ∀ q, (calleeSiteAt c sl body q).1 ∈ (calleeSiteAt c sl body q).2 := by
      exact Or.inl rfl) :
    ∃ fuel' t', (X86Backend.CheckedIsaCall.x86IsaK.withProcs T).lsemFuelMemF
        (singletonProgM fn
          (X86Backend.ImageAddrCall.callImg sl (calleeSiteAt c sl body) body))
        fuel' s = some t'
      ∧ X86Backend.OwnedLprogTV.Obs outs t t' := by
  have hok := calleeBodyB_spec.mp h
  have hsi : X86Backend.CalleeSegCheck.callSymsB (· == c.name)
      (X86Backend.ImageAddrCall.callImg sl (calleeSiteAt c sl body) body) = true := by
    simp only [X86Backend.CalleeSegCheck.callSymsB, List.all_eq_true]
    intro i hi
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.mp hi
    have hm := List.all_eq_true.mp hok.shapeImg p
      (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hp).1)
    rw [hp, Option.all_some] at hm
    cases hs : LprogIsa.shadowCall? i.fst with
    | none => rfl
    | some q =>
      rw [hs] at hm
      obtain rfl := of_decide_eq_true hm
      simp
  have hDr := calleeTab_domEq hT ha hok.symsRef
  have hDi := calleeTab_domEq hT ha hsi
  have hres' : ∀ (p : Nat) (d f : String) (xs : List String) (pr' : ProcSummary),
      X86Backend.CalleeSegCheck.shadowAt ref p = some (d, f, xs.map LOperand.reg) →
      T f = some pr' → pr'.RetWord ∨ d ∈ xs := by
    intro p d f xs pr' hp hf
    have hfc : f = c.name := by
      unfold X86Backend.CalleeSegCheck.shadowAt at hp
      cases hr : ref[p]? with
      | none => simp [hr] at hp
      | some i =>
        simp only [hr, Option.bind_some] at hp
        have hm := List.all_eq_true.mp hok.symsRef i (List.mem_of_getElem? hr)
        simpa [hp] using hm
    subst hfc
    rw [hT] at hf
    cases hf
    refine hres.imp id fun hall => ?_
    obtain ⟨q, hq⟩ := shadowAt_img_of_calleeSegB hok.seg hp (by simp [CalleeData.tab])
    unfold X86Backend.CalleeSegCheck.shadowAt at hq
    cases hr : (X86Backend.ImageAddrCall.callImg sl (calleeSiteAt c sl body) body)[q]? with
    | none => simp [hr] at hq
    | some i =>
      simp only [hr, Option.bind_some] at hq
      have hm := List.all_eq_true.mp hok.shapeImg q
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hr).1)
      rw [hr, Option.all_some] at hm
      simp only [hq, decide_eq_true_eq, Prod.mk.injEq] at hm
      obtain ⟨rfl, -, hxs⟩ := hm
      rw [List.map_injective_iff.mpr (fun _ _ h => LOperand.reg.inj h) hxs]
      exact hall q
  have harr' : ∀ f pr', T f = some pr' → ∀ i, (CalleeTab.one c).arrPos f i = true →
      pr'.arrArgs i ≠ none := by
    intro f pr' hf i hi
    simp only [CalleeTab.arrPos, CalleeTab.lookup_one] at hi
    grind
  exact calleeSegB_soundK_of_domEq hok.seg hDr hDi
    (calleeCutB_soundK (calleeCutB_of_domEq hok.cutRef hDr)
      (calleeCutB_of_domEq hok.cutImg hDi) outs fn)
    s t hfn hpc fuel (refRun_checked_of_domEq hok.idx hDr fn s t hfn hpc hent fuel hrun) hres'
    harr'

/-- **The image run of a calling body at the word summary of a linked function.**
    `calleeBody_imgRun_at` at a table that gives the symbol of `c` the summary
    `LinkedFnCallee.wordSummary l` of a linked function `l` with as many parameters as `c`
    has arguments, for a callee `c` without array arguments. -/
theorem calleeBody_imgRun_wordSummary {σ : AbiLayout} {nm : String → String}
    {c : CalleeData} {sl : String → Option (String × Nat)} {outs : List String}
    {body : Lcmd} {ref : List LinstrRM} {fn : String}
    (h : calleeBodyB σ nm c sl outs body ref fn = true) {l : CatCrypt.Crypto.Hax.LinkedFn}
    (hl : l.params.length = c.args.length) (haa : c.arrArgs = fun _ => none) {T : ProcTable}
    (hT : T c.name = some (X86Backend.LinkedFnCallee.wordSummary l))
    (s t : LstateMF) (hfn : s.prog.lfn = fn) (hpc : s.prog.base.reg.lpc = 0)
    (hent : ∀ f ∈ boundFacts σ nm, f.holds s.prog.base.reg.lvm s.prog.base.larr) (fuel : Nat)
    (hrun : (X86Backend.X86Isa.x86Isa.withProcs T).lsemFuelMemF (singletonProgM fn ref)
      fuel s = some t) :
    ∃ fuel' t', (X86Backend.CheckedIsaCall.x86IsaK.withProcs T).lsemFuelMemF
        (singletonProgM fn
          (X86Backend.ImageAddrCall.callImg sl (calleeSiteAt c sl body) body))
        fuel' s = some t'
      ∧ X86Backend.OwnedLprogTV.Obs outs t t' :=
  calleeBody_imgRun_at h hT hl (fun i hi => absurd (congrFun haa i) hi) s t hfn hpc hent fuel
    hrun

/-! ## 2b. The image run at a table of callees -/

/-- **A shadow instruction of the image of a calling body is the call of its site.** Under
    `ImageAddrCall.callSitesB`, a shadow instruction `x` of the image `callImg sl site body` at
    the position `q` sits at a call of the symbol `x.2.1` in `body`, and its destination and
    operands are those of `site q`. -/
theorem shadowCall?_callImg {sl : String → Option (String × Nat)} {body : Lcmd}
    (site : Nat → String × List String)
    (hcs : X86Backend.ImageAddrCall.callSitesB sl body = true) {q : Nat} {i : LinstrRM}
    (hi : (X86Backend.ImageAddrCall.callImg sl site body)[q]? = some i)
    {x : String × String × List LOperand} (hx : LprogIsa.shadowCall? i.fst = some x) :
    (∃ bi ra l, body[q]? = some bi ∧ bi.li_i = .Lcall ra (x.2.1, l))
      ∧ x = ((site q).1, x.2.1, (site q).2.map LOperand.reg) := by
  have hq : q < body.length - 1 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    rwa [X86Backend.ImageAddrCall.callImg_length] at this
  obtain ⟨bi, hb⟩ : ∃ bi, body[q]? = some bi := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  cases hc : X86Backend.ImageAddrCall.isCallB bi.li_i with
  | false =>
      rw [X86Backend.ImageAddrCall.callImg_getElem?_imgInstr sl site hb hq hc] at hi
      obtain rfl := Option.some.inj hi
      rw [X86Backend.ImageAddrCall.callSitesB_other hcs hb hq
        (fun ra t e => by simp [e, X86Backend.ImageAddrCall.isCallB] at hc)] at hx
      cases hx
  | true =>
      obtain ⟨ra, g, l, e⟩ := X86Backend.ImageAddrCall.exists_lcall_of_isCallB hc
      obtain rfl := X86Backend.ImageAddrCall.callSitesB_call hcs hb hq e
      rw [X86Backend.ImageAddrCall.callImg_getElem?_call sl site hb (by omega) e] at hi
      obtain rfl := Option.some.inj hi
      rw [LprogIsa.shadowCall?_callShadow] at hx
      obtain rfl := Option.some.inj hx
      exact ⟨⟨bi, none, l, hb, e⟩, rfl⟩

/-- **The shadow instructions of the image call the symbols of the calls of the body**: under
    `ImageAddrCall.callSitesB`, when every call of `body` names a symbol accepted by `ok`, so
    does every shadow instruction of the image. -/
theorem callSymsB_callImg {sl : String → Option (String × Nat)} {body : Lcmd}
    (site : Nat → String × List String) {ok : String → Bool}
    (hcs : X86Backend.ImageAddrCall.callSitesB sl body = true)
    (hsym : X86Backend.ImageAddrCall.bodyCallSymsB ok body = true) :
    X86Backend.CalleeSegCheck.callSymsB ok
      (X86Backend.ImageAddrCall.callImg sl site body) = true := by
  simp only [X86Backend.CalleeSegCheck.callSymsB, List.all_eq_true]
  intro i hi
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hi
  cases hs : LprogIsa.shadowCall? i.fst with
  | none => rfl
  | some x =>
      obtain ⟨⟨bi, ra, l, hb, hbi⟩, -⟩ := shadowCall?_callImg site hcs hq hs
      have hlt : q < body.length - 1 := by
        have := (List.getElem?_eq_some_iff.mp hq).1
        rwa [X86Backend.ImageAddrCall.callImg_length] at this
      rw [Option.all_some]
      exact X86Backend.ImageAddrCall.bodyCallSymsB_spec hsym hb hlt hbi

/-- **The table of procedures of a table of callees agrees with every table that gives each
    of its symbols a summary of the arity of its function**, on a body whose calls are calls
    of symbols of the table. -/
theorem calleeTab_domEqT {T : CalleeTab} {PT : ProcTable}
    (hT : ∀ f c, T.lookup f = some c → ∃ pr, PT f = some pr ∧ pr.arity = c.args.length)
    {B : List LinstrRM}
    (h : X86Backend.CalleeSegCheck.callSymsB (fun g => T.names.contains g) B = true) :
    ProcTable.DomEq T.tab PT B :=
  domEq_of_symsB h fun f hf => by
    have hs : (T.lookup f).isSome = true := by
      have h1 := congrFun T.lookup_isSome f
      rw [h1]
      exact hf
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨pr, hpr, ha⟩ := hT f c hc
    simp [CalleeTab.tab, hc, hpr, ha]

/-- **The image run of a calling body at a table of callees.** If the printed body `body`
    passes the checks `calleeBodyBT` at the table `T` against the reference `ref` at the
    function name `fn`, and the procedure table `PT` gives each symbol of `T` a summary of the
    arity of its function that has no word-array result or at whose call sites the
    destination is among the operands, and an array argument at every array position of the
    function, every halting run of `x86Isa.withProcs PT` on `ref`,
    from a state of `fn` at pc `0` whose registers satisfy the entry facts `boundFacts σ nm`,
    is matched by a halting run of `CheckedIsaCall.x86IsaK.withProcs PT` on the image
    `ImageAddrCall.callImg` of `body` at the site function `siteFn T.lookup` from the same
    state, the end states agreeing on the registers `outs`, the arrays and the word memory.
    At the table of one function this is `calleeBody_imgRun_at`. -/
theorem calleeBody_imgRun_tab {σ : AbiLayout} {nm : String → String} {T : CalleeTab}
    {sl : String → Option (String × Nat)} {outs : List String} {body : Lcmd}
    {ref : List LinstrRM} {fn : String} (h : calleeBodyBT σ nm T sl outs body ref fn = true)
    {PT : ProcTable}
    (hT : ∀ f c, T.lookup f = some c → ∃ pr, PT f = some pr ∧ pr.arity = c.args.length
      ∧ (pr.RetWord ∨ ∀ q, callSymAt body q = some f →
        (calleeSiteAt c sl body q).1 ∈ (calleeSiteAt c sl body q).2)
      ∧ ∀ i, c.arrArgs i ≠ none → pr.arrArgs i ≠ none)
    (s t : LstateMF) (hfn : s.prog.lfn = fn) (hpc : s.prog.base.reg.lpc = 0)
    (hent : ∀ f ∈ boundFacts σ nm, f.holds s.prog.base.reg.lvm s.prog.base.larr) (fuel : Nat)
    (hrun : (X86Backend.X86Isa.x86Isa.withProcs PT).lsemFuelMemF (singletonProgM fn ref)
      fuel s = some t) :
    ∃ fuel' t', (X86Backend.CheckedIsaCall.x86IsaK.withProcs PT).lsemFuelMemF
        (singletonProgM fn
          (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl body) body))
        fuel' s = some t'
      ∧ X86Backend.OwnedLprogTV.Obs outs t t' := by
  have hok := calleeBodyBT_spec.mp h
  have hsymB : X86Backend.ImageAddrCall.bodyCallSymsB (fun g => T.names.contains g) body
      = true := by
    have h1 := bodyCallSymsB_of_decodeSites hok.decode
    rwa [CalleeTab.lookup_isSome] at h1
  have hsi := callSymsB_callImg (siteFn T.lookup sl body) hok.callSites hsymB
  have hT' : ∀ f c, T.lookup f = some c → ∃ pr, PT f = some pr ∧ pr.arity = c.args.length :=
    fun f c hc => let ⟨pr, hpr, ha, _⟩ := hT f c hc; ⟨pr, hpr, ha⟩
  have hDr := calleeTab_domEqT hT' hok.symsRef
  have hDi := calleeTab_domEqT hT' hsi
  have hres' : ∀ (p : Nat) (d f : String) (xs : List String) (pr' : ProcSummary),
      X86Backend.CalleeSegCheck.shadowAt ref p = some (d, f, xs.map LOperand.reg) →
      PT f = some pr' → pr'.RetWord ∨ d ∈ xs := by
    intro p d f xs pr' hp hf
    have hfT : T.names.contains f = true := by
      unfold X86Backend.CalleeSegCheck.shadowAt at hp
      cases hr : ref[p]? with
      | none => simp [hr] at hp
      | some i =>
        simp only [hr, Option.bind_some] at hp
        have hm := List.all_eq_true.mp hok.symsRef i (List.mem_of_getElem? hr)
        simpa [hp] using hm
    have hs : (T.lookup f).isSome = true := by
      have h1 := congrFun T.lookup_isSome f
      rw [h1]
      exact hfT
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨pr, hpr, -, hres, -⟩ := hT f c hc
    rw [hpr] at hf
    cases hf
    refine hres.imp id fun hall => ?_
    obtain ⟨q, hq⟩ := shadowAt_img_of_calleeSegB hok.seg hp (by simp [CalleeTab.tab, hc])
    unfold X86Backend.CalleeSegCheck.shadowAt at hq
    cases hr : (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl body) body)[q]? with
    | none => simp [hr] at hq
    | some i =>
      simp only [hr, Option.bind_some] at hq
      obtain ⟨⟨bi, ra, l, hb, hbi⟩, hx⟩ := shadowCall?_callImg _ hok.callSites hr hq
      have hcs : callSymAt body q = some f := callSymAt_eq_some.mpr ⟨bi, ra, l, hb, hbi⟩
      have hsite : siteFn T.lookup sl body q = calleeSiteAt c sl body q := by
        simp [siteFn, hcs, hc]
      simp only [Prod.mk.injEq, hsite] at hx
      obtain ⟨hd, -, hxs⟩ := hx
      have hxs' : xs = (calleeSiteAt c sl body q).2 :=
        List.map_injective_iff.mpr (fun _ _ h => LOperand.reg.inj h) hxs
      rw [hxs', hd]
      exact hall q hcs
  have harr' : ∀ f pr', PT f = some pr' → ∀ i, T.arrPos f i = true →
      pr'.arrArgs i ≠ none := by
    intro f pr' hf i hi
    cases hc : T.lookup f with
    | none => simp [CalleeTab.arrPos, hc] at hi
    | some c =>
      obtain ⟨pr, hpr, -, -, ha⟩ := hT f c hc
      rw [hpr] at hf
      cases hf
      exact ha i (by simpa [CalleeTab.arrPos, hc, Option.isSome_iff_ne_none] using hi)
  exact calleeSegB_soundK_of_domEq hok.seg hDr hDi
    (calleeCutB_soundK (calleeCutB_of_domEq hok.cutRef hDr)
      (calleeCutB_of_domEq hok.cutImg hDi) outs fn)
    s t hfn hpc fuel (refRun_checked_of_domEq hok.idx hDr fn s t hfn hpc hent fuel hrun) hres'
    harr'

/-! ## 3. A region-compiled linked function as a word callee -/

section OfRegion

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionKernel
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnCallee
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck (Labels)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak (NFCT)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)

variable {name : String} {params : List (String × NFDialect.NfTy)} {kres : NFDialect.NfTy}
  {sem : List _root_.Hax.Value → Option _root_.Hax.Value}
  {sem_res : ∀ vals v, sem vals = some v →
    (CatCrypt.Crypto.Hax.ImpToNF.dec kres v).isSome = true}
  {σ : AbiLayout} {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
  {clob : List String} {F : Nat} {bytes : List (BitVec 8)}
  {hsem : ∀ sa sa' v, regionPre σ p sa → regionPost σ p sa sa' →
    sem (σ.args.map (·.read sa)) = some v → σ.ResultOf sa sa' v} {h0 : σ.pubWords = []}
  {K : StorePol}

/-- **The word layout of a region-compiled linked function from its region layout.** If the
    parameters of `σ` are, in order, scalars in the registers of the general-purpose names
    `ws`, the result of `σ` is the register of the general-purpose name `r`, and `clob`
    holds that register, then `LinkedFn.ofRegion` has the word layout at `ws` and `r`. -/
theorem wordLayout_ofRegion {ws : List String} {r : String}
    (hargs : σ.args.map (fun a => (a.reg, a.kind)) = ws.map fun w => (phys w, ArgKind.scalar))
    (hres : σ.result = .reg (phys r)) (hws : ∀ a ∈ ws, gpOk a = true) (hr : gpOk r = true)
    (hclob : clob.contains (phys r) = true) :
    WordLayout (CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K) ws r :=
  ⟨hargs, hres, hws, hr, hclob⟩

/-- **A region-compiled linked function with a word layout is a word callee.** Under the
    conditions of `wordLayout_ofRegion`, `LinkedFn.ofRegion` is a `WordCallee` at its word
    interface `wordSig` and the result name `r`, with the summary `wordSummary` on its
    precondition `regionPre σ p` (`wordCallee_of_linkedFn`). -/
theorem regionCallee_word {ws : List String} {r : String}
    (hargs : σ.args.map (fun a => (a.reg, a.kind)) = ws.map fun w => (phys w, ArgKind.scalar))
    (hres : σ.result = .reg (phys r)) (hws : ∀ a ∈ ws, gpOk a = true) (hr : gpOk r = true)
    (hclob : clob.contains (phys r) = true) :
    let l := CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K
    X86Backend.ImageAddrCall.WordCallee (wordSig l ws r) r (wordSummary l) l.pre :=
  wordCallee_of_linkedFn (wordLayout_ofRegion hargs hres hws hr hclob)

/-- **The code of a region-compiled linked function meets its word interface.** Let
    `regionBack σ a p` give the bytes of `LinkedFn.ofRegion`, decoding to the block `q`
    that passes `keepCheckWB` at the clobbered registers, the frame size and the store policy
    `K` of the record, on a program `p` that is constant time at the source events for labels
    `L` that agree with the public data of `σ`, at every fuel. Then the leaky run of `q`
    under `ctRegime` meets the word interface `wordSig` at the names `ws` and `r`
    (`ofRegion_calleeSpec` and `calleeSpec_wordSig`). -/
theorem regionCallee_wordSpec {a : AbiNames} {P : Lprog}
    (h : regionBack σ a p = some (P, bytes)) {q : List RInstr}
    (hq : decodeLprog bytes = some q) (ws : List String) (r : String)
    (hk : keepCheckWB q (fun x => clob.contains x) F K = true) (L : Labels Γ)
    (hsrc : ∀ fuel, NFCT (jLeakModel JLeakParams.owned) L fuel p) (hL : PubLabelsOK σ L) :
    let l := CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K
    CalleeSpec (runOf ctRegime q) (wordSig l ws r) :=
  calleeSpec_wordSig (ofRegion_calleeSpec (hsem := hsem) (h0 := h0) h hq ws (some r) hk L hsrc hL)

/-- **The out layout of a region-compiled linked function from its region layout.** If the
    parameters of `σ` are, in order, the parameters `ins` in the registers of their names,
    each name a general-purpose name, a parameter at any position is an array of `n` words
    at the register of `po`, and the result of `σ` is the `n` words at that register, then
    `LinkedFn.ofRegion` at the store policy `K` has the out layout at `ins`, `po` and `n`
    when its footprint `KeepFoot K F` is among the `F + K.red` bytes below the entry stack
    register and the `n` words at the entry value of the register of `po` (`hK`; at `K := .frame` by
    `keepFoot_frame`). -/
theorem outLayout_ofRegion {ins : List (String × ArgKind)} {po : String} {n : Nat}
    (hargs : σ.args.map (fun a => (a.reg, a.kind)) = ins.map fun q => (phys q.1, q.2))
    (hdest : (po, ArgKind.words n) ∈ ins) (hres : σ.result = .words (phys po) n)
    (hgp : ∀ q ∈ ins, gpOk q.1 = true)
    (hK : ∀ (s : Ascent.AddrMem.AState) x, KeepFoot K F s.regs x →
      InFrame (s.regs "%rsp") (F + K.red) x ∨
        ∃ j < n, Ascent.AddrMem.InRange8 (X86Backend.ImageAddrSim.cellAt (s.regs (phys po)) j) x
      := by exact fun _ _ hx => Or.inl (keepFoot_frame.1 hx)) :
    OutLayout (CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K) ins po n :=
  ⟨hargs, hdest, hres, hgp,
    fun s x hx => (hK s x hx).imp_left (inFrame_of_le (le_max_left _ _))⟩

/-- **The code of a region-compiled linked function meets its out interface.** Under the
    hypotheses of `regionCallee_wordSpec`, the leaky run of `q` under `ctRegime` meets the
    out interface `outSig` at the parameters `ins` and the length `n` (`ofRegion_calleeSpec`
    at the names of `ins` and no result register, under the precondition of
    `outSig`). -/
theorem regionCallee_out {a : AbiNames} {P : Lprog}
    (h : regionBack σ a p = some (P, bytes)) {q : List RInstr}
    (hq : decodeLprog bytes = some q) (ins : List (String × ArgKind)) (n : Nat)
    (hk : keepCheckWB q (fun x => clob.contains x) F K = true) (L : Labels Γ)
    (hsrc : ∀ fuel, NFCT (jLeakModel JLeakParams.owned) L fuel p) (hL : PubLabelsOK σ L) :
    let l := CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K
    CalleeSpec (runOf ctRegime q) (outSig l ins n) := by
  intro l
  exact CalleeSpec.restrictPre
    (ofRegion_calleeSpec (name := name) (params := params) (res := kres) (sem_res := sem_res)
      (hsem := hsem) (h0 := h0) h hq (ins.map Prod.fst) none hk L hsrc hL)
    (P := (outSig l ins n).pre) fun _ hs => hs.1

/-- **The word interface of a linked function compiled by `compileRegion`.**
    `regionCallee_wordSpec` at a result of `compileRegion σ a p` over a context that `wideTy`
    fixes, at a result type that is not an array of narrow words
    (`ofRegion_calleeSpec_of_compile`). -/
theorem regionCallee_wordSpec_of_compile {a : AbiNames} {P : Lprog}
    (hΓ : Γ.map VIR.NarrowWords.wideTy = Γ) (ht : narrowArrB t = false)
    (h : compileRegion σ a p = some (P, bytes)) {q : List RInstr}
    (hq : decodeLprog bytes = some q) (ws : List String) (r : String)
    (hk : keepCheckWB q (fun x => clob.contains x) F K = true) (L : Labels Γ)
    (hsrc : ∀ fuel, NFCT (jLeakModel JLeakParams.owned) L fuel p) (hL : PubLabelsOK σ L) :
    let l := CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K
    CalleeSpec (runOf ctRegime q) (wordSig l ws r) :=
  calleeSpec_wordSig
    (ofRegion_calleeSpec_of_compile (hsem := hsem) (h0 := h0) hΓ ht h hq ws (some r) hk L hsrc hL)

/-- **The out interface of a linked function compiled by `compileRegion`.** `regionCallee_out`
    at a result of `compileRegion σ a p` over a context that `wideTy` fixes, at a result type
    that is not an array of narrow words (`ofRegion_calleeSpec_of_compile`). -/
theorem regionCallee_out_of_compile {a : AbiNames} {P : Lprog}
    (hΓ : Γ.map VIR.NarrowWords.wideTy = Γ) (ht : narrowArrB t = false)
    (h : compileRegion σ a p = some (P, bytes)) {q : List RInstr}
    (hq : decodeLprog bytes = some q) (ins : List (String × ArgKind)) (n : Nat)
    (hk : keepCheckWB q (fun x => clob.contains x) F K = true) (L : Labels Γ)
    (hsrc : ∀ fuel, NFCT (jLeakModel JLeakParams.owned) L fuel p) (hL : PubLabelsOK σ L) :
    let l := CatCrypt.Crypto.Hax.LinkedFn.ofRegion name params kres sem sem_res σ p clob F
      bytes hsem h0 K
    CalleeSpec (runOf ctRegime q) (outSig l ins n) := by
  intro l
  exact CalleeSpec.restrictPre
    (ofRegion_calleeSpec_of_compile (name := name) (params := params) (res := kres)
      (sem_res := sem_res) (hsem := hsem) (h0 := h0) hΓ ht h hq (ins.map Prod.fst) none hk L
      hsrc hL)
    (P := (outSig l ins n).pre) fun _ hs => hs.1

end OfRegion

/-! ## 4. The reference of a calling body at a procedure table -/

section Calling

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf movesOf_isLopn renOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (Isa)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightRoute (chainAliasO)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsaProcs (x86Isa_refusesProcs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf AbiEntryM
  storeAgreesM_of_abi)
open CatCrypt.Crypto.SecureCompilation.X86Backend.X86Isa (x86Isa)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState read64)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg

/-- **The rewriting onto common names of a concatenation** is the concatenation of the
    rewritings. -/
theorem commonCalls?_append {sh : LprogCallCut.CallShape} {f : String} {args : List String}
    {res : String} :
    ∀ (A B : List LinstrRM), LprogCallCut.commonCalls? sh f args res (A ++ B)
      = (LprogCallCut.commonCalls? sh f args res A).bind fun A' =>
          (LprogCallCut.commonCalls? sh f args res B).map (A' ++ ·)
  | [], B => by
      simp only [List.nil_append, LprogCallCut.commonCalls?, Option.bind_some]
      cases LprogCallCut.commonCalls? sh f args res B <;> rfl
  | i :: A, B => by
      simp only [List.cons_append, LprogCallCut.commonCalls?, commonCalls?_append A B]
      cases LprogCallCut.commonCall? sh f args res i with
      | none => rfl
      | some is =>
          simp only [Option.bind_some]
          cases LprogCallCut.commonCalls? sh f args res A with
          | none => rfl
          | some A' =>
              cases LprogCallCut.commonCalls? sh f args res B with
              | none => rfl
              | some B' => simp

/-- **The copies of a list of pairs are unchanged by the rewriting onto common names.** -/
theorem commonCalls?_movesOf {sh : LprogCallCut.CallShape} {f : String} {args : List String}
    {res : String} :
    ∀ ps : List (String × String),
      LprogCallCut.commonCalls? sh f args res (movesOf ps) = some (movesOf ps)
  | [] => rfl
  | p :: ps => by
      have h := commonCalls?_movesOf (sh := sh) (f := f) (args := args) (res := res) ps
      simp only [movesOf, List.map_cons] at h ⊢
      simp only [LprogCallCut.commonCalls?, LprogCallCut.commonCall?, h]
      rfl

/-- **The rewriting onto the common names of a table of a concatenation** is the
    concatenation of the rewritings. -/
theorem commonCallsT?_append
    {tab : String → Option (LprogCallCut.CallShape × List String × String)} :
    ∀ (A B : List LinstrRM), LprogCallCut.commonCallsT? tab (A ++ B)
      = (LprogCallCut.commonCallsT? tab A).bind fun A' =>
          (LprogCallCut.commonCallsT? tab B).map (A' ++ ·)
  | [], B => by
      simp only [List.nil_append, LprogCallCut.commonCallsT?, Option.bind_some]
      cases LprogCallCut.commonCallsT? tab B <;> rfl
  | i :: A, B => by
      simp only [List.cons_append, LprogCallCut.commonCallsT?, commonCallsT?_append A B]
      cases LprogCallCut.commonCallT? tab i with
      | none => rfl
      | some is =>
          simp only [Option.bind_some]
          cases LprogCallCut.commonCallsT? tab A with
          | none => rfl
          | some A' =>
              cases LprogCallCut.commonCallsT? tab B with
              | none => rfl
              | some B' => simp

/-- **The copies of a list of pairs are unchanged by the rewriting onto the common names of a
    table.** -/
theorem commonCallsT?_movesOf
    {tab : String → Option (LprogCallCut.CallShape × List String × String)} :
    ∀ ps : List (String × String),
      LprogCallCut.commonCallsT? tab (movesOf ps) = some (movesOf ps)
  | [] => rfl
  | p :: ps => by
      have h := commonCallsT?_movesOf (tab := tab) ps
      simp only [movesOf, List.map_cons] at h ⊢
      simp only [LprogCallCut.commonCallsT?, LprogCallCut.commonCallT?, h]
      rfl

/-- A step of the x86 instruction set with procedure summaries stays in the function of its
    state: a step of `x86Isa`, or the step `procStep` of a summary, which writes its result
    and advances the counter. -/
theorem fnStable_withProcs (T : ProcTable) : LprogCallCut.FnStable (x86Isa.withProcs T) := by
  intro P i s u h
  cases hq : LprogIsa.procCall? T i.fst with
  | none =>
      rw [Isa.withProcs_step_of_none x86Isa T P i s hq] at h
      exact LprogCallCut.fnStable_x86Isa P i s u h
  | some q =>
      obtain ⟨pr, dst, srcs⟩ := q
      simp only [Isa.withProcs, hq, LprogIsa.procStep] at h
      split at h
      · obtain ⟨vs, -, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h
        cases x <;> rfl
      · cases h

/-- **The run of the webbed code of a region export at a procedure table.** Let `p` be a
    program of `RegionExportable` with the export `r`, let the frame map `fr` satisfy the
    facts of the entry check, let the table `T` agree with the call environment `Ec`, and let
    the steps of `x86Isa.withProcs T` beyond `x86Isa` be local calls at the array positions
    `aa` and the result lengths `ao`. At a valuation `V` the layout `σ` reads off the machine
    state `sa`, if `p` denotes `v` at `V` in `Ec` then the code of the webs
    `regionWebs ex r aa ao` followed by the register copy `ret`, run by `x86Isa.withProcs T`
    from the entry state `entryV` at a map `un` of array names that fixes the argument
    names, halts in a state `t`. A state `t1` agrees with the returned operands at `v`, and
    the state `t0` before the copy has the variable registers of `t1` and the arrays of `t1`
    at the names `regionWebsObs ex r`; without a copy `t` is `t0`, and after the copy of `x`
    into `y` the cell of `y` in `t` is the cell of `x` in `t0`. -/
theorem regionVirt_run_procs (σ : AbiLayout) (nm : String → String) (fn : String)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    (hp : RegionExportable p) {r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r) (ex : List String)
    (ret : Option (String × String))
    {fr : String → Option (BitVec 64)} (E : EntryFacts σ nm fr) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) {Ec : CallEnv jasminDialect}
    {T : ProcTable} (hT : ProcsAgree Ec T) {aa : String → Nat → Option Nat}
    {ao : String → Option Nat} (hcl : (x86Isa.withProcs T).CallLocal x86Isa aa ao)
    (fuel : Nat)
    (v : Ctxt.Valuation (d := jasminDialect) ts) (hden : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (t t0 t1 : LstateMF),
      (x86Isa.withProcs T).lsemFuelMemF
          (singletonProgM fn ((regionWebs ex r aa ao).code ++ movesOf ret.toList)) k
        { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false } = some t
      ∧ ResAgrees Γ.length r.depth t1.prog.base r.res v
      ∧ t0.prog.base.reg.lvm = t1.prog.base.reg.lvm
      ∧ (∀ x ∈ regionWebsObs ex r, t0.prog.base.larr x = t1.prog.base.larr x)
      ∧ (ret = none → t = t0)
      ∧ (∀ x y, ret = some (x, y) → t.prog.base.reg.lvm y = t0.prog.base.reg.lvm x) := by
  have habi : AbiEntryM σ sa (entryV σ fr sa un) := entryV_abiEntry E.argF E.argG hU
  have hag0 := storeAgreesM_of_abi hV habi
  have hle : x86Isa.StepLe (x86Isa.withProcs T) :=
    x86Isa.withProcs_stepLe (x86Isa_refusesProcs T)
  obtain ⟨k1, t1, hrun1, hat1, hres, -, -⟩ := @exportRSim_run Γ.length fn Γ ts p
    (x86Isa.withProcs T) ⟨Ec⟩ (exportR_sim_procs Γ.length fn hT (x86Isa_refusesProcs T) hp)
    Γ.length 0 r hr rfl le_rfl fuel V v hden (entryV σ fr sa un) false habi.pc hag0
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
        { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false } t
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
          show ((regionWebs ex r aa ao).code ++ movesOf [(x, y)])[_]? = _
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl)
        refine ⟨n0 + 1, t3, hs.trans (steps_of_stepLe hle hs1),
          halted_of_atPc hat3 (by simp [singletonProgM, movesOf]), nofun,
          fun x' y' h => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        rw [hl, ite_eq_left rfl]
  exact ⟨n + 0, t, t0, t1, lsemFuelMemF_of_steps _ _ hst hhalt 0, hres, hlvm, harr, h1, h2⟩

/-- The check `LprogCallCut.commonFreshT` on the code with the result move implies
    `regionFreshB`. -/
theorem regionFreshB_of_commonFreshT {σ : AbiLayout} {nm : String → String} {t : JasminTy}
    {T : CalleeTab} {code : List LinstrRM} {res : List LOperand}
    (h : LprogCallCut.commonFreshT T.common T.names (regionCoCode σ nm t code res) = true) :
    regionFreshB σ nm t T code res = true := by
  have hsplit : regionCoCode σ nm t code res
      = code ++ movesOf (regionRet σ nm t res).toList := rfl
  rw [hsplit] at h
  have hB : ∀ sh args r', LprogCallCut.commonFreshB sh args r'
        (code ++ movesOf (regionRet σ nm t res).toList) = true →
      LprogCallCut.commonFreshB sh args r' code = true := by
    intro sh args r' h'
    simp only [LprogCallCut.commonFreshB, LprogCallCut.commonCongrB, List.all_append,
      Bool.and_eq_true] at h' ⊢
    exact ⟨⟨h'.1.1, h'.1.2.1⟩, h'.2.1⟩
  simp only [regionFreshB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨?_, fun p hp hN => ?_⟩
  · have h' := h
    simp only [LprogCallCut.commonFreshT, Bool.and_eq_true, List.all_eq_true] at h' ⊢
    refine ⟨fun g hg => ?_, ?_⟩
    · cases htab : T.common g with
      | none => rfl
      | some e =>
          obtain ⟨sh, args, r'⟩ := e
          exact hB _ _ _ (by simpa [htab] using h'.1 g hg)
    · have h2 := h'.2
      simp only [LprogCallCut.commonCongrB, List.all_append, Bool.and_eq_true] at h2 ⊢
      exact h2.1
  · obtain ⟨g, hg, sh, args, r', htab, hmem⟩ := LprogCallCut.commonNamesT_mem hN
    have hfb := LprogCallCut.commonFreshT_entry h hg htab
    simp only [LprogCallCut.commonFreshB, Bool.and_eq_true, List.all_eq_true] at hfb
    have hm := hfb.1.2 (JasminLsemExportLower.movWire p.2 p.1 "MOV:64", .reg none)
      (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)) p.1
      (by simp [JasminLsemExportLower.movWire, LprogCallCut.instrNames,
        LprogCallCut.opNames])
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      bne_iff_ne, ne_eq] at hm
    rcases List.mem_cons.mp hmem with rfl | hm'
    · exact hm.2 rfl
    · exact hm.1 hm'

/-- **A halting run of a checked body, followed by a register copy, on common names.** Under
    the hypotheses of `LprogCallCut.run_onCommonNamesT` on the body `B` alone, let `ret` be a
    copy whose source is no common name. A halting run on `B` to `t0` is matched by a halting
    run on the rewriting `B'` followed by the copy, to a state with the arrays of `t0`, the
    registers of `t0` off the common names and the target, and at the target the cell of the
    source in `t0`. -/
theorem run_onCommonNamesT_ret {T : ProcTable}
    {tab : String → Option (LprogCallCut.CallShape × List String × String)}
    (hT : ∀ g sh args res, tab g = some (sh, args, res) → ∃ pr, T g = some pr ∧
      (∀ i, sh.arrArgs i = none → pr.arrArgs i = none) ∧ (sh.out = false → pr.RetWord))
    {names : List String} (hn : ∀ g e, tab g = some e → g ∈ names) {fn : String}
    {B B' : List LinstrRM} (hB : LprogCallCut.commonCallsT? tab B = some B')
    (hf : LprogCallCut.commonFreshT tab names B = true) (ret : Option (String × String))
    (hx : ∀ p ∈ ret.toList, p.1 ∉ LprogCallCut.commonNamesT tab names)
    {fuel : Nat} {s t0 : LstateMF} (h0 : s.prog.base.reg.lpc = 0) (hfn : s.prog.lfn = fn)
    (hrun : (x86Isa.withProcs T).lsemFuelMemF (singletonProgM fn B) fuel s = some t0) :
    ∃ (fuel' : Nat) (t' : LstateMF),
      (x86Isa.withProcs T).lsemFuelMemF (singletonProgM fn (B' ++ movesOf ret.toList)) fuel' s
        = some t'
      ∧ t'.prog.base.larr = t0.prog.base.larr
      ∧ (∀ r, r ∉ LprogCallCut.commonNamesT tab names → r ∉ ret.toList.map Prod.snd →
          t'.prog.base.reg.lvm r = t0.prog.base.reg.lvm r)
      ∧ ∀ p ∈ ret.toList, t'.prog.base.reg.lvm p.2 = t0.prog.base.reg.lvm p.1 := by
  obtain ⟨f1, t1, hrun1, L', hL', ht1⟩ := LprogCallCut.run_onCommonNamesT hT hn hB hf h0 hrun
  obtain ⟨n0, -, -, hh0⟩ := Ascent.IsaCall.steps_of_lsemFuelMemF _ _ _ _ _ hrun
  obtain ⟨n1, -, hst1, -⟩ := Ascent.IsaCall.steps_of_lsemFuelMemF _ _ _ _ _ hrun1
  have hle : x86Isa.StepLe (x86Isa.withProcs T) :=
    x86Isa.withProcs_stepLe (x86Isa_refusesProcs T)
  have hz : ∀ x : LstateMF, Ascent.IsaCall.shiftPc 0 x = x := fun x => by
    simp only [Ascent.IsaCall.shiftPc, Nat.zero_add]
    rfl
  have hs := Ascent.IsaCall.steps_relocate (x86Isa.withProcs T) fn (pre := [])
    (movesOf ret.toList)
    (X86Backend.ArrWebs.withProcs_stepRelocates T fn [] _ _) (fun _ _ _ => rfl) hst1
  simp only [List.nil_append, List.length_nil, hz] at hs
  have hlfn : t0.prog.lfn = fn :=
    ((fnStable_withProcs T).lsemFuelMemF_lfn _ _ _ _ hrun).trans hfn
  have hpc : B.length ≤ t0.prog.base.reg.lpc := by
    unfold Halted JasminLsemMemLoop.findInstrMem at hh0
    rw [ite_eq_left (show t0.prog.lfn = (singletonProgM fn B).lfn from hlfn)] at hh0
    exact List.getElem?_eq_none_iff.mp hh0
  have hat : atPc (singletonProgM fn (B' ++ movesOf ret.toList)) B'.length t1 := by
    subst ht1
    refine ⟨hlfn, ?_⟩
    change LprogCallCut.expPosT tab B t0.prog.base.reg.lpc = B'.length
    rw [LprogCallCut.expPosT_of_le _ hpc, ← LprogCallCut.commonCallsT?_length hB]
  have harr1 : t1.prog.base.larr = t0.prog.base.larr := by
    subst ht1
    rfl
  have hlvm1 : ∀ r, r ∉ LprogCallCut.commonNamesT tab names →
      t1.prog.base.reg.lvm r = t0.prog.base.reg.lvm r := by
    subst ht1
    exact hL'
  cases ret with
  | none =>
      refine ⟨n1 + 0, t1, lsemFuelMemF_of_steps _ _ hs
        (halted_of_atPc hat (by simp [singletonProgM, movesOf])) 0, harr1,
        fun r hr _ => hlvm1 r hr, nofun⟩
  | some q =>
      obtain ⟨x, y⟩ := q
      obtain ⟨t3, hs1, hat3, harr3, hl⟩ := steps_movReg (dst := y) (src := x) hat (by
        change (B' ++ movesOf [(x, y)])[_]? = _
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl)
      refine ⟨n1 + 1 + 0, t3, lsemFuelMemF_of_steps _ _ (hs.trans (steps_of_stepLe hle hs1))
        (halted_of_atPc hat3 (by simp [singletonProgM, movesOf])) 0, harr3.trans harr1,
        fun r hr hy => ?_, fun p hp => ?_⟩
      · rw [hl, ite_eq_right (by simpa using hy)]
        exact hlvm1 r hr
      · obtain rfl : p = (x, y) := by simpa using hp
        rw [hl, ite_eq_left rfl]
        exact hlvm1 x (hx (x, y) (by simp))

/-- **The run of the exported code on the common names of a table, with the result move.**
    Under `regionFreshB` the code `regionCoCode` at the rewriting `codeC` of the code of the
    webs halts from the entry state `entryV` in a state `t1`; the state `t0` at the end of the
    exported code is that of `regionVirt_run_procs`, `t1` has its arrays and its registers
    off the common names and the target of the result move, and the target holds the cell of
    the returned register in `t0`. -/
theorem regionCommon_run (σ : AbiLayout) (nm : String → String) (fn : String)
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
    {fr : String → Option (BitVec 64)} (E : EntryFacts σ nm fr) (un : String → String)
    (hU : ∀ j, j < σ.args.length → un (argName j) = argName j) (sa : AState)
    (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) {Ec : CallEnv jasminDialect}
    (hT : ProcsAgree Ec PT)
    (hcl : (x86Isa.withProcs PT).CallLocal x86Isa (calleeAAT (some T)) (calleeAOT (some T)))
    (fuel : Nat) (v : Ctxt.Valuation (d := jasminDialect) [t])
    (hden : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (t1 t0 t1v : LstateMF),
      (x86Isa.withProcs PT).lsemFuelMemF
          (singletonProgM fn (regionCoCode σ nm t codeC r.res)) k
        { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false } = some t1
      ∧ ResAgrees Γ.length r0.depth t1v.prog.base r0.res v
      ∧ t0.prog.base.reg.lvm = t1v.prog.base.reg.lvm
      ∧ (∀ x ∈ regionWebsObs ex r0, t0.prog.base.larr x = t1v.prog.base.larr x)
      ∧ t1.prog.base.larr = t0.prog.base.larr
      ∧ (∀ y, y ∉ LprogCallCut.commonNamesT T.common T.names →
          y ∉ (regionRet σ nm t r.res).toList.map Prod.snd →
          t1.prog.base.reg.lvm y = t0.prog.base.reg.lvm y)
      ∧ ∀ x y, regionRet σ nm t r.res = some (x, y) →
          t1.prog.base.reg.lvm y = t0.prog.base.reg.lvm x := by
  obtain ⟨k0, tv, t0, t1v, hrunV, hag, hlvm, harrO, hnone, -⟩ := regionVirt_run_procs σ nm fn
    hp hr ex none E un hU sa V hV hT hcl fuel v hden
  obtain rfl := hnone rfl
  rw [hw] at hrunV
  simp only [Option.toList_none, movesOf, List.map_nil, List.append_nil] at hrunV
  simp only [regionFreshB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hfresh
  obtain ⟨f', t1, hrun1, harr, hoff, hret⟩ := run_onCommonNamesT_ret (fn := fn)
    (s := { prog := { base := entryV σ fr sa un, lfn := fn }, zf := false }) hTab hnames hcode
    hfresh.1 (regionRet σ nm t r.res) hfresh.2 rfl rfl hrunV
  refine ⟨f', t1, tv, t1v, ?_, hag, hlvm, harrO, harr, hoff, fun x y h => ?_⟩
  · simpa [regionCoCode] using hrun1
  · exact hret (x, y) (by simp [h])

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagPrefix (CtlOK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg abiBase)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (cellAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (frameNames frameMark)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (baseR)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemFuseMulHi (fuseMulHiRM KeptN
  fuseMulHi_lsemFuelMemF_pre_calls)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHiAbi (e64_of_abiEntryM)

/-- The check `regionCoB` at a table `T` implies `regionFreshB` at `T`. -/
theorem regionFreshB_of_regionCoB {σ : AbiLayout} {nm : String → String} {body : Lcmd}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand}
    {cert : List (String × String)} {T : CalleeTab} {fn : String}
    (hg : regionCoB σ nm body t code res cert (some T) fn = true) :
    regionFreshB σ nm t T code res = true := by
  simp only [regionCoB, Option.all, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨⟨-, -⟩, hfresh⟩, -⟩, -⟩, -⟩, -⟩ := hg
  exact hfresh

/-- **The reference of a calling body at a table of callees.** `regionCo_bytes_callee` at a
    table `T` of linked functions: let `p` be a program of
    `RegionExportable` with the export `r0` and its webs
    `r = regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T))`, and let the code and
    returned operands of `r` pass `regionCoB` and `regionFreshB` at `T` and the function name
    `fn` against the printed body `body`, with the parts `d` of the reference. Let the
    procedure table `PT`
    agree with the call environment `Ec`, hold summaries of their declared result kinds whose
    array positions and result lengths are those of `T` (`calleeAAT`, `calleeAOT`), and give
    each symbol of `T` a summary. Then the reference halts at `x86Isa.withProcs PT`, the
    printed body passes the checks `calleeBodyBT` at `T`, the entry facts of
    `renImage_entry_nil` hold, and every machine state whose words at the entry base of each
    array parameter `A` are the array of `renOf d.ps A` at the end of the reference, and
    whose machine register of each observed general-purpose name without a frame word holds
    the value of that name, reads back the source value of the result through `σ`. The
    rewriting onto common names is `regionCommon_run` at the common names `CalleeTab.common`
    of `T`. -/
theorem regionCo_bytes_tabWebs {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0)
    {ex : List String} {T : CalleeTab}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = r) {body : Lcmd}
    {cert : List (String × String)}
    (hg : regionCoB σ nm body t r.code r.res cert (some T) fn = true)
    (hfr : regionFreshB σ nm t T r.code r.res = true) {d : CoParts}
    (hd : regionCoParts σ nm body t (calleeCodeT (some T) r.code) r.res cert (some T) = d)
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
      ∧ calleeBodyBT σ nm T (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps)) d.outs
          body d.ref fn = true
      ∧ X86Backend.ImageAddrSim.ImgSep (frameE body sa)
        (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps))
        (FrameSlotMap.baseRF σ sa d.ps body) (X86Backend.DecodePrintedCFG.frameRsp body sa)
      ∧ (∀ X : List String, X86Backend.ImageAddrCall.ImgRelF (frameE body sa)
        (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps))
        (FrameSlotMap.baseRF σ sa d.ps body)
        (cellBody (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps)) body) X
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
        (entryA σ sa))
      ∧ X86Backend.DecodePrintedAddr.ACorr (X86Backend.DecodePrintedCFG.frameRsp body sa)
        (Ascent.AddrMem.evalInstrA sa (X86Backend.PhysAbiShape.leaFrame
          (-(Int.ofNat (X86Backend.LprogBytesDecode.Params.ofBody body).frame))))
        (entryA σ sa)
      ∧ (entryA σ sa).reg.lpc = 0
      ∧ (∀ f ∈ boundFacts σ nm, f.holds (entryV σ (frameE body sa) sa (unren d.ps)).reg.lvm
          (entryV σ (frameE body sa) sa (unren d.ps)).larr)
      ∧ ∀ sa' : AState,
        (∀ q A n, slotArrOf σ nm q = some (A, n) →
          ∃ arr, u.prog.base.getArr (renOf d.ps A) 64 n = some arr
            ∧ ∀ j (hj : j < n), read64 sa'.mem (cellAt (abiBase (abiReg σ) sa A) j) = arr ⟨j, hj⟩) →
        (∀ y ∈ d.outs, gpOk y = true → (frameMark (frameNames body) y).isNone = true →
          u.prog.base.reg.getW y 64 = some (sa'.regs (phys y))) →
        σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)) := by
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
  have houts : d.outs = (regionRet σ nm t r.res).toList.map Prod.snd := by rw [← hd]; rfl
  -- The run of the exported code on the common names of the table, with the result copy.
  have hres0 : r0.res = r.res := by rw [← hw]; simp
  have h0 : (entryV σ (frameE body sa) sa (unren d.ps)).lpc = 0 := rfl
  obtain ⟨f1, t1, t0, t1v, hrun1, hag, hlvm, harrO, harr1, -, hmv⟩ := regionCommon_run σ nm fn
    hp hr ex hw hcode hfr hTab hnames E (unren d.ps) (fun j hj => (RF.unr j hj).1) sa V hV hT
    hcl fuel v hv
  rw [hres0] at hag
  -- The copies of the parameter registers in front.
  have hclsC : ∀ i ∈ regionCoCode σ nm t codeC r.res, CtlOK i := fun i hi =>
    (clsB_ctl_cond (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcls0 i hi)).1
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcls0 i hi)).2).1
  have hlopA : ∀ i ∈ argBind σ nm, IsLopn i := movesOf_isLopn _
  obtain ⟨t2, hrun2, hsh2⟩ := JasminLsemMemFlagPrefix.lsemFuelMemF_prepend_calls hle
    hcl fn (argBind σ nm) (regionCoCode σ nm t codeC r.res) hlopA hclsC _ _ false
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
        (regionCoCode σ nm t codeC r.res) A) := by
    rw [← hd]; rfl
  have hpre : d.pre = argBind σ nm ++ movesOf d.ps := by rw [← hd]; rfl
  have hren' : d.ren
      = (regionCoBody σ nm t codeC r.res (some T)).map (renRM (renOf d.ps)) := by
    rw [← hd]; rfl
  have hmerged : d.merged = d.ren.map (renRM (renOf d.tau)) := by rw [← hd]; rfl
  have harrsM : ∀ A ∈ regionCoObs t r.res,
      renOf d.ps (chainAliasO (calleeOutsT (some T)) (regionCoCode σ nm t codeC r.res) A)
          ∈ d.arrs
        ∧ renOf d.ps (chainAliasO (calleeOutsT (some T))
          (regionCoCode σ nm t codeC r.res) A) ∈ d.arrsM := by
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
          (regionCoCode σ nm t codeC r.res) A)) w n
        = s1.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
          (regionCoCode σ nm t codeC r.res) A)) w n := by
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
            (regionCoCode σ nm t codeC r.res) A)) w n
          = s1.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
            (regionCoCode σ nm t codeC r.res) A)) w n)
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
              (regionCoCode σ nm t codeC r.res) A)) := by
            have hm : renOf d.ps (chainAliasO (calleeOutsT (some T))
                (regionCoCode σ nm t codeC r.res) A) ∈ d.obs := by
              rw [hobsE]
              exact List.mem_map.mpr ⟨A, hA, rfl⟩
            simpa [KeptN] using List.all_eq_true.mp hk1 _ hm
          rw [← hA0 A hA w n]
          unfold LstateM.getArr
          rw [hag.arr _ hkept]
        · rw [← hY0 y hy]
          exact hag.reg y (by simpa [KeptN] using List.all_eq_true.mp hk2 y hy)
  -- The states before the reference: the copies in front and the common names.
  have hArr : ∀ A w n, t2.prog.base.getArr A w n = t0.prog.base.getArr A w n := by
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
  cases t with
  | stackArr w m =>
      obtain ⟨op, hop, harr⟩ := hag.decodeArrM_single
      replace harr := (getArr_of_larr_eq _ _
        (harrO _ (by simp [regionWebsObs, hres0, hop]))).trans harr
      have hmem : operandName op ∈ regionCoObs (.stackArr w m) r.res := by
        simp [regionCoObs, hop]
      have hN := List.all_eq_true.mp hobs _ hmem
      rw [List.contains_eq_mem, decide_eq_true_eq] at hN
      rw [hop] at hres
      simp only [regionResultB, List.map] at hres
      split at hres
      · rename_i RA k' op' hσ hop'
        obtain rfl := (List.cons.inj hop').1
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hk⟩, hA⟩, hslot⟩ := hres
        obtain ⟨arr, harr', hw⟩ := hcellsB _ _ _ hslot
        have hgo := (hA2 _ hmem 64 m).trans ((harrs _ hmem hN 64 m).trans (hArr _ 64 m))
        rw [hop] at hgo
        have h2 : t0.prog.base.getArr (operandName op) 64 m = some _ := harr
        have harr2 : u.prog.base.getArr (renOf d.ps (chainAliasO (calleeOutsT (some T))
            (regionCoCode σ nm (.stackArr 64 m) codeC [op]) (operandName op))) 64 m
              = some arr :=
          harr'
        rw [hgo, h2] at harr2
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
      obtain ⟨op, hop, hval⟩ := hag.getW_single
      replace hval := (show t0.prog.base.reg.getW (operandName op) w
          = t1v.prog.base.reg.getW (operandName op) w by
        unfold LstateN.getW
        rw [hlvm]).trans hval
      rw [hop] at hres
      simp only [regionResultB, List.map] at hres
      split at hres
      · rename_i RA op' hσ hop'
        simp only [Bool.and_eq_true, beq_iff_eq] at hres
        obtain ⟨⟨⟨rfl, hgp⟩, hph⟩, hfrm⟩ := hres
        have hret' : regionRet σ nm (JasminTy.reg 64) r.res
            = some (operandName op, nm RA) := by
          simp only [regionRet, hσ, hop]
        rw [hret'] at hret
        simp only [Option.toList_some, List.all_cons, List.all_nil, Bool.and_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hret
        have houtR : nm RA ∈ d.outs := by
          rw [houts, hret']
          simp
        have hlvRA : u.prog.base.reg.lvm (nm RA) = t0.prog.base.reg.lvm (operandName op) := by
          have h3 := hregs' (nm RA) hret.1
          rw [hret.2] at h3
          rw [hY2 _ houtR, h3, hLv, hmv _ _ hret']
        have hR := hregsB (nm RA) houtR hgp hfrm
        unfold LstateN.getW at hR hval
        rw [hlvRA, hval, hph] at hR
        unfold AbiLayout.ResultOf
        rw [hσ]
        simp only [Haxc.ResultKind.read, ← Option.some.inj hR]
        rfl
      · cases hres
  | _ => simp [regionResultB] at hres

/-- **The reference of a calling body at one callee**: `regionCo_bytes_tabWebs` at the table
    `CalleeTab.one c` of the linked function `c`, with the checks `calleeBodyB` of `c` in
    place of `calleeBodyBT` (`calleeBodyB_of_one`, on a printed body that ends in the
    return). The procedure table `T` gives the symbol of `c` a summary. -/
theorem regionCo_bytes_callee {σ : AbiLayout} {nm : String → String} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0) {ex : List String} {c : CalleeData}
    (hw : regionWebs ex r0 (calleeAA (some c)) (calleeAO (some c)) = r) {body : Lcmd}
    {cert : List (String × String)}
    (hg : regionCoB σ nm body t r.code r.res cert (some (CalleeTab.one c)) fn = true) {d : CoParts}
    (hd : regionCoParts σ nm body t (calleeCode (some c) r.code) r.res cert
      (some (CalleeTab.one c)) = d)
    {Ec : CallEnv jasminDialect} {T : ProcTable} (hT : ProcsAgree Ec T)
    (hk : ∀ f pr, T f = some pr → pr.Kinded)
    (haa : LprogIsa.Isa.procArrArgs T = calleeAA (some c))
    (hao : LprogIsa.Isa.procOut T = calleeAO (some c))
    {pr : ProcSummary} (hc : T c.name = some pr)
    (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V) (hreg : σ.Regions sa)
    (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denoteAt Ec fuel V = some v) :
    ∃ (k : Nat) (u : LstateMF),
      (x86Isa.withProcs T).lsemFuelMemF (singletonProgM fn d.ref) k
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn },
          zf := false } = some u
      ∧ calleeBodyB σ nm c (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps)) d.outs
          body d.ref fn = true
      ∧ X86Backend.ImageAddrSim.ImgSep (frameE body sa)
        (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps))
        (FrameSlotMap.baseRF σ sa d.ps body) (X86Backend.DecodePrintedCFG.frameRsp body sa)
      ∧ (∀ X : List String, X86Backend.ImageAddrCall.ImgRelF (frameE body sa)
        (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps))
        (FrameSlotMap.baseRF σ sa d.ps body)
        (cellBody (slotRen (FrameSlotMap.slotArrR σ nm body) (renOf d.ps)) body) X
        { prog := { base := entryV σ (frameE body sa) sa (unren d.ps), lfn := fn }, zf := false }
        (entryA σ sa))
      ∧ X86Backend.DecodePrintedAddr.ACorr (X86Backend.DecodePrintedCFG.frameRsp body sa)
        (Ascent.AddrMem.evalInstrA sa (X86Backend.PhysAbiShape.leaFrame
          (-(Int.ofNat (X86Backend.LprogBytesDecode.Params.ofBody body).frame))))
        (entryA σ sa)
      ∧ (entryA σ sa).reg.lpc = 0
      ∧ (∀ f ∈ boundFacts σ nm, f.holds (entryV σ (frameE body sa) sa (unren d.ps)).reg.lvm
          (entryV σ (frameE body sa) sa (unren d.ps)).larr)
      ∧ ∀ sa' : AState,
        (∀ q A n, slotArrOf σ nm q = some (A, n) →
          ∃ arr, u.prog.base.getArr (renOf d.ps A) 64 n = some arr
            ∧ ∀ j (hj : j < n), read64 sa'.mem (cellAt (abiBase (abiReg σ) sa A) j) = arr ⟨j, hj⟩) →
        (∀ y ∈ d.outs, gpOk y = true → (frameMark (frameNames body) y).isNone = true →
          u.prog.base.reg.getW y 64 = some (sa'.regs (phys y))) →
        σ.ResultOf sa sa' (denVal t
          (Ctxt.Var.lookup (d := jasminDialect) (Γ := [t]) (t := t) .here v)) := by
  have hdT : regionCoParts σ nm body t (calleeCodeT (some (CalleeTab.one c)) r.code) r.res cert
      (some (CalleeTab.one c)) = d := by
    rw [calleeCodeT_one]
    exact hd
  have hcT : ∀ f c', (CalleeTab.one c).lookup f = some c' → (T f).isSome := by
    intro f c' h
    grind [CalleeTab.lookup_one]
  obtain ⟨k, u, hu, hcb, hrest⟩ := regionCo_bytes_tabWebs hp hr hw hg (regionFreshB_of_regionCoB hg)
    hdT hT hk haa hao hcT sa V hV hreg fuel hv
  have hl : body.getLast?.any (fun r => X86Backend.DecodePrinted.isRetB r.li_i) = true := by
    have hp := (regionCoB_callee hg).1
    simp only [X86Backend.ImageAddrCallW.printedAddrCWB, Bool.and_eq_true] at hp
    exact hp.1.1.1.2
  exact ⟨k, u, hu, calleeBodyB_of_one hcb hl, hrest⟩

end Calling

section FrameTab

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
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

/-! ### The runs from an ABI entry state and along the frame renaming -/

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

/-! ### The reference run at the gate export -/

/-- **The reference run and image facts at the gate export of a table**: the statement of
    `regionCo_bytes_tabWebs` with the gate at `regionGateExp a (some T) t w` of the webs `w` and the
    side conditions `regionFrameOkBT` of the frame renaming, at the export names
    `exportReg`. -/
theorem regionCo_bytes_tab {σ : AbiLayout} {a : AbiNames} {fn : String}
    {Γ : Ctxt jasminDialect} {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    (hp : RegionExportable p) {r0 w r : Exported}
    (hr : exportR Γ.length fn p Γ.length 0 = some r0)
    {ex : List String} {T : CalleeTab}
    (hw : regionWebs ex r0 (calleeAAT (some T)) (calleeAOT (some T)) = w)
    (hok : regionFrameOkBT σ a T t w = true) (hgx : regionGateExp a (some T) t w = r)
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
  · have hrw : r = w := by rw [← hgx]; exact regionGateExp_of_roots_nil hnil
    subst hrw
    exact regionCo_bytes_tabWebs hp hr hw hg hfr hd hT hk haa hao hc sa V hV hreg fuel hv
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
    simp [regionGateExp, regionFrameRes, hne]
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

end FrameTab

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
