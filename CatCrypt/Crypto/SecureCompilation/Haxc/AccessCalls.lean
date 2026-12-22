/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.AccessBytes
public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkStepsTyped

/-!
# The accesses of a calling body, a linked call as one step

The calling body of the bytes of the compiler on a program with calls of linked kernels runs
under the oracle of the guarded blocks of the kernels, and every instruction the body itself
executes loads and stores inside `layoutMem σ sa`. The statements follow the chain of
`LinkKeep` hop by hop, with a run with leakage under an oracle (`Callee.OracleRun`) in
place of a halting run and the clause `AccessBytes.OpAccessIn` at each instruction.

## Main definitions

* `OpStoreIn`: the store of one instruction lies in a set of bytes.
* `ByteSegA`: the byte simulation of the segments of a calling body with the access clause.

## Main statements

* `OpAccessIn.storeIn`, `oracleRun_ops`, `oracleRun_okMono`, `OracleRun.ok_of_run`: the store
  clause from the access clause, a block of instructions in a run under an oracle, weakening
  of the instruction clause, and the clause at every run under a functional oracle.
* `byteSegA_of_linked`: the segment simulation of a relocated body with the access clause.
* `accessIn_callImgW`, `steps_callImgW_access`, `oracleRun_call_access`,
  `oracleRun_of_runChain_access`: the accesses of a step of the image of a calling body, the
  steps of a segment, a linked call and a chain of segments and calls, in a run under the oracle
  with the access clause.
* `regionBack_linked_access`, `NFEntry.call_runs_access`: the calling body of the linked bytes
  runs under the oracle of the guarded blocks of its table, every instruction it executes off
  the calls loading and storing in `layoutMem σ sa`.
* `compileA_call_runs_access`: the same for the bytes of `compileA` on a module.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.AccessCalls

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard (LstateMF)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (singletonProgM)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut (RunChain Glue)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (Steps Halted atPc)
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog Params)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (FinLea LinkedProgMap)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkW (CallFactsW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.PhysAbiShape (DShape)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT (RunL BlockOk blockLeakA opLeak)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCTCall (guarded)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr redW frameP)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (posOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrLeakPhys (stepLeakA)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCellsCT (gW ArmLeaksW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallW
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind CallAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrStore (imgStores)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCallProbe (retWord entryOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
  (CalleeRun CalleeSig CalleeSpec OracleRun tracedOf runOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.SepLogic (Rng)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (AccessIn)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.CT (CTLeak DoitRegime)
open CatCrypt.Crypto.SecureCompilation.Haxc.AccessBytes (OpAccessIn)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.Hax (LinkedFn)

/-! ## 1. Runs under an oracle with an instruction clause -/

/-- The store of the instruction `i` in the state `sa`, if it has one, writes eight bytes of
    `W`. -/
def OpStoreIn (W : Set (BitVec 64)) (sa : AState) (i : JInstr 64) : Prop :=
  ∀ a, writeAddr sa i = some a → ∀ x ∈ (⟨a, 8⟩ : Rng 64), x ∈ W

/-- An instruction whose accesses lie in `M` stores in `M`: a store emits the event of its
    address. -/
theorem OpAccessIn.storeIn {M : Set (BitVec 64)} {sa : AState} {i : JInstr 64}
    (h : OpAccessIn M sa i) : OpStoreIn M sa i := by
  intro a ha x hx
  cases i <;> simp only [writeAddr, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;>
    exact h _ _ (by simp [MachineConstantTime.instrLeak, AState.view, JState.get]) x hx

/-- A run under an oracle is a run under a weaker instruction clause. -/
theorem oracleRun_okMono {r : DoitRegime} {ok ok' : AState → JInstr 64 → Prop}
    {O : Nat → CalleeRun} (hok : ∀ s i, ok s i → ok' s i) {prog : List RInstr} {pc : Nat}
    {s : AState} {t : List CTLeak} {s' : AState} (h : OracleRun r ok O prog pc s t s') :
    OracleRun r ok' O prog pc s t s' := by
  induction h with
  | ret h => grind [OracleRun.ret]
  | op h hk _ ih => grind [OracleRun.op]
  | jcc h hc _ ih => grind [OracleRun.jcc]
  | stack h hops hk _ ih => grind [OracleRun.stack, BlockOk.mono]
  | call h hk hc hkr _ ih => grind [OracleRun.call, BlockOk.mono]

/-- **A block of instructions in a run under an oracle.** If `prog` holds the instructions
    `ops` from the index `A.length` and each of them satisfies the clause in its state, a run
    from the index after the block extends to a run from the index of the block. -/
theorem oracleRun_ops {r : DoitRegime} {ok : AState → JInstr 64 → Prop} {O : Nat → CalleeRun}
    {prog : List RInstr} (B : List RInstr) :
    ∀ (ops : List (JInstr 64)) (A : List RInstr) (sa : AState) {t : List CTLeak} {sa' : AState},
      prog = A ++ ops.map RInstr.op ++ B → BlockOk ok sa ops →
      OracleRun r ok O prog (A.length + ops.length) (runBlockA sa ops) t sa' →
      OracleRun r ok O prog A.length sa (blockLeakA r sa ops ++ t) sa' := by
  intro ops
  induction ops with
  | nil =>
    intro A sa t sa' _ _ h
    simpa [blockLeakA] using h
  | cons i is ih =>
    intro A sa t sa' hp hb h
    have hp' : prog = (A ++ [RInstr.op i]) ++ is.map RInstr.op ++ B := by simp [hp]
    have hb' : BlockOk ok (evalInstrA sa i) is := by simpa [BlockOk] using hb.2
    have h' : OracleRun r ok O prog ((A ++ [RInstr.op i]).length + is.length)
        (runBlockA (evalInstrA sa i) is) t sa' := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using h
    have hr := ih (A ++ [RInstr.op i]) (evalInstrA sa i) hp' hb' h'
    have hi : prog[A.length]? = some (.op i) := by simp [hp]
    have := OracleRun.op (r := r) (ok := ok) (O := O) hi (by simpa [BlockOk] using hb.1)
      (by simpa using hr)
    simpa [blockLeakA, List.append_assoc] using this

/-- **The clause at every run under a functional oracle.** If one run from a state under an
    oracle with at most one answer at each entry state satisfies the instruction clause, so does
    every run from that state. -/
theorem OracleRun.ok_of_run {r : DoitRegime} {ok : AState → JInstr 64 → Prop}
    {O : Nat → CalleeRun}
    (hO : ∀ tg s t₁ s₁ t₂ s₂, O tg s t₁ s₁ → O tg s t₂ s₂ → t₁ = t₂ ∧ s₁ = s₂)
    {prog : List RInstr} {pc : Nat} {sa : AState} {t t' : List CTLeak} {sa' sa'' : AState}
    (h : OracleRun r ok O prog pc sa t sa')
    (h' : OracleRun r (fun _ _ => True) O prog pc sa t' sa'') :
    OracleRun r ok O prog pc sa t' sa'' := by
  induction h generalizing t' sa'' with
  | ret h =>
    cases h' with
    | ret h' => exact OracleRun.ret h
    | op h' _ _ => grind
    | jcc h' _ _ => grind
    | stack h' hops _ _ => grind [RInstr.stackOps?]
    | call h' _ _ _ _ => grind
  | op h hk _ ih =>
    cases h' with
    | ret h' => grind
    | op h' _ hr' =>
      rw [h] at h'; cases h'
      exact OracleRun.op h hk (ih hr')
    | jcc h' _ _ => grind
    | stack h' hops _ _ => grind [RInstr.stackOps?]
    | call h' _ _ _ _ => grind
  | jcc h hc _ ih =>
    cases h' with
    | ret h' => grind
    | op h' _ _ => grind
    | jcc h' hc' hr' =>
      rw [h] at h'; cases h'
      grind [OracleRun.jcc]
    | stack h' hops _ _ => grind [RInstr.stackOps?]
    | call h' _ _ _ _ => grind
  | stack h hops hk _ ih =>
    cases h' with
    | ret h' => grind [RInstr.stackOps?]
    | op h' _ _ => grind [RInstr.stackOps?]
    | jcc h' _ _ => grind [RInstr.stackOps?]
    | stack h' hops' _ hr' =>
      rw [h] at h'; cases h'
      rw [hops] at hops'; cases hops'
      exact OracleRun.stack h hops hk (ih hr')
    | call h' _ _ _ _ => grind [RInstr.stackOps?]
  | call h hk hc hkr _ ih =>
    cases h' with
    | ret h' => grind
    | op h' _ _ => grind
    | jcc h' _ _ => grind
    | stack h' hops _ _ => grind [RInstr.stackOps?]
    | call h' _ hc' _ hr' =>
      rw [h] at h'; cases h'
      obtain ⟨rfl, rfl⟩ := hO _ _ _ _ _ _ hc hc'
      exact OracleRun.call h hk hc hkr (ih hr')

/-! ## 2. The byte simulation of a calling body with the access clause -/

/-- **The byte simulation of the segments of a calling body with the access clause**, by the
    decoded program `prog` under the oracle with traces `O`: the statement of
    `ImageAddrCallW.ByteSegW` with runs under the oracle whose instructions access `M` only,
    from a step of the address machine whose stores and loads lie in `M`. -/
structure ByteSegA (frame : String → Option (BitVec 64)) (rsp : BitVec 64) (body : Lcmd)
    (M : Set (BitVec 64)) (r : DoitRegime) (O : Nat → CalleeRun) (prog : List RInstr)
    (pos : Nat → Nat) (tgt : String → Nat) (FinA : LstateA → AState → Prop) : Prop where
  /-- A step of the address machine. -/
  step : ∀ sa zf sa' zf' sA, SafeWN rsp body sa →
    stepA frame body sa zf = some (sa', zf') → ACorrW rsp sA sa → CondFlag body sA sa zf →
    CarryReq frame body sa.reg.lpc sA sa → AccessIn M frame body sa →
    ∃ sA', ACorrW rsp sA' sa' ∧ sa'.reg.lpc < body.length ∧ CondFlag body sA' sa' zf'
      ∧ CarryReq frame body sa'.reg.lpc sA' sa'
      ∧ ∀ t s'', OracleRun r (OpAccessIn M) O prog (pos sa'.reg.lpc) sA' t s'' →
          ∃ t', OracleRun r (OpAccessIn M) O prog (pos sa.reg.lpc) sA t' s''
  /-- The closing return. -/
  halt : ∀ sa sA, sa.reg.lpc + 1 = body.length → ACorr rsp sA sa →
    ∃ sA' t, OracleRun r (OpAccessIn M) O prog (pos sa.reg.lpc) sA t sA' ∧ FinA sa sA'
  /-- The index of a call. -/
  call : ∀ p bi ra t, body[p]? = some bi → bi.li_i = .Lcall ra t →
    prog[pos p]? = some (.call (tgt t.1))
  /-- The index after a call. -/
  pos_call : ∀ p bi ra t, body[p]? = some bi → bi.li_i = .Lcall ra t →
    pos (p + 1) = pos p + 1

/-- The events of the decoded instructions of one `Lopn` step of a body lie in `M`: the
    statement of `AccessBytes.stepGW_eventIn` at an instruction of `instrOKWB`, without the
    gate `printedAddrWB` of the whole body. -/
theorem lopn_eventIn {M : Set (BitVec 64)} {body : Lcmd} {rsp : BitVec 64}
    {frame : String → Option (BitVec 64)}
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    (hF : ∀ q a, frame q = some a → ∀ y ∈ (⟨a, 8⟩ : Rng 64), y ∈ M)
    (hred : ∀ y ∈ (⟨redW rsp, 8⟩ : Rng 64), y ∈ M) {s : LstateA} {zf : Bool}
    {p : LstateA × Bool} {ii : Nat} {ds : List LOperand} {o : String} {ss : List LOperand}
    (hb : body[s.reg.lpc]? = some ⟨ii, .Lopn ds o ss⟩)
    (hok : instrOKWB body (Params.ofBody body) (.Lopn ds o ss) = true)
    (hacc : AccessIn M frame body s) (hst : stepA frame body s zf = some p) :
    ∀ e ∈ gW (Params.ofBody body) rsp (.Lopn ds o ss)
      (stepLeakA (frameP (Params.ofBody body) rsp) body s zf), AccessBytes.EventIn M e := by
  intro e he
  obtain ⟨hS, hL⟩ := hacc
  unfold SepLogic.Addr.StoreIn SepLogic.Addr.stepWrites at hS
  unfold SepLogic.Addr.LoadIn SepLogic.Addr.stepReads at hL
  unfold stepA at hst
  rw [← DecodePrintedAddrLeak.stepLeakA_congr hfr] at he
  unfold stepLeakA at he
  simp only [hb] at hS hL hst he
  refine AccessBytes.gW_eventIn hok hred (fun q hq a ha => hF q a ?_) (fun hm => ?_) e he
  · rw [hfr q (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hb, hq⟩)]
    exact ha
  · simp only [tagAt_of_ne hm] at hS hL hst
    exact AccessBytes.instrLeakA_eventIn hF hst (fun R hR y hy => hS y ⟨R, hR, hy⟩)
      fun a ha y hy => hL y ⟨a, ha, hy⟩

open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (condtOfNibble_four
  condtOfNibble_five condB_e condB_ne) in
/-- A branch on the zero flag at the index `pc` is a step of a run under an oracle: the run from
    the index the flag selects extends to a run from `pc`. -/
theorem oracleRun_jcc_pol {r : DoitRegime} {ok : AState → JInstr 64 → Prop}
    {O : Nat → CalleeRun} {prog : List RInstr} {pc t : Nat} {sa : AState} {cc : String}
    {pol : Bool} (hpol : condPol cc = some pol)
    (hj : prog[pc]? = some (.jcc (LprogBytesDecode.ccNibble cc) t)) {tr : List CTLeak}
    {sa' : AState}
    (h : OracleRun r ok O prog (if sa.flags.zf.getD false = pol then t else pc + 1) sa tr sa') :
    ∃ tr', OracleRun r ok O prog pc sa tr' sa' := by
  have hf : sa.view.flagB (·.zf) = sa.flags.zf.getD false := rfl
  rcases DecodePrintedCFG.condPol_spec hpol with ⟨hn, rfl⟩ | ⟨hn, rfl⟩ <;> rw [hn] at hj
  · exact ⟨_, OracleRun.jcc hj condtOfNibble_four (by simpa [condB_e, hf] using h)⟩
  · exact ⟨_, OracleRun.jcc hj condtOfNibble_five (by simpa [condB_ne, hf] using h)⟩

open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG in
/-- **The byte simulation `ByteSegA` of a relocated body.** The statement of
    `ImageAddrCallW.byteSegW_of_linked` at a set `M` that holds the red-zone word and the
    frame words. A step is `ImageStraightCellsCT.lopn_stepW` at an `Lopn`, whose events lie in
    `M` by `AccessBytes.gW_eventIn`, placed by `oracleRun_ops`; a label, a jump and a
    conditional branch access no memory. -/
theorem byteSegA_of_linked {body : Lcmd} {ds : List DShape}
    (hF : CallFactsW body ds) {K : String → Nat} {prog : List RInstr}
    (hL : LinkedProgMap body ds K (Params.ofBody body).frame prog)
    (rsp : BitVec 64) {frame : String → Option (BitVec 64)}
    (hfr : ∀ q ∈ bodyNamesI body, frame q = frameP (Params.ofBody body) rsp q)
    {M : Set (BitVec 64)} (hred : ∀ y ∈ (⟨redW rsp, 8⟩ : Rng 64), y ∈ M)
    (hFr : ∀ q a, frame q = some a → ∀ y ∈ (⟨a, 8⟩ : Rng 64), y ∈ M)
    (r : DoitRegime) (O : Nat → CalleeRun) :
    ByteSegA frame rsp body M r O prog (posOf ds) K
      (FinLea rsp (Params.ofBody body).frame) := by
  refine ⟨fun sa zf sa' zf' sA hsafe hst hc hz hcy hacc => ?_, fun sa sA hend hc => ?_,
    fun p bi ra t hb hbi => (LprogBytesLinkW.linked_callW hF hL p bi ra t hb hbi).1,
    fun p bi ra t hb hbi => (LprogBytesLinkW.linked_callW hF hL p bi ra t hb hbi).2⟩
  · have hst0 := hst
    rw [ImageAddrFrame.stepA_congr hfr] at hst
    have hcy' := (LprogBytesLinkW.carryReq_congr hfr _ _ _).mp hcy
    cases hb : body[sa.reg.lpc]? with
    | none => simp [stepA, hb] at hst
    | some bi =>
      obtain ⟨hk, hbk⟩ := List.getElem?_eq_some_iff.mp hb
      have hkn : sa.reg.lpc + 1 < body.length := by
        by_contra hn
        have e : sa.reg.lpc = body.length - 1 := by omega
        have h1 := hF.last
        rw [(List.getElem?_eq_some_iff.mp (e ▸ hb)).2] at h1
        obtain ⟨ii, li⟩ := bi
        simp only at h1
        subst h1
        simp [stepA, hb] at hst
      obtain ⟨hl, hsh⟩ := shapesOf_spec (Params.ofBody body) body ds hF.shapes
      have hks : sa.reg.lpc < ds.length := by omega
      have hshk := hsh _ hk hks
      obtain ⟨ii, li⟩ := bi
      cases li with
      | Lopn dd o ss =>
        have hok : instrOKWB body (Params.ofBody body) (.Lopn dd o ss) = true := by
          rcases hF.instr sa.reg.lpc hkn with h | h
          · rw [hbk] at h
            simp [LprogBytes.remoteSym] at h
          · rw [hbk] at h
            exact h
        obtain ⟨js, hops, hpc', hc', hz', hcy2, hleak⟩ :=
          ImageStraightCellsCT.lopn_stepW hF.toCW2 rsp
          (ImageStraightCellsCT.armLeaksW (Params.ofBody body) rsp) hk hkn hks hbk sA sa zf rfl hc
          hcy' hsafe sa' zf'
          (fun hn => hz _ (List.getElem?_eq_getElem hk)
            (isCondB_of_needB_old hF.cond (List.getElem?_eq_getElem hk) hn)) hst
        have hev : ∀ e ∈ blockLeakA .doitm sA js, AccessBytes.EventIn M e := by
          rw [hleak]
          exact lopn_eventIn hfr hFr hred hb hok hacc hst0
        have hbo := AccessBytes.blockOk_of_events (r := .doitm) js sA hev
        rw [hbk] at hshk
        obtain ⟨hblk, hn⟩ := blkOf_lopn (body := body) (shs := ds) hshk
        have hpos : posOf ds (sa.reg.lpc + 1) = posOf ds sa.reg.lpc + js.length := by
          rw [posOf_succ ds _ hks, hn, hops]
        obtain ⟨A, B, hsplit, hA⟩ := hL.blk sa.reg.lpc hk hks (by rw [hbk]; trivial)
        have hprog : prog = A ++ js.map RInstr.op ++ B := by rw [hsplit, hblk, hops]
        refine ⟨aMachine.runBlock sA js, hc', by omega, fun bi hb' hcnd => ?_,
          (LprogBytesLinkW.carryReq_congr hfr _ _ _).mpr (by rw [hpc']; exact hcy2),
          fun t s'' hr => ?_⟩
        · rw [hpc'] at hb'
          exact hz' (needB_of_isCondB hb' hcnd)
        · rw [hpc', hpos] at hr
          have hr' : OracleRun r (OpAccessIn M) O prog (A.length + js.length)
              (runBlockA sA js) t s'' := by
            have he : ∀ (is : List (JInstr 64)) (s : AState),
                aMachine.runBlock s is = runBlockA s is := by
              intro is
              induction is with
              | nil => intro s; rfl
              | cons i is ih => intro s; exact ih _
            rw [hA, ← he]
            exact hr
          have := oracleRun_ops B js A sA hprog hbo hr'
          rw [hA] at this
          exact ⟨_, this⟩
      | Llabel kd l =>
        have hstep : stepA frame body sa zf = some (sa.setLpc (sa.reg.lpc + 1), zf) := by
          simp [stepA, hb]
        have hstep' : stepA (frameP (Params.ofBody body) rsp) body sa zf
            = some (sa.setLpc (sa.reg.lpc + 1), zf) := by
          rw [← ImageAddrFrame.stepA_congr hfr]
          exact hstep
        rw [hstep'] at hst
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
        have hsk : ds[sa.reg.lpc] = .one .skip := by
          rw [hbk] at hshk
          simp [DecodeGen.shapeOf] at hshk
          exact hshk.symm
        have hpos : posOf ds (sa.reg.lpc + 1) = posOf ds sa.reg.lpc := by
          rw [posOf_succ ds _ hks, hsk]
          simp [nOf]
        have hskip : skipStB (LinstrR.Llabel kd l) = false := rfl
        refine ⟨sA, acorrW_setLpc hc _, hkn, fun bi hb' hcnd => ?_,
          no_carryReqC2 hF.toCW2 hkn (fun ii' d a' s'' c' h => by rw [hb] at h; simp at h) _ _ _
            (cfReq_succ_of_not_lopn hb (by simp) _ _),
          fun t s'' hr => ⟨t, ?_⟩⟩
        · have hn := cmp_of_needB_succ hF.toCW2.cond hb hskip (needB_of_isCondB hb' hcnd)
          simp [DecodePrintedAddr.classifyA, DecodePrinted.classify] at hn
        · have e : (sa.setLpc (sa.reg.lpc + 1)).reg.lpc = sa.reg.lpc + 1 := rfl
          rw [e, hpos] at hr
          exact hr
      | Lcond c l =>
        cases c with
        | reg cc =>
          have hok : instrOKWB body (Params.ofBody body) (.Lcond (.reg cc) l) = true := by
            rcases hF.instr sa.reg.lpc hkn with h | h
            · rw [hbk] at h
              simp [LprogBytes.remoteSym] at h
            · rw [hbk] at h
              exact h
          have hblkOK := LprogBytesLinkW.blkOK_of_instrOKWB hok
          simp only [instrOKWB, Bool.and_eq_true, Option.isSome_iff_exists] at hok
          obtain ⟨⟨pol, hpol⟩, ⟨p, hp⟩⟩ := hok
          obtain ⟨hpl, hlabp, -⟩ := labelAt_spec hp
          have hsk : ds[sa.reg.lpc] = .one (.jcc (LprogBytesDecode.ccNibble cc) l) := by
            rw [hbk] at hshk
            simp [DecodeGen.shapeOf] at hshk
            exact hshk.symm
          obtain ⟨A, B, hsplit, hA⟩ := hL.blk sa.reg.lpc hk hks (by rw [hbk]; exact hblkOK)
          have hj : prog[posOf ds sa.reg.lpc]? = some (.jcc (LprogBytesDecode.ccNibble cc)
              (posOf ds p)) := by
            rw [hsplit, hsk, ← hA, List.append_assoc, List.getElem?_append_right (by omega)]
            simp [blkOf, hp]
          have hzf : sA.flags.zf.getD false = zf := hz _ hb rfl
          have hskip : skipStB (LinstrR.Lcond (.reg cc) l) = false := rfl
          by_cases hzp : zf = pol
          · have hstep : stepA (frameP (Params.ofBody body) rsp) body sa zf
                = some (sa.setLpc p, zf) := by
              simp [stepA, hb, hpol, hzp, hp]
            rw [hstep] at hst
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
            refine ⟨sA, acorrW_setLpc hc _, hpl, fun bi hb' hcnd => ?_, ?_, fun t s'' hr => ?_⟩
            · rw [show (sa.setLpc p).reg.lpc = p from rfl,
                List.getElem?_eq_getElem hpl] at hb'
              rw [← Option.some.inj hb'] at hcnd
              simp [isLabelB] at hlabp
              cases hh : (body[p]'hpl).li_i <;> simp_all [isCondB]
            · rcases hbp : body[p]'hpl with ⟨ip, lp⟩
              rw [hbp] at hlabp
              cases lp with
              | Llabel kp l' =>
                exact carryReq_label (k := p) (by rw [List.getElem?_eq_getElem hpl, hbp]) _ _ _
              | _ => simp [isLabelB] at hlabp
            · exact oracleRun_jcc_pol hpol hj (by rw [hzf, ite_eq_left hzp]; exact hr)
          · have hstep : stepA (frameP (Params.ofBody body) rsp) body sa zf
                = some (sa.setLpc (sa.reg.lpc + 1), zf) := by
              simp [stepA, hb, hpol, hzp]
            rw [hstep] at hst
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hst)
            have hpos : posOf ds (sa.reg.lpc + 1) = posOf ds sa.reg.lpc + 1 := by
              rw [posOf_succ ds _ hks, hsk]
              simp [nOf]
            refine ⟨sA, acorrW_setLpc hc _, hkn, fun bi hb' hcnd => ?_,
              no_carryReqC2 hF.toCW2 hkn (fun ii' d a' s'' c' h => by rw [hb] at h; simp at h)
                _ _ _ (cfReq_succ_of_not_lopn hb (by simp) _ _), fun t s'' hr => ?_⟩
            · have hn := cmp_of_needB_succ hF.toCW2.cond hb hskip (needB_of_isCondB hb' hcnd)
              simp [DecodePrintedAddr.classifyA, DecodePrinted.classify] at hn
            · exact oracleRun_jcc_pol hpol hj (by rw [hzf, ite_eq_right hzp, ← hpos]; exact hr)
        | _ => simp [stepA, hb] at hst
      | _ => simp [stepA, hb] at hst
  · have e : sa.reg.lpc = body.length - 1 := by omega
    have h1 := hL.fin.1
    have h2 := hL.fin.2
    rw [← e] at h1 h2
    refine ⟨_, _, OracleRun.op h1 ?_ (OracleRun.ret h2), sA, hc, rfl⟩
    intro b o hm
    simp [PhysAbiShape.leaFrame, MachineConstantTime.instrLeak] at hm

/-! ## 3. The segment simulation and the calls with the access clause -/

section Image

open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSimWCond
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemChecked (evalInstrPMemFk)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard

variable {frame : String → Option (BitVec 64)} {slotArr : String → Option (String × Nat)}
  {base : String → BitVec 64} {rsp : BitVec 64} {body : Lcmd}

/-- **The accesses of one step of the image of a calling body, off the calls**, lie in the
    frame words and the array words `imgStores`: the loads and the stores of
    `LinkKeep.storeIn_callImgW`. -/
theorem accessIn_callImgW (hsep : ImgSep frame slotArr base rsp)
    (hgate : imgGateCBW frame slotArr body = true) (P : LprogM) {s t : LstateMF} {sa : LstateA}
    {zf : Bool} (hrel : ImgRelW frame slotArr base body s sa zf)
    (hinv : CidxInv slotArr base body s) {bi : Linstr} (hb : body[sa.reg.lpc]? = some bi)
    (hlt : sa.reg.lpc < body.length - 1) (hnc : ∀ ra tg, bi.li_i ≠ .Lcall ra tg)
    (hstep : evalInstrPMemFk true P (imgInstr slotArr body sa.reg.lpc bi.li_i) s = some t) :
    AccessIn (imgStores frame slotArr base) frame body sa := by
  refine ⟨storeIn_callImgW hsep hgate P hrel hinv hb hlt hnc hstep, ?_⟩
  have hG := imgGateW_of_imgGateCBW hgate
  by_cases hX : exemptCW frame slotArr body sa.reg.lpc
  · simp only [exemptCW, hb, Option.any_some, Bool.or_eq_true] at hX
    rcases hX with hr | harm
    · cases hx : bi.li_i with
      | Lcall ra t => exact absurd hx (hnc ra t)
      | _ => rw [hx] at hr; simp [remoteCallB] at hr
    simp only [cidxArmCW, Bool.and_eq_true] at harm
    obtain ⟨A, n, idx, v, -, -, hst, -⟩ := cidxArmB_spec harm.1
    have he := hstep
    rw [imgInstr_cellIdxStore slotArr hst] at he
    obtain ⟨c, D, w, hx, hcp, hw, -, hD⟩ := cidxStore_addr P hrel hinv hb harm.1 hst he
    have hcl : cellA? bi.li_i = some (.st D 0 v) := by
      rw [hx]
      simp [cellA?, hcp, LprogAsmPrinter.untagCaret_of_caret_free
        (by decide : '^' ∉ "MOV:64".toList)]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hac, _⟩ :=
      cellIdxStore?_spec hst
    obtain ⟨q, -, hq, -⟩ := ImageAddrSim.accArr_spec hac
    refine (ImageAddrStore.accessIn_of_cases hb ImageAddrStore.frame_mem_imgStores
      (fun b i sc p vi h => ?_) (fun b off p h hp => ?_) (fun b m z p h => ?_)
      (fun d b u j p h => ?_)).2
    · rcases h with ⟨_, _, _, -, h⟩ | ⟨_, _, -, h⟩ <;> rw [hx] at h <;> simp at h
    · rcases h with ⟨u, h⟩ | ⟨u, h⟩ <;> rw [hcl] at h <;> cases h
      rw [hD] at hp
      cases hp
      simpa [cellAt] using
        ImageAddrStore.cell_mem_imgStores (frame := frame) (base := base) hq hw
    · obtain ⟨_, -, h⟩ := h
      rw [hx] at h
      simp at h
    · obtain ⟨_, -, h⟩ := h
      rw [hx] at h
      simp at h
  · have hg := hG.instr _ _ hb (by omega) hX
    refine (ImageAddrStore.accessIn_of_cases hb ImageAddrStore.frame_mem_imgStores
      (fun b i sc p vi h hp hv => ?_) (fun b off p h _ => ?_) (fun b m z p h hp => ?_)
      (fun d b u j p h hp => ?_)).2
    · exact ImageAddrStore.idx_mem_of_imgStepWG hsep hG P hrel hb hlt hX hstep h hp hv
    · rcases h with ⟨u, h⟩ | ⟨u, h⟩
      · exact absurd h (cellSt_of_gateAtW hg b off u)
      · exact absurd h (cellLd_of_gateAtW hg u b off)
    · exact ImageAddrStore.zarr_mem_of_imgStepWG hsep hG hrel hb hlt hX h hp
    · exact ImageAddrStore.simm_mem_of_imgStepWG hsep hG hrel hb hlt hX h hp

/-- **The steps of a segment, with the bound on the position.** The statement of
    `steps_callImgW_access` with the conclusion that the reached position of the address machine
    lies in the body when the start does. -/
theorem steps_callImgW_access_len (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {M : Set (BitVec 64)} {r : DoitRegime} {O : Nat → CalleeRun} {prog : List RInstr}
    {pos : Nat → Nat} {tgt : String → Nat} {FinA : LstateA → AState → Prop}
    (hbytes : ByteSegA frame rsp body M r O prog pos tgt FinA)
    (hM : imgStores frame slotArr base ⊆ M)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (site : Nat → String × List String) (fn : String) :
    ∀ (n : Nat) (s u : LstateMF) (sa : LstateA) (zf : Bool) (sA : AState),
      SegStW frame slotArr base rsp body fn s sa zf sA →
      Steps I (singletonProgM fn (callImg slotArr site body)) n s u →
      sa.reg.lpc < body.length →
      ∃ sa' zf' sA', SegStW frame slotArr base rsp body fn u sa' zf' sA' ∧ sa'.reg.lpc < body.length
        ∧ ∀ t s'', OracleRun r (OpAccessIn M) O prog (pos sa'.reg.lpc) sA' t s'' →
            ∃ t', OracleRun r (OpAccessIn M) O prog (pos sa.reg.lpc) sA t' s''
  | 0, s, u, sa, zf, sA, hst, h, hlen => by
      have hsu : s = u := Option.some.inj h
      subst hsu
      exact ⟨sa, zf, sA, hst, hlen, fun t s'' hr => ⟨t, hr⟩⟩
  | n + 1, s, u, sa, zf, sA, hst, h, _ => by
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
        have hacc1 : AccessIn M frame body sa :=
          ⟨fun x hx => hM (((accessIn_callImgW hsep hgate _ hrel hst.inv hb hlt hnc hck).1) x hx),
            fun x hx => hM (((accessIn_callImgW hsep hgate _ hrel hst.inv hb hlt hnc hck).2) x hx)⟩
        obtain ⟨sA1, hA1, hl1, hz1, hcy1, hk1⟩ :=
          hbytes.step sa s.zf sa1 c.zf sA ⟨hsl, hw, hcs, hst.narrow⟩ hst1 hst.corr hst.cond
            hst.carry hacc1
        rcases hcase with ⟨hrel1, hinv1⟩
          | ⟨⟨bp, ii, l, hbp, hlb⟩, -, hsl1, sa2, hst2, hrel2, hinv2⟩
        · obtain ⟨sa', zf', sA', hst', hlz, hk⟩ :=
            steps_callImgW_access_len hsep hphys hgate hsites hbytes hM hI site fn n c u sa1
              c.zf sA1 ⟨hfn1, hrel1, hinv1, hA1, hz1, hcy1, hn1⟩ h hl1
          exact ⟨sa', zf', sA', hst', hlz, fun t s'' hr => by
            obtain ⟨t1, h1⟩ := hk t s'' hr
            exact hk1 t1 s'' h1⟩
        · obtain ⟨hw1, hcs1⟩ := safeAt_label (rsp := rsp) hbp hlb
          obtain ⟨sA2, hA2, hl2, hz2, hcy2, hk2⟩ :=
            hbytes.step sa1 c.zf sa2 c.zf sA1 ⟨hsl1, hw1, hcs1, hn1⟩ hst2 hA1 hz1 hcy1
              (ImageAddrStore.accessIn_of_label hbp hlb)
          obtain ⟨sa', zf', sA', hst', hlz, hk⟩ :=
            steps_callImgW_access_len hsep hphys hgate hsites hbytes hM hI site fn n c u sa2
              c.zf sA2 ⟨hfn1, hrel2, hinv2, hA2, hz2, hcy2, narrowInv_step hn1 hst2⟩ h hl2
          exact ⟨sa', zf', sA', hst', hlz, fun t s'' hr => by
            obtain ⟨t1, h1⟩ := hk t s'' hr
            obtain ⟨t2, h2⟩ := hk2 t1 s'' h1
            exact hk1 t2 s'' h2⟩


/-- **The steps of a segment extend a run under the oracle with the access clause**: the
    statement of `LinkKeep.steps_callImgW_keep` at the byte simulation `ByteSegA`, for a set
    `M` that holds `imgStores`. -/
theorem steps_callImgW_access (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    {M : Set (BitVec 64)} {r : DoitRegime} {O : Nat → CalleeRun} {prog : List RInstr}
    {pos : Nat → Nat} {tgt : String → Nat} {FinA : LstateA → AState → Prop}
    (hbytes : ByteSegA frame rsp body M r O prog pos tgt FinA)
    (hM : imgStores frame slotArr base ⊆ M)
    {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (site : Nat → String × List String) (fn : String) :
    ∀ (n : Nat) (s u : LstateMF) (sa : LstateA) (zf : Bool) (sA : AState),
      SegStW frame slotArr base rsp body fn s sa zf sA →
      Steps I (singletonProgM fn (callImg slotArr site body)) n s u →
      ∃ sa' zf' sA', SegStW frame slotArr base rsp body fn u sa' zf' sA'
        ∧ ∀ t s'', OracleRun r (OpAccessIn M) O prog (pos sa'.reg.lpc) sA' t s'' →
            ∃ t', OracleRun r (OpAccessIn M) O prog (pos sa.reg.lpc) sA t' s''
  | 0, s, u, sa, zf, sA, hst, h => by
      have hsu : s = u := Option.some.inj h
      subst hsu
      exact ⟨sa, zf, sA, hst, fun t s'' hr => ⟨t, hr⟩⟩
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
        have hacc1 : AccessIn M frame body sa :=
          ⟨fun x hx => hM (((accessIn_callImgW hsep hgate _ hrel hst.inv hb hlt hnc hck).1) x hx),
            fun x hx => hM (((accessIn_callImgW hsep hgate _ hrel hst.inv hb hlt hnc hck).2) x hx)⟩
        obtain ⟨sA1, hA1, -, hz1, hcy1, hk1⟩ :=
          hbytes.step sa s.zf sa1 c.zf sA ⟨hsl, hw, hcs, hst.narrow⟩ hst1 hst.corr hst.cond
            hst.carry hacc1
        rcases hcase with ⟨hrel1, hinv1⟩
          | ⟨⟨bp, ii, l, hbp, hlb⟩, -, hsl1, sa2, hst2, hrel2, hinv2⟩
        · obtain ⟨sa', zf', sA', hst', hk⟩ :=
            steps_callImgW_access hsep hphys hgate hsites hbytes hM hI site fn n c u sa1
              c.zf sA1 ⟨hfn1, hrel1, hinv1, hA1, hz1, hcy1, hn1⟩ h
          exact ⟨sa', zf', sA', hst', fun t s'' hr => by
            obtain ⟨t1, h1⟩ := hk t s'' hr
            exact hk1 t1 s'' h1⟩
        · obtain ⟨hw1, hcs1⟩ := safeAt_label (rsp := rsp) hbp hlb
          obtain ⟨sA2, hA2, -, hz2, hcy2, hk2⟩ :=
            hbytes.step sa1 c.zf sa2 c.zf sA1 ⟨hsl1, hw1, hcs1, hn1⟩ hst2 hA1 hz1 hcy1
              (ImageAddrStore.accessIn_of_label hbp hlb)
          obtain ⟨sa', zf', sA', hst', hk⟩ :=
            steps_callImgW_access hsep hphys hgate hsites hbytes hM hI site fn n c u sa2
              c.zf sA2 ⟨hfn1, hrel2, hinv2, hA2, hz2, hcy2, narrowInv_step hn1 hst2⟩ h
          exact ⟨sa', zf', sA', hst', fun t s'' hr => by
            obtain ⟨t1, h1⟩ := hk t s'' hr
            obtain ⟨t2, h2⟩ := hk2 t1 s'' h1
            exact hk1 t2 s'' h2⟩

/-- **A linked call in a run under the oracle with the access clause.** The statement of
    `LinkKeep.haltsO_call_keep`: the instructions `callOps` and `retOps` around the call
    access the return word only, and the oracle answers the call at an entry state that
    satisfies the precondition of the callee. -/
theorem oracleRun_call_access {X : CalleeRun} {c : CalleeSig} (hX : CalleeSpec X c)
    {E E' : List String} {u v : LstateMF} {sa : LstateA}
    (hI : ImgRelF frame slotArr base body E u sa)
    (hst : SiteStep frame slotArr base rsp body X c E E' u v)
    {sA : AState} (hc : ACorr rsp sA sa)
    (hcall' : ∃ bi ra t, body[sa.reg.lpc]? = some bi ∧ bi.li_i = .Lcall ra t)
    {prog : List RInstr} {pc tgt : Nat} (hcall : prog[pc]? = some (.call tgt))
    {r : DoitRegime} {O : Nat → CalleeRun}
    (hO : ∀ s tr s', c.pre s → X s tr s' → O tgt s tr s')
    {M : Set (BitVec 64)} (hret : ∀ x, InRange8 (retWord sA) x → x ∈ M) :
    ∃ sA' sa', sa'.reg.lpc = sa.reg.lpc + 1 ∧ ACorr rsp sA' sa'
      ∧ ImgRelF frame slotArr base body E' v sa'
      ∧ ∀ t s'', OracleRun r (OpAccessIn M) O prog (pc + 1) sA' t s'' →
          ∃ t', OracleRun r (OpAccessIn M) O prog pc sA t' s'' := by
  obtain ⟨dst, r', rfl, hres, hsub⟩ := hst
  obtain ⟨u', zf, hag, hrel⟩ := hI
  obtain ⟨hpre, hall⟩ := hres u' hag sa zf sA hrel hc hcall' (pc + 1)
  obtain ⟨t, sc, hrun⟩ := hX.halts _ hpre
  obtain ⟨sa', hpc, hA, w, zf', hag2, hrel2⟩ := hall t sc hrun
  have hok : BlockOk (OpAccessIn M) sA (LprogBytesDecode.callOps (pc + 1)) := by
    have hr : (evalInstrA sA (.lea "%rsp" "%rsp" "%rsp" 0 (-8))).regs "%rsp" = retWord sA := by
      simp [retWord, evalInstrA, evalInstr, JState.setReg, JState.get, x86_LEA, AState.view]
    simp only [BlockOk, LprogBytesDecode.callOps, OpAccessIn, and_true]
    refine ⟨fun b o h => ?_, fun b o h => ?_⟩
    · simp only [MachineConstantTime.instrLeak, List.not_mem_nil] at h
    · simp only [MachineConstantTime.instrLeak, List.mem_singleton,
        MachineConstantTime.MLeak.mem.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      intro x hx
      have h0 : BitVec.ofInt 64 0 = 0 := by simp
      have h1 : retWord sA + 0 = retWord sA := by simp
      rw [hr, h0, h1] at hx
      exact hret x hx
  have hokr : BlockOk (OpAccessIn M) sc LprogBytesDecode.retOps := by
    simp [BlockOk, LprogBytesDecode.retOps, OpAccessIn, MachineConstantTime.instrLeak]
  exact ⟨_, sa', hpc, hA, ⟨w, zf', ((hag.retRes dst r').trans hag2).mono hsub, hrel2⟩,
    fun t' s'' hr => ⟨_, OracleRun.call hcall hok (hO _ t _ hpre hrun) hokr hr⟩⟩

/-- **A chain of segments and calls runs under the oracle with the access clause and
    restores the frame.** The statement of `LinkKeep.haltsO_of_runChain_keep` at the byte
    simulation `ByteSegA`: the footprint of a callee is no access of the caller, so `M`
    holds the red-zone word, the return word of a call and `imgStores` only. -/
theorem oracleRun_of_runChain_access (hsep : ImgSep frame slotArr base rsp)
    (hphys : physImgB slotArr body = true)
    (hgate : imgGateCBW frame slotArr body = true) (hsites : callSitesB slotArr body = true)
    (hcarry : ∀ k, k < body.length → X86Backend.DecodePrintedAddrW.carryPrevB body k = true)
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hX : ∀ f, CalledIn body f → CalleeSpec (X f) (c f))
    {M : Set (BitVec 64)} {r : DoitRegime} {O : Nat → CalleeRun}
    {prog : List RInstr} {pos : Nat → Nat} {tgt : String → Nat}
    (hCall : ∀ f, CalledIn body f → ∀ s tr s', (c f).pre s → X f s tr s' → O (tgt f) s tr s')
    {D : DeadTab}
    (hbits : bitsDeadB frame D body = true)
    (hflags : callFlagsB D body = true) (hcond : condLiveB D body = true)
    {T : LprogIsa.ProcTable} {fn : String} {site : Nat → String × List String} {I : LprogIsa.Isa}
    (hI : ∀ P i s t, I.step P i s = some t → evalInstrPMemFk true P i s = some t)
    (hD : DeadSteps D I (singletonProgM fn (callImg slotArr site body))) {F : Nat}
    (hbytes : ByteSegA frame rsp body M r O prog pos tgt (FinLea rsp F))
    (hStep : ∀ p u v, Glue T (singletonProgM fn (callImg slotArr site body)) p u v →
      u.prog.base.reg.lpc = p → ∀ bi ra f l, body[p]? = some bi → bi.li_i = .Lcall ra (f, l) →
      SiteStep frame slotArr base rsp body (X f) (c f) (D.dead p) (D.dead (p + 1)) u v)
    (hred : ∀ x, InRange8 (redW rsp) x → x ∈ M)
    (hret : ∀ x, InRange8 (rsp + BitVec.ofInt 64 (-8)) x → x ∈ M)
    (hM : imgStores frame slotArr base ⊆ M)
    {s t : LstateMF}
    (hch : RunChain I T (singletonProgM fn (callImg slotArr site body)) s t) :
    ∀ sa sA, s.prog.lfn = fn → sa.reg.lpc < body.length →
      liveW D slotArr body sa.reg.lpc = false →
      ImgRelF frame slotArr base body (D.dead sa.reg.lpc) s sa → ACorr rsp sA sa →
      ∃ sA' tr, OracleRun r (OpAccessIn M) O prog (pos sa.reg.lpc) sA tr sA'
        ∧ sA'.regs "%rsp" = rsp + BitVec.ofInt 64 (Int.ofNat F) := by
  have _ := hred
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
    obtain ⟨sa', zf', sA', hst', hlen', hk⟩ := steps_callImgW_access_len hsep hphys hgate hsites
      hbytes hM hI site fn n s' t' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn' hlen
    have hend : sa'.reg.lpc + 1 = body.length := by
      have hh : findInstrMem (singletonProgM fn (callImg slotArr site body)) t'.prog
          = none := hhalt'
      rw [X86Backend.OwnedLprogTV.findInstrMem_single hst'.lfn, List.getElem?_eq_none_iff,
        callImg_length, ← hst'.rel.pc] at hh
      omega
    have hpe : sa'.reg.lpc = body.length - 1 := by omega
    obtain ⟨-, hA2⟩ := imgRelF_of_imgRelW
      (E := D.dead (body.length - 1)) hst'.rel hst'.corr (by rw [hpe]; exact bitsDeadB_last hbits)
    obtain ⟨sA'', t'', hrun, sB, hB, rfl⟩ := hbytes.halt (widenS sA' sa') sA' hend hA2
    obtain ⟨t3, h3⟩ := hk _ _ hrun
    refine ⟨_, t3, h3, ?_⟩
    rw [(X86Backend.DecodePrinted.evalInstrA_leaFrame sB _).1, ite_eq_left rfl, hB.sp]
  | @call s u v t p hseg hcall _ ih =>
    intro sa sA hfn hlen hL hI0 hA
    obtain ⟨s', zf, hag, hrel⟩ := deadAgree_of_imgRelF (liveW_false_spec hL).1 hI0
    obtain ⟨n, hn, hat, i, hi, hproc⟩ := hseg
    obtain ⟨u', hn', hagu⟩ := hD n s s' u hag hn
    have hfn' : s'.prog.lfn = fn := hag.off.fn.symm.trans hfn
    obtain ⟨sa', zf', sA', hst', hk⟩ := steps_callImgW_access hsep hphys hgate hsites hbytes hM hI
      site fn n s' u' sa zf sA (segStW_start hcond hfn' hL hrel hA) hn'
    have hpu : u.prog.base.reg.lpc = p := hat.2
    have hpa : sa'.reg.lpc = p := hst'.rel.pc.trans (hagu.off.pc.symm.trans hpu)
    have hi' : (callImg slotArr site body)[p]? = some i := hi
    have hp : p < body.length - 1 := by
      have := (List.getElem?_eq_some_iff.mp hi').1
      rwa [callImg_length] at this
    obtain ⟨bi, hb⟩ : ∃ bi, body[p]? = some bi := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨ra, f, l, hbi⟩ : ∃ ra f l, bi.li_i = .Lcall ra (f, l) := by
      by_contra hne
      have hnc : ∀ ra t, bi.li_i ≠ .Lcall ra t := fun ra t e => hne ⟨ra, t.1, t.2, e⟩
      rw [callImg_getElem?_of_ne slotArr site hb (fun f l => hnc none (f, l)),
        virtImg_getElem?, List.getElem?_dropLast, ite_eq_left hp, hb, Option.map_some] at hi'
      obtain rfl := Option.some.inj hi'
      have hsh := callSitesB_other hsites hb hp hnc
      simp [LprogCallCut.isProcB, LprogIsa.procCall?, hsh] at hproc
    have hprog : prog[pos p]? = some (.call (tgt f)) := hbytes.call p bi ra (f, l) hb hbi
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
    obtain ⟨sA2, sa2, hpc2, hc2, hI2, hcont⟩ :=
      oracleRun_call_access (hX f hin) hI1 hst hA2 ⟨bi, ra, (f, l), hb, hbi⟩ hprog (hCall f hin)
        (M := M) (fun x hx => hret x (by rwa [retWord, hA2.sp] at hx))
    have hpc2' : sa2.reg.lpc = sa'.reg.lpc + 1 := hpc2
    obtain ⟨sAF, tr, hrun, hspF⟩ := ih sa2 sA2 hfv
      (by rw [hpc2']; exact lt_of_call_imgGateCBW hgate _ _ _ _ hb hbi)
      (by rw [hpc2']; exact liveW_succ_call hflags hcarry hb hbi)
      (by rw [hpc2']; exact hI2) hc2
    rw [hpc2', hbytes.pos_call _ bi ra _ hb hbi] at hrun
    obtain ⟨t3, h3⟩ := hcont _ _ hrun
    obtain ⟨t4, h4⟩ := hk _ _ h3
    exact ⟨sAF, t4, h4, hspF⟩

end Image

/-! ## 4. The calling body of the bytes of the compiler -/

section Back

open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (ProcTable)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (HaltsC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (regionProg regionCode)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeep

/-- **The calling body of the linked bytes runs under the oracle with the access clause.**
    Under the hypotheses of `LinkKeep.regionBack_linked_keep_at`, the bytes decode to a caller
    `pc` followed by the region of the blocks of `T`, and `pc` runs from index `0` under the
    oracle of the blocks guarded by the preconditions of the interfaces `(kind f).sig`, every
    instruction it executes loading and storing in `layoutMem σ sa`, to a state with the stack
    register of `sa`. The set-up is `LinkKeep.regionBack_linked_setup`; the chain is
    `oracleRun_of_runChain_access` at `byteSegA_of_linked`. -/
theorem regionBack_linked_access {σ : AbiLayout} {a : AbiNames}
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
    (r : DoitRegime) (sa : AState) (V : Ctxt.Valuation Γ) (hV : AbiValOf σ sa V)
    (hreg : σ.Regions sa) (fuel : Nat) {v : Ctxt.Valuation (d := jasminDialect) [t]}
    (hv : p.denoteAt Ec fuel V = some v) :
    ∃ pc tr sa', decodeLprog bytes = some (pc ++ shiftProg pc.length
        (regionProg (T.regionEntries q)))
      ∧ OracleRun r (OpAccessIn (layoutMem σ sa))
          (tracedOf T.names (fun f => pc.length + T.entryIdx (T.symPos f))
            (fun f => guarded (kind f).sig (runOf ctRegime (regionCode (T.regionEntries q) f))))
          pc 0 sa tr sa'
      ∧ sa'.regs "%rsp" = sa.regs "%rsp" := by
  obtain ⟨b, d, sl, D, ds, prog, fuel', t', hdec, hsep, hphys, hgateW, hok, hDt, hCF, hLk, hmem,
    hspec, hbits, hsit, hdead', hS, hOk, hMi, hfrok, himgrun, hpc0, hbne, hLv, hrelF, hacorr, hRB,
    hp0, hlen0, -⟩ := regionBack_linked_setup h hcf hT0 hdecq hK hT hwo hTc sa V hV hreg fuel hv
  obtain ⟨sA', tr, hrun, hsp⟩ := oracleRun_of_runChain_access hsep hphys hgateW hok.callSites
    hCF.carry (fun f hf => CalleeKind.calleeSpec_of_spec (hspec f hf))
    (O := tracedOf T.names (fun f => prog.length + T.entryIdx (T.symPos f))
      (fun f => guarded (kind f).sig (runOf ctRegime
        (X86Backend.LprogBytesLinkReloc.regionCode (T.regionEntries q) f))))
    (fun f hf _ tr _ hpre hx => ⟨f, hmem f hf, rfl, hpre, hx⟩)
    hbits (hDt ▸ hok.flags) (hDt ▸ hok.condLive) X86Backend.CheckedIsaCall.x86IsaK_checked
    (hDt ▸ X86Backend.CheckedIsaCall.deadSteps_x86K hok.deadSeg)
    (byteSegA_of_linked hCF hLk _ (fun q hq => X86Backend.ImageAddrFrame.frameIn_eq q hq)
      (fun x hx => Or.inl (mem_wordsLocs (redW_mem_frameWords hfrok sa) hx))
      (fun q a' hq y hy => by
        obtain ⟨hqn, o, ho, rfl⟩ := X86Backend.ImageAddrFrame.frameIn_some hq
        exact Or.inl (mem_wordsLocs ⟨o - (X86Backend.LprogBytesDecode.Params.ofBody b).frame,
          (X86Backend.ImageAddrFrame.frameOkB_range hfrok hqn ho).1,
          (X86Backend.ImageAddrFrame.frameOkB_range hfrok hqn ho).2, rfl⟩ hy)) r _)
    (fun p _ _ hglue hpc bi ra f l hb hbi =>
      CalleeKind.siteStep hsep hphys (hspec f ⟨p, bi, ra, l, hb, hbi⟩) hS
        (hOk f ⟨p, bi, ra, l, hb, hbi⟩) ⟨bi, ra, l, hb, hbi⟩
        (X86Backend.ImageAddrCall.callDeadSymB_spec hdead' hb hbi).1
        (X86Backend.ImageAddrCall.callDeadSymB_spec hdead' hb hbi).2 hsit
        (by simp only [callSymAt_eq_some.mpr ⟨bi, ra, l, hb, hbi⟩, Option.getD_some])
        hpc hglue)
    (fun x hx => Or.inl (mem_wordsLocs (redW_mem_frameWords hfrok sa) hx))
    (fun x hx => callStack_mem_layoutMem hok.stackRoom sa (.inl hx)) hMi
    (VIR.LprogCallCut.runChain_of_run _ PT _ fuel' _ t' himgrun)
    (X86Backend.ImageAddrRoute.entryA σ sa) _ rfl
    (by rw [hpc0]; exact List.length_pos_iff.mpr hbne) hLv (hrelF _) hacorr
  have hpos : X86Backend.DecodePrintedCFG.posOf ds 0 = 0 + 1 := by
    simp [X86Backend.DecodePrintedCFG.posOf]
  rw [hpc0, hpos] at hrun
  have hlea : OpAccessIn (layoutMem σ sa) sa
      (X86Backend.PhysAbiShape.leaFrame
        (-Int.ofNat (X86Backend.LprogBytesDecode.Params.ofBody b).frame)) := by
    grind [X86Backend.PhysAbiShape.leaFrame, OpAccessIn, MachineConstantTime.instrLeak]
  refine ⟨prog, _, sA', hdec, OracleRun.op hp0 hlea hrun, ?_⟩
  rw [hsp]
  simp only [X86Backend.DecodePrintedCFG.frameRsp, BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-- The oracle with traces of the callees named `fs` depends only on the callee at the
    symbols of `fs`. -/
theorem tracedOf_congr {fs : List String} {tgt : String → Nat} {X X' : String → CalleeRun}
    (h : ∀ f ∈ fs, X f = X' f) : tracedOf fs tgt X = tracedOf fs tgt X' := by
  funext t s tr s'
  simp only [tracedOf]
  grind

/-- **The oracle of the blocks of a table is functional.** If each callee has at most one answer
    at an entry state, so does the oracle with traces at the entry indices of a table with
    distinct symbols and nonempty code that decodes as a region. -/
theorem tracedOf_functional {T : CalleeTab} (hnd : T.names.Nodup)
    (hne : ∀ c ∈ T.fns, c.bytes ≠ []) {Q : List RInstr}
    (hR : X86Backend.LprogBytesLinkReloc.RegionDecode T.bytes T.names
      (fun g => T.entryOff (T.symPos g)) (fun g => T.entryIdx (T.symPos g)) Q)
    (n : Nat) {X : String → CalleeRun}
    (hX : ∀ f ∈ T.names, ∀ s t₁ s₁ t₂ s₂, X f s t₁ s₁ → X f s t₂ s₂ → t₁ = t₂ ∧ s₁ = s₂) :
    ∀ tg s t₁ s₁ t₂ s₂, tracedOf T.names (fun f => n + T.entryIdx (T.symPos f)) X tg s t₁ s₁ →
      tracedOf T.names (fun f => n + T.entryIdx (T.symPos f)) X tg s t₂ s₂ →
      t₁ = t₂ ∧ s₁ = s₂ := by
  rintro tg s t₁ s₁ t₂ s₂ ⟨f, hf, rfl, h₁⟩ ⟨g, hg, hgt, h₂⟩
  obtain ⟨c, hcm⟩ := T.lookup_of_mem hf
  obtain ⟨d, hdm⟩ := T.lookup_of_mem hg
  have hc := CalleeTab.lookup_symPos hcm
  have hd := CalleeTab.lookup_symPos hdm
  have hcl := (List.getElem?_eq_some_iff.mp hc).1
  have hdl := (List.getElem?_eq_some_iff.mp hd).1
  have hcn := (CalleeTab.lookup_spec hcm).2
  have hdn := (CalleeTab.lookup_spec hdm).2
  have hpos : T.symPos f = T.symPos g :=
    CalleeTab.entryIdx_inj hnd hne hR hcl hdl (by grind)
  have hfg : f = g := by
    rw [hpos, hd] at hc
    cases hc
    rw [← hcn, hdn]
  subst hfg
  exact hX f hf s t₁ s₁ t₂ s₂ h₁ h₂

/-- **The accesses of the calling body of the bytes of the compiler, at its table.** The
    statement of `NFEntry.call_halts_tab` with its last conjunct a run with leakage under the
    oracle with traces of the blocks of `T`, guarded by the preconditions of the interfaces
    `sg` of the kinds `kernelKind` of the linked kernels: every instruction the calling body
    `pc` executes off the calls loads and stores in `layoutMem σ sa`, and `σ` reads back `v`
    from the final state. The run is `regionBack_linked_access`; the result is that of
    `NFEntry.call_halts_tab` by `OracleRun.haltsO` and the determinism of the oracle. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.NFEntry.call_runs_access (E : NFEntry)
    {s : E.Src} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hnd : ((E.linked s).map (·.name)).Nodup)
    (hk : ∀ l ∈ E.linked s, LinkedKernel l)
    {q0 : Σ t : NFDialect.NfTy,
      NFProg NFDialect.nfDialect (CatCrypt.Crypto.Hax.ImpToNF.entryCtx (NFToRoute.abiEntry σ))
        [t]}
    (hq0 : E.toNF σ s = some q0)
    {p : NFProg jasminDialect (nfCtx σ)
      [CryptoToJasminCom.mapTy (CatCrypt.Crypto.Hax.NFToCat.catTy q0.1)]}
    (hp : (extChain (E.decls s) _ q0.1).run q0.2 = some p) (hcf : p.callFree = false)
    (h1 : compileRegion σ (E.names fname σ) p ((E.linked s).filterMap LinkedFn.calleeData)
      = some (P, bytes)) :
    ∃ T : CalleeTab, (∃ w r0, VIR.NarrowWords.narrowPrep p = some w
        ∧ exportR (nfCtx σ).length (E.names fname σ).fname
          (legalizeRegion (VIR.NarrowWords.castProg (nfCtx_wide σ) rfl w)) (nfCtx σ).length 0
          = some r0
        ∧ regionCallee ((E.linked s).filterMap LinkedFn.calleeData)
          (legalizeRegion (VIR.NarrowWords.castProg (nfCtx_wide σ) rfl w)) r0.code
          = some (some T))
      ∧ T.fns.Sublist ((E.linked s).filterMap LinkedFn.calleeData) ∧ T.fns ≠ [] ∧ T.names.Nodup
      ∧ (∀ c ∈ T.fns, c.bytes ≠ [])
      ∧ (∀ c ∈ T.fns, decodeLprog c.bytes = some (moduleBlock (E.linked s) c.name))
      ∧ (∀ c ∈ T.fns, ∀ tg, RInstr.call tg ∉ moduleBlock (E.linked s) c.name)
      ∧ ∃ sg : String → CalleeSig,
        (∀ c ∈ T.fns, ∃ l ∈ E.linked s, l.calleeData = some c
          ∧ sg c.name = (kernelKind l c).sig)
        ∧ ∀ (sa : AState), σ.Regions sa → ∀ (v : _root_.Hax.Value), E.Runs σ s sa v →
          ∃ pc : List RInstr,
            decodeLprog bytes = some (pc ++ shiftProg pc.length
              (regionProg (T.regionEntries fun c => moduleBlock (E.linked s) c.name)))
            ∧ ∃ tr sa', OracleRun .doitm (OpAccessIn (layoutMem σ sa))
                (tracedOf T.names (fun f => pc.length + T.entryIdx (T.symPos f))
                  (fun f => guarded (sg f) (runOf ctRegime (moduleBlock (E.linked s) f))))
                pc 0 sa tr sa'
              ∧ σ.ResultOf sa sa' v := by
  obtain ⟨-, w, hw, h1, hcfw, hden⟩ := compileRegion_ctx (nfCtx_wide σ) h1
  have hcf' := hcfw.trans hcf
  obtain ⟨T, hpin, hsub, hne, hndT, hcalls, hnoc, hrest⟩ :=
    regionBack_correct_linked_multi_at h1 hcf'
  -- The linked function of each function of the table, the first with its name.
  have hlc : ∀ c ∈ T.fns, ∃ l ∈ E.linked s, l.calleeData = some c ∧
      (E.linked s).find? (·.name == c.name) = some l := by
    intro c hc
    obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hc)
    refine ⟨l, hl, hlc, ?_⟩
    rw [(CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1]
    exact find?_name_of_nodup hnd hl
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨l0, -, -, -⟩ := hlc c0 hc0
  have hkind : ∀ c ∈ T.fns, ∃ l ∈ E.linked s, l.calleeData = some c
      ∧ moduleKind (E.linked s) (.ins l0 [] "") c.name = kernelKind l c
      ∧ moduleBlock (E.linked s) c.name = (decodeLprog c.bytes).getD [] := by
    intro c hc
    obtain ⟨l, hl, hlc, hf⟩ := hlc c hc
    refine ⟨l, hl, hlc, by simp [moduleKind, hf, hlc], ?_⟩
    rw [(CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.2.2.2.2.1]
    simp [moduleBlock, hf]
  have hdecq : ∀ c ∈ T.fns, decodeLprog c.bytes = some (moduleBlock (E.linked s) c.name) := by
    intro c hc
    obtain ⟨l, hl, hlc, -, hb⟩ := hkind c hc
    obtain ⟨q, hq, -⟩ := (hk l hl).contract_code hlc
    rw [hb, hq]
    rfl
  -- The source run at the functions of the table alone.
  let ls := (E.linked s).filter fun l => T.names.contains l.name
  have hmemls : ∀ g, g ∈ ls.map (·.name) ↔ g ∈ T.names := by
    intro g
    constructor
    · intro hg
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hg
      simpa [CalleeTab.names] using (List.mem_filter.mp hl).2
    · intro hg
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨l, hl, hlc, -⟩ := hlc c hc
      have hn := (CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1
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
  -- The summaries of the table of the functions of `T`.
  have hwo : ∀ f pr, f ∉ T.names → summaryTableL ls f = some pr → pr.WordOnly ∧ pr.RetWord := by
    intro f pr hf ht
    obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.mp ht
    have hlf : l.name = f := by simpa using List.find?_some hl
    exact absurd ((hmemls f).mp (List.mem_map.mpr ⟨l, List.mem_of_find?_eq_some hl, hlf⟩)) hf
  have hTc : ∀ c ∈ T.fns, summaryTableL ls c.name
      = some (moduleKind (E.linked s) (.ins l0 [] "") c.name).summary := by
    intro c hc
    obtain ⟨l, hl, hlc, hkk, -⟩ := hkind c hc
    obtain ⟨-, -, hsum, -⟩ := (hk l hl).kind_facts hlc
    have hn := (CatCrypt.Crypto.Hax.LinkedFn.calleeData_eq hlc).2.1
    have hfind : ls.find? (·.name == c.name) = some l := by
      cases hf : ls.find? (·.name == c.name) with
      | none =>
          refine absurd (List.find?_eq_none.mp hf l (List.mem_filter.mpr ⟨hl, ?_⟩)) (by simp [hn])
          simpa [← hn, CalleeTab.names] using List.mem_map_of_mem (f := (·.name)) hc
      | some l' =>
          have h1 := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
          have h2 : l'.name = l.name := by rw [← hn]; simpa using List.find?_some hf
          rw [List.inj_on_of_nodup_map hnd h1 hl h2]
    rw [hkk, hsum]
    simp [summaryTableL, hfind]
  -- The kinds and the specifications of the functions of the table.
  have hK : ∀ c ∈ T.fns, (moduleKind (E.linked s) (.ins l0 [] "") c.name).Top c
      ∧ (moduleKind (E.linked s) (.ins l0 [] "") c.name).Spec
        (runOf ctRegime (moduleBlock (E.linked s) c.name)) := by
    intro c hc
    obtain ⟨l, hl, hlc, hkk, -⟩ := hkind c hc
    obtain ⟨htop, hspec, -, -⟩ := (hk l hl).kind_facts hlc
    obtain ⟨q, hq, hm⟩ := (hk l hl).contract_code hlc
    rw [hkk]
    refine ⟨htop, hspec _ ?_⟩
    have := hdecq c hc
    rw [hq] at this
    rw [← Option.some.inj this]
    exact hm
  have hneB : ∀ c ∈ T.fns, c.bytes ≠ [] := by
    obtain ⟨r0, hr0, hcT⟩ := hpin
    obtain ⟨T', r0', hr0', hcT', -, w', r, b, cert, -, -, -, hbs, -⟩ :=
      regionBack_spec_tab h1 hcf'
    rw [hr0, Option.some.injEq] at hr0'
    subst hr0'
    rw [hcT, Option.some.injEq, Option.some.injEq] at hcT'
    subst hcT'
    exact (calleeBytes_tab hbs).2.1
  refine ⟨T, (by obtain ⟨r0, hr0, hcT⟩ := hpin; exact ⟨w, r0, hw, hr0, hcT⟩), hsub, hne, hndT,
    hneB, hdecq, fun c hc => hnoc c hc _ (hdecq c hc),
    fun f => (moduleKind (E.linked s) (.ins l0 [] "") f).sig, fun c hc => ?_,
    fun sa hsep v hrun => ?_⟩
  · obtain ⟨l, hl, hlc, hkk, -⟩ := hkind c hc
    exact ⟨l, hl, hlc, by simp only [hkk]⟩
  obtain ⟨k, V, x, hV, hvx, hx⟩ := E.run_linkedEnv hq0 hp hsep hrun
  have hx' : (VIR.NarrowWords.castProg (nfCtx_wide σ) rfl w).denoteAt
      (linkedEnvOn (E.linked s) T.names) k V =
        some (HVector.cons (VIR.NarrowWords.transTy x) .nil) := by
    rw [denoteAt_linkedEnvOn hcalls, hden, hx]
    rfl
  obtain ⟨pc, -, hOa, hC⟩ :=
    hrest (moduleKind (E.linked s) (.ins l0 [] ""))
      (fun f => runOf ctRegime (moduleBlock (E.linked s) f)) hK hT hwo hTc
      sa V hV hsep k hx'
  obtain ⟨sO, hO, hRO⟩ := hOa [] []
  obtain ⟨hdecB, -⟩ := hC (fun c => moduleBlock (E.linked s) c.name) hdecq
    (fun c hc => hnoc c hc _ (hdecq c hc)) (fun _ _ => rfl)
  obtain ⟨r0, hr0, hcT⟩ := hpin
  obtain ⟨pc', tr, sa', hdec', hrun', -⟩ := regionBack_linked_access h1 hcf' ⟨r0, hr0, hcT⟩ hdecq
    hK hT hwo hTc .doitm sa V hV hsep k hx'
  have hpc : pc' = pc := by
    have h2 := Option.some.inj (hdec'.symm.trans hdecB)
    have hl := congrArg List.length h2
    simp only [List.length_append, LprogBytesLink.shiftProg_length] at hl
    exact (List.append_inj h2 (by omega)).1
  subst hpc
  have hO' : X86Backend.Callee.HaltsO aMachine
      (X86Backend.Callee.oracleOf T.names (fun f => pc'.length + T.entryIdx (T.symPos f))
      (fun f => guarded (moduleKind (E.linked s) (.ins l0 [] "") f).sig
        (runOf ctRegime (moduleBlock (E.linked s) f)))) pc' 0 sa sO := by
    simpa only [LprogBytesLink.shiftProg_zero, List.nil_append, List.append_nil, Nat.zero_add,
      List.length_nil] using hO
  obtain ⟨t3, h3⟩ := X86Backend.Callee.oracleRun_of_haltsO_oracleOf .doitm hO'
  have hOeq : tracedOf T.names (fun f => pc'.length + T.entryIdx (T.symPos f))
      (fun f => guarded (moduleKind (E.linked s) (.ins l0 [] "") f).sig
        (runOf ctRegime (X86Backend.LprogBytesLinkReloc.regionCode
          (T.regionEntries fun c => moduleBlock (E.linked s) c.name) f)))
      = tracedOf T.names (fun f => pc'.length + T.entryIdx (T.symPos f))
      (fun f => guarded (moduleKind (E.linked s) (.ins l0 [] "") f).sig
        (runOf ctRegime (moduleBlock (E.linked s) f))) := by
    refine tracedOf_congr fun f hf => ?_
    obtain ⟨c, hc⟩ := T.lookup_of_mem hf
    obtain ⟨-, rfl⟩ := CalleeTab.lookup_spec hc
    rw [CalleeTab.regionCode_lookup T _ hc]
  rw [hOeq] at hrun'
  have hRB := T.regionBlocks (regionCallee_fns_ne_nil hcT)
    (fun c => moduleBlock (E.linked s) c.name)
    hdecq hneB (fun c hc tg => hnoc c hc _ (hdecq c hc) tg) T.names (fun _ hf => hf)
  have hfun := tracedOf_functional hndT hneB hRB.decode pc'.length
    (X := fun f => guarded (moduleKind (E.linked s) (.ins l0 [] "") f).sig
      (runOf ctRegime (moduleBlock (E.linked s) f)))
    (fun f _ s t₁ s₁ t₂ s₂ h₁ h₂ =>
      X86Backend.DecodePrintedAddrLeak.runL_det h₁.2 h₂.2)
  have hval := denVal_wideTy_transTy (narrowArrB_mapTy_catTy q0.1) x
  exact ⟨pc', hdecB, _, sO, OracleRun.ok_of_run hfun hrun' h3,
    by rw [hvx, ← hval]; exact hRO⟩

open CatCrypt.Crypto.SecureCompilation.Haxc.AccessBytes (HaltsIn compileR_haltsIn) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts) in
open CatCrypt.Crypto.Hax (HaxModule) in
/-- **The accesses of the bytes of `compileA`, a linked call as one step.** Let the linked
    functions of `m` have distinct names and each be a linked kernel. The result of `compileA`
    on `m` decodes to a program `prog`. From every entry state `sa` satisfying `σ.Regions`
    with a source run of `m` to `v`, either `prog` halts without calls in a state from which
    `σ` reads back `v`, with every access of its run in `layoutMem σ sa`, or `prog` is a calling
    body `pc` followed by the blocks of a table `T` of linked functions of `m`, and `pc` runs,
    with its calls answered by the blocks of `T` guarded by the preconditions of their
    interfaces, to a state from which `σ` reads back `v`, every instruction it executes off the
    calls loading and storing in `layoutMem σ sa`. The second case is
    `NFEntry.call_runs_access` at the hax entry `haxEntry` and the pair stage. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.compileA_call_runs_access
    (m : HaxModule) (σ : AbiLayout) (fname : String) (P : Lprog)
    (bytes : List (BitVec 8)) (hc : compileA m σ fname = some (P, bytes))
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (sa : AState) (hsep : σ.Regions sa) (v : _root_.Hax.Value) (hrun : haxRuns σ m sa v) :
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' v
        ∧ HaltsIn (layoutMem σ sa) prog 0 sa sa')
      ∨ ∃ T : CalleeTab, T.fns.Sublist (m.linked.filterMap LinkedFn.calleeData)
          ∧ T.fns ≠ [] ∧ T.names.Nodup ∧ (∀ c ∈ T.fns, c.bytes ≠ [])
          ∧ (∀ c ∈ T.fns, decodeLprog c.bytes = some (moduleBlock m.linked c.name))
          ∧ (∀ c ∈ T.fns, ∀ tg, RInstr.call tg ∉ moduleBlock m.linked c.name)
          ∧ ∃ sg : String → CalleeSig,
            (∀ c ∈ T.fns, ∃ l ∈ m.linked, l.calleeData = some c
              ∧ sg c.name = (kernelKind l c).sig)
            ∧ ∃ pc : List RInstr,
              prog = pc ++ shiftProg pc.length
                (regionProg (T.regionEntries fun c => moduleBlock m.linked c.name))
              ∧ ∃ tr sa', OracleRun .doitm (OpAccessIn (layoutMem σ sa))
                  (tracedOf T.names (fun f => pc.length + T.entryIdx (T.symPos f))
                    (fun f => guarded (sg f) (runOf ctRegime (moduleBlock m.linked f))))
                  pc 0 sa tr sa'
                ∧ σ.ResultOf sa sa' v) := by
  obtain ⟨x, hrun', hback⟩ := haxRuns_pairStage hrun
  have hl : haxEntry.linked (pairStage m σ).1 = m.linked := pairStage_linked m σ
  have hsep' := (pairStage_regions m σ sa).2 hsep
  have hc0 := (haxEntry.compileR_eq_bind _ _ _ _).symm.trans hc
  obtain ⟨q0, hq0, hc0⟩ := Option.bind_eq_some_iff.mp hc0
  obtain ⟨p, hp, hc0⟩ := Option.bind_eq_some_iff.mp hc0
  cases hcf : p.callFree with
  | true =>
      replace hc0 := (compileRegion_of_callFree _ _ hcf _).symm.trans hc0
      have hc' : haxEntry.compileR (pairStage m σ).1 (pairStage m σ).2 fname
          = some (P, bytes) :=
        (haxEntry.compileR_eq_bind _ _ _ _).trans (Option.bind_eq_some_iff.mpr
          ⟨q0, hq0, Option.bind_eq_some_iff.mpr ⟨p, hp, hc0⟩⟩)
      obtain ⟨prog, sa', hd, hh, hR, -⟩ :=
        haxEntry.compileR_correct _ _ fname P bytes hc' sa hsep' x hrun'
      obtain ⟨prog', sa'', hd', hA⟩ :=
        compileR_haltsIn haxEntry _ _ fname P bytes hc' sa hsep' x hrun'
      obtain rfl := Option.some.inj (hd.symm.trans hd')
      rw [layoutMem_pairStage] at hA
      exact ⟨prog, hd, .inl ⟨sa', hh, hback _ hR, hA.of_halts hh⟩⟩
  | false =>
      obtain ⟨T, -, hsub, hne, hndT, hneB, hdec, hnoc, sg, hsg, H⟩ :=
        haxEntry.call_runs_access (hl ▸ hnd) (hl ▸ hk) hq0 hp hcf hc0
      obtain ⟨pc, hd, tr, sa', hO, hR⟩ := H sa hsep' x hrun'
      rw [layoutMem_pairStage] at hO
      rw [hl] at hsub hdec hnoc hsg hd hO
      exact ⟨_, hd, .inr ⟨T, hsub, hne, hndT, hneB, hdec, hnoc, sg, hsg, pc, rfl, tr, sa', hO,
        hback _ hR⟩⟩

end Back

end CatCrypt.Crypto.SecureCompilation.Haxc.AccessCalls
