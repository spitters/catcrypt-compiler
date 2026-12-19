/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionCallCT

/-!
# The constant-time gate of a caller at a base index

A program `p` is placed after a prefix `pre` with its targets raised by `pre.length`. The
certificate of `p`, padded with `none` over the prefix, passes the check `checkCertX` on the
placed program when it passes on `p`: the check of an instruction does not depend on its index,
and the return index a call pushes is an immediate. A caller that passes the gate
`AbiLayout.ctCheckRXT` is placed after `pre`, followed by the region of its callees and a
suffix `post`; two runs of the whole program from the index `pre.length` and public-agreeing
entry states have equal leakage traces.

## Main definitions

* `padCert`, `padCertM`: certificates padded with `none` over a prefix.

## Main results

* `checkCertX_placed`: the padded certificate passes the check on the placed program.
* `memCheckXT_placed`: the region check of a placed program at the padded certificate.
* `runL_placed_of_oracleRun`: a run of the placed caller under the oracle of blocks is a run of
  the whole program with the same trace.
* `oracleRunX_trace_eq`: equal traces of two runs of a checked caller under the guarded
  oracles of its callees, from any index.
* `ctCheckRXT_sound_at`: soundness of `ctCheckRXT` at a base index.
* `calleeTab_ct_sound_at`: `ctCheckRXT_sound_at` at the blocks of the region of a callee table.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionCallCTAt

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionSep
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrLeak (runL_det)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCTCall
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.CT

/-! ## The checks at a placed program -/

/-- The instruction at a raised index of a program placed after `pre`. -/
theorem getElem?_placed (pre p : List RInstr) (pc : Nat) :
    (pre ++ shiftProg pre.length p)[pre.length + pc]? = p[pc]?.map (shiftInstr pre.length) := by
  rw [List.getElem?_append_right (Nat.le_add_right ..)]
  simp [shiftProg]

/-- The certificate of a placed program: no set at the indices of the prefix. -/
def padCert {α : Type} (b : Nat) (A : List (Option α)) : List (Option α) :=
  List.replicate b none ++ A

/-- The padded certificate at a raised index is the certificate at the index. -/
theorem getD_padCert {α : Type} (b : Nat) (A : List (Option α)) (pc : Nat) :
    (padCert b A).getD (b + pc) none = A.getD pc none := by
  simp [padCert, List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-- The padded certificate has no set at an index of the prefix. -/
theorem getD_padCert_lt {α : Type} {b : Nat} (A : List (Option α)) {i : Nat} (h : i < b) :
    (padCert b A).getD i none = none := by
  simp [padCert, List.getD_eq_getElem?_getD, List.getElem?_append_left, h]

/-- The successor check at a raised index of the padded certificate. -/
theorem succOk_padCert (b : Nat) (A : List (Option PubA)) (s : Nat) (o : PubA) :
    succOk (padCert b A) (b + s) o = succOk A s o := by
  simp only [succOk, certAt, getD_padCert]

/-- **The check of a placed program at a raised index** is the check of the program, at an entry
    map that reads raised targets. -/
theorem checkAtX_placed {r : DoitRegime} {F : List Int} {ext ext' : Nat → Option (List String)}
    {R : List String} {Q : List Int} (pre p : List RInstr) (A : List (Option PubA))
    (he : ∀ t, ext' (pre.length + t) = ext t) (pc : Nat) :
    checkAtX r F ext' R Q (pre ++ shiftProg pre.length p) (padCert pre.length A)
      (pre.length + pc) = checkAtX r F ext R Q p A pc := by
  have hs := fun s o => succOk_padCert pre.length A s o
  have hn : pre.length + pc + 1 = pre.length + (pc + 1) := Nat.add_assoc ..
  have hb : ∀ a n, blockOkA r F a (callOps n) = blockOkA r F a (callOps 0) := fun _ _ => rfl
  have ht : ∀ a n, stepBlock a (callOps n) = stepBlock a (callOps 0) := fun _ _ => rfl
  simp only [checkAtX, certAt, getD_padCert, getElem?_placed, hn]
  cases A.getD pc none with
  | none => rfl
  | some a =>
    rcases p[pc]? with - | x
    · rfl
    · cases x <;> simp only [Option.map_some, shiftInstr, hs, he, hb a (pre.length + _),
        hb a (pc + 1), ht a (pre.length + _), ht a (pc + 1)]

/-- **The certificate check of a placed program.** -/
theorem checkCertX_placed {r : DoitRegime} {F : List Int} {ext ext' : Nat → Option (List String)}
    {R : List String} {Q : List Int} (pre : List RInstr) {p : List RInstr}
    {A : List (Option PubA)} (he : ∀ t, ext' (pre.length + t) = ext t)
    (hc : checkCertX r F ext R Q p A = true) :
    checkCertX r F ext' R Q (pre ++ shiftProg pre.length p) (padCert pre.length A) = true := by
  simp only [checkCertX, List.all_eq_true, List.mem_range] at hc ⊢
  intro i hi
  by_cases hlt : i < pre.length
  · simp only [checkAtX, certAt, getD_padCert_lt A hlt]
  · obtain ⟨pc, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hlt)
    rw [checkAtX_placed pre p A he]
    exact hc pc (by simpa using hi)

/-! ## The region check at a placed program -/

/-- The region certificate of a placed program: no state at the indices of the prefix. -/
def padCertM (b : Nat) (M : Array (Option MA)) : Array (Option MA) :=
  Array.replicate b none ++ M

/-- The padded region certificate at a raised index is the certificate at the index. -/
theorem getD_padCertM (b : Nat) (M : Array (Option MA)) (pc : Nat) :
    (padCertM b M).getD (b + pc) none = M.getD pc none := by
  simp [padCertM, Array.getD_eq_getD_getElem?, Array.getElem?_append_right]

/-- The padded region certificate has no state at an index of the prefix. -/
theorem getD_padCertM_lt {b : Nat} (M : Array (Option MA)) {i : Nat} (h : i < b) :
    (padCertM b M).getD i none = none := by
  simp [padCertM, Array.getD_eq_getD_getElem?, Array.getElem?_append_left, h]

/-- The check of a placed program at a raised index is the check of the program, at a map of
    destinations that reads raised targets. -/
theorem checkAtMXT_placed {σ : AbiLayout} {clob : String → Bool} {G : Nat}
    {w w' : Nat → Option (String × Nat)} {F : List Int} (pre p : List RInstr)
    (M : Array (Option MA)) (hw : ∀ t, w' (pre.length + t) = w t) (pc : Nat) :
    checkAtMXT σ clob G w' F (pre ++ shiftProg pre.length p) (padCertM pre.length M)
      (pre.length + pc) = checkAtMXT σ clob G w F p M pc := by
  have hs : ∀ s o, succOkM (padCertM pre.length M) (pre.length + s) o = succOkM M s o :=
    fun s o => by simp only [succOkM, getD_padCertM]
  have hn : pre.length + pc + 1 = pre.length + (pc + 1) := Nat.add_assoc ..
  simp only [checkAtMXT, checkAtM, getD_padCertM, getElem?_placed, hn]
  cases M.getD pc none with
  | none => rfl
  | some a =>
    rcases p[pc]? with - | x
    · rfl
    · cases x <;> simp only [Option.map_some, shiftInstr, hs, hw]

/-- **The region check of a placed program.** The check at every index of `p` gives the check at
    every index of `p` placed after `pre`, at the padded certificate. -/
theorem memCheckXT_placed {σ : AbiLayout} {clob : String → Bool} {G : Nat}
    {w w' : Nat → Option (String × Nat)} {F : List Int} (pre : List RInstr) {p : List RInstr}
    {M : Array (Option MA)} (hw : ∀ t, w' (pre.length + t) = w t)
    (hc : (List.range p.length).all (checkAtMXT σ clob G w F p M) = true) :
    (List.range (pre ++ shiftProg pre.length p).length).all
      (checkAtMXT σ clob G w' F (pre ++ shiftProg pre.length p) (padCertM pre.length M))
      = true := by
  simp only [List.all_eq_true, List.mem_range] at hc ⊢
  intro i hi
  by_cases hlt : i < pre.length
  · simp only [checkAtMXT, getD_padCertM_lt M hlt]
  · obtain ⟨pc, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.1 hlt)
    rw [checkAtMXT_placed pre p M hw]
    exact hc pc (by simpa using hi)

/-! ## Runs of the placed caller -/

/-- **The trace of the placed program, callees in blocks.** Let every answer of `O` at a target
    `t` be a leaky run of a block `q` without `call` that `B` holds at the index `i`, with
    `t = pre.length + (p.length + i)`. A run of `p` placed after `pre` under `O` is a run of the
    whole program, with the same trace. -/
theorem runL_placed_of_oracleRun {r : DoitRegime} {ok : AState → JInstr 64 → Prop}
    (pre p B post : List RInstr) {O : Nat → CalleeRun}
    (hO : ∀ t s tr sc, O t s tr sc → ∃ A q B', B = A ++ shiftProg A.length q ++ B' ∧
      t = pre.length + (p.length + A.length) ∧ (∀ tg, RInstr.call tg ∉ q) ∧
        RunL r ok q 0 s tr sc)
    {pc : Nat} {s : AState} {t : List CTLeak} {s' : AState}
    (h : OracleRun r ok O (pre ++ shiftProg pre.length p) pc s t s') :
    RunL r ok (pre ++ shiftProg pre.length (p ++ shiftProg p.length B) ++ post) pc s t s' := by
  have e : pre ++ shiftProg pre.length (p ++ shiftProg p.length B) ++ post =
      (pre ++ shiftProg pre.length p) ++ (shiftProg (pre.length + p.length) B ++ post) := by
    simp [shiftProg_append, shiftProg_shiftProg]
  rw [e]
  refine runL_of_oracleRun (fun t s tr sc ho => ?_) (h.append_left _)
  obtain ⟨A, q, B, rfl, rfl, hq, hrun⟩ := hO t s tr sc ho
  have hr := runL_relocated (pre ++ shiftProg pre.length p ++ shiftProg (pre.length + p.length) A)
    q (shiftProg (pre.length + p.length) B ++ post) hq hrun
  simpa [shiftProg_append, shiftProg_shiftProg, Nat.add_assoc] using hr

/-- **The region check of a placed caller is sound.** Under a passing `memCheckXT σ clob G w F p M`,
    a run of `p` placed after `pre` from the index `pre.length` and an entry state satisfying
    `σ.Regions`, under an oracle whose answers satisfy `CallPresT clob G w'` at a map `w'` that
    reads raised targets, is a run whose steps satisfy `FrameSep F` and whose call entries
    satisfy `OutClearT w' F`. -/
theorem memCheckXT_sound_at {σ : AbiLayout} {s0 : AState} {r : DoitRegime}
    {clob : String → Bool} {G : Nat} {w w' : Nat → Option (String × Nat)} {F : List Int}
    (pre : List RInstr) {p : List RInstr} {M : Array (Option MA)} {O : Nat → CalleeRun}
    (hw : ∀ t, w' (pre.length + t) = w t) (hc : memCheckXT σ clob G w F p M = true)
    (hR : σ.Regions s0)
    (hO : ∀ tg sc0 tc sc, O tg sc0 tc sc → CallPresT clob G w' tg sc0 sc)
    {t : List CTLeak} {s' : AState}
    (h : OracleRun r (fun _ _ => True) O (pre ++ shiftProg pre.length p) pre.length s0 t s') :
    OracleRun r (FrameSep F) (fun tg sc0 tc sc => O tg sc0 tc sc ∧ OutClearT w' F tg sc0)
      (pre ++ shiftProg pre.length p) pre.length s0 t s' := by
  simp only [memCheckXT, Bool.and_eq_true] at hc
  obtain ⟨b, hb, hle⟩ := succOkM_spec hc.1
  have hb' : (padCertM pre.length M).getD pre.length none = some b :=
    (getD_padCertM pre.length M 0).trans hb
  exact run_frameSepXT (memCheckXT_placed pre hw hc.2) hR hO h b hb'
    (Inv.of_leM hle (inv_init hR))

/-- At a call site of a checked caller, two states agreeing on the certificate agree after the
    stack operations of the call on the stack register and the public registers of the target,
    and these operations have equal leakage. -/
theorem siteRel_callOps {r : DoitRegime} {F : List Int} {ext : Nat → Option (List String)}
    {R : List String} {Q : List Int} {prog : List RInstr} {A : List (Option PubA)}
    (hc : checkCertX r F ext R Q prog A = true) {pc t : Nat} {pubRegs : List String}
    (he : ext t = some pubRegs) {a b : AState} (h : SiteRel prog A pc t a b) :
    (callPub pubRegs).Agree (runBlockA a (callOps (pc + 1))) (runBlockA b (callOps (pc + 1)))
      ∧ blockLeakA r a (callOps (pc + 1)) = blockLeakA r b (callOps (pc + 1)) := by
  obtain ⟨hcall, x, hA, hag⟩ := h
  obtain ⟨hbk, hle, -, -⟩ := checkAtX_call hc hA hcall he
  have hb := blockOkA_sound _ x hbk hag (blockOk_frameSep_callOps F a (pc + 1))
    (blockOk_frameSep_callOps F b (pc + 1))
  exact ⟨PubA.agree_of_le hle hb.2, hb.1⟩

/-- **Equal traces of a checked caller under the guarded oracles of its callees.** Let `prog`
    pass `checkCertX` at an entry map that assigns the target `tgt f` of each symbol `f` of
    `fs` the registers `pub f`, with distinct targets, and let `X f` meet the interface `c f`,
    with registers `R` outside its clobber set, a footprint in the `G` bytes below the entry
    stack register or in the out region `O f`, offsets `Q` apart from both, and agreement on
    `callPub (pub f)` giving `(c f).pub`. Then two runs of `prog` under the guarded oracles whose
    steps satisfy `FrameSep F`, from an index `pc` and states agreeing on the set the certificate
    assigns to `pc`, have equal traces. -/
theorem oracleRunX_trace_eq {r : DoitRegime} {F : List Int}
    {ext : Nat → Option (List String)} {R : List String} {Q : List Int}
    {A : List (Option PubA)} {prog : List RInstr} {fs : List String} {tgt : String → Nat}
    {X : String → CalleeRun} {c : String → CalleeSig}
    (hinj : ∀ f ∈ fs, ∀ g ∈ fs, tgt f = tgt g → f = g)
    (hX : ∀ f ∈ fs, CalleeSpec (X f) (c f)) (hc : checkCertX r F ext R Q prog A = true)
    (hR : ∀ f ∈ fs, ∀ x ∈ R, (c f).clob x = false) {G : Nat}
    {O : String → AState → BitVec 64 → Prop}
    (hfoot : ∀ f ∈ fs, ∀ s x, (c f).foot s x → InFrame (s.regs "%rsp") G x ∨ O f s x)
    (hQ : ∀ q ∈ Q, 0 ≤ q ∧ q + 8 + G ≤ 2 ^ 64)
    (hQO : ∀ f ∈ fs, ∀ s, ∀ q ∈ Q, ∀ x,
      InRange8 (s.regs "%rsp" + BitVec.ofInt 64 q) x → ¬ O f s x)
    {pub : String → List String} (hext : ∀ f ∈ fs, ext (tgt f) = some (pub f))
    (hpub : ∀ f ∈ fs, ∀ s₁ s₂, (c f).pre s₁ → (c f).pre s₂ →
      (callPub (pub f)).Agree s₁ s₂ → (c f).pub s₁ s₂)
    {pc : Nat} {s₁ s₂ s₁' s₂' : AState} {t₁ t₂ : List CTLeak} (hI : CertRel A pc s₁ s₂)
    (h₁ : OracleRun r (FrameSep F) (tracedOf fs tgt fun f => guarded (c f) (X f)) prog pc
      s₁ t₁ s₁')
    (h₂ : OracleRun r (FrameSep F) (tracedOf fs tgt fun f => guarded (c f) (X f)) prog pc
      s₂ t₂ s₂') : t₁ = t₂ := by
  refine oracleRun_trace_eqMap (c := fun f => guardedSig (c f) (pub f))
    (out := fun _ _ _ => True) hinj
    (fun f hf => pubSummary_guarded (hX f hf) (hpub f hf)) (I := CertRel A) (E := SiteRel prog A)
    (fun pc s₁ s₂ t₁ t₂ e₁ e₂ ⟨a, hA, hag⟩ hs₁ hs₂ => segRun_certX_sound hc hs₁ hA hag hs₂)
    (fun pc f hf a b hE => ⟨trivial, trivial, siteRel_callOps hc (hext f hf) hE⟩)
    (fun pc f hf a b t₁ t₂ sc₁ sc₂ hE hX₁ hX₂ _ => ?_) hI h₁ h₂
  obtain ⟨hpk, -⟩ := siteRel_callOps hc (hext f hf) hE
  obtain ⟨hcall, x, hA, hag⟩ := hE
  obtain ⟨-, -, hbr, hsucc⟩ := checkAtX_call hc hA hcall (hext f hf)
  have hrsp : sc₁.regs "%rsp" = sc₂.regs "%rsp" := by
    rw [(hX f hf).rsp _ _ _ hX₁.1 hX₁.2, (hX f hf).rsp _ _ _ hX₂.1 hX₂.2]
    exact hpk.1 "%rsp" (by simp [callPub])
  have hra : rspPub.Agree sc₁ sc₂ :=
    ⟨fun y hy => by simp only [rspPub, List.mem_singleton] at hy; subst hy; exact hrsp,
      fun o ho => by simp [rspPub] at ho, fun hf => by simp [rspPub] at hf,
      fun q hq => by simp [rspPub] at hq⟩
  obtain ⟨hl, _⟩ := blockOkA_sound _ _ hbr hra (blockOk_frameSep_retOps F sc₁)
    (blockOk_frameSep_retOps F sc₂)
  have hkeep := keepA_agree hag
    (presPostO_of_calleeSpec (hX f hf) (hR f hf) (hfoot f hf) hQ (hQO f hf) hX₁.1 hX₁.2)
    (presPostO_of_calleeSpec (hX f hf) (hR f hf) (hfoot f hf) hQ (hQO f hf) hX₂.1 hX₂.2)
  obtain ⟨b', hb', hle'⟩ := succOk_spec hsucc
  exact ⟨hl, b', hb', PubA.agree_of_le hle' hkeep⟩


/-! ## Soundness of the gate at a base index -/

/-- **Soundness of `ctCheckRXT` at a base index.** Let the callees, their blocks in the region
    `B` and their interfaces be as in `AbiLayout.ctCheckRXT_sound`, and let `p` pass
    `σ.ctCheckRXT clob ext G w`. Let `p`, placed after `pre` with its targets raised by
    `pre.length`, halt from the index `pre.length` under the guarded oracles of the callees at
    the raised targets, from two entry states satisfying `σ.Regions` and agreeing on the public
    data of `σ`. Then every two runs with leakage of `pre`, the raised caller with its region
    and `post`, from the index `pre.length` and these states, have equal traces. -/
theorem ctCheckRXT_sound_at {σ : AbiLayout} {clob : String → Bool}
    {ext : Nat → Option (List String)} {G : Nat} {w : Nat → Option (String × Nat)}
    (pre post : List RInstr) {p B : List RInstr} {fs : List String} {k : String → Nat}
    {q : String → List RInstr} {c : String → CalleeSig} {pub : String → List String}
    (h : σ.ctCheckRXT clob ext G w p = true)
    (hblock : ∀ f ∈ fs, ∃ A' B', B = A' ++ shiftProg A'.length (q f) ++ B' ∧ A'.length = k f)
    (hfree : ∀ f ∈ fs, ∀ tg, RInstr.call tg ∉ q f)
    (hinj : ∀ f ∈ fs, ∀ g ∈ fs, k f = k g → f = g)
    (hX : ∀ f ∈ fs, CalleeSpec (runOf ctRegime (q f)) (c f))
    (hclob : ∀ f ∈ fs, ∀ x, clob x = false → (c f).clob x = false)
    (hfoot : ∀ f ∈ fs, ∀ s x, (c f).foot s x → InFrame (s.regs "%rsp") G x ∨
      ∃ d ∈ w (p.length + k f), destAt d.1 d.2 s x)
    (hext : ∀ f ∈ fs, ext (p.length + k f) = some (pub f))
    (hpub : ∀ f ∈ fs, ∀ s₁ s₂, (c f).pre s₁ → (c f).pre s₂ →
      (callPub (pub f)).Agree s₁ s₂ → (c f).pub s₁ s₂)
    {s₁ s₂ s₁' s₂' : AState} (hag : σ.PubAgree s₁ s₂) (hR₁ : σ.Regions s₁)
    (hR₂ : σ.Regions s₂)
    (h₁ : HaltsO aMachine (oracleOf fs (fun f => pre.length + (p.length + k f))
      (fun f => guarded (c f) (runOf ctRegime (q f)))) (pre ++ shiftProg pre.length p)
      pre.length s₁ s₁')
    (h₂ : HaltsO aMachine (oracleOf fs (fun f => pre.length + (p.length + k f))
      (fun f => guarded (c f) (runOf ctRegime (q f)))) (pre ++ shiftProg pre.length p)
      pre.length s₂ s₂')
    {ok₁ ok₂ : AState → JInstr 64 → Prop} {t₁ t₂ : List CTLeak} {e₁ e₂ : AState}
    (hr₁ : RunL ctRegime ok₁
      (pre ++ shiftProg pre.length (p ++ shiftProg p.length B) ++ post) pre.length s₁ t₁ e₁)
    (hr₂ : RunL ctRegime ok₂
      (pre ++ shiftProg pre.length (p ++ shiftProg p.length B) ++ post) pre.length s₂ t₂ e₂) :
    t₁ = t₂ := by
  simp only [AbiLayout.ctCheckRXT, Bool.and_eq_true] at h
  obtain ⟨⟨h0, hc⟩, hm⟩ := h
  obtain ⟨b, hb, hle⟩ := succOk_spec h0
  have hlen : ∀ t, pre.length + t - pre.length = t := by omega
  set F := σ.ctFrameRXT clob G w p with hFdef
  set A := σ.ctCertRXT clob G w p with hAdef
  let tgt : String → Nat := fun f => pre.length + (p.length + k f)
  let w' : Nat → Option (String × Nat) := fun t => w (t - pre.length)
  have hw : ∀ t, w' (pre.length + t) = w t := fun t => congrArg w (hlen t)
  let E : String → AState → Prop := fun f => OutClearT w' F (tgt f)
  let Y : String → CalleeRun := fun f => runOf ctRegime (q f)
  have hO : ∀ tg sc0 tc sc, tracedOf fs tgt (fun f => guarded (c f) (Y f)) tg sc0 tc sc →
      CallPresT clob G w' tg sc0 sc := by
    rintro _ _ _ _ ⟨f, hf, rfl, hg⟩
    have hwf : w' (tgt f) = w (p.length + k f) := hw _
    unfold CallPresT
    rw [hwf]
    cases hwk : w (p.length + k f) with
    | none =>
      exact callPres_of_guarded (hX f hf) (hclob f hf)
        (fun s x hx => (hfoot f hf s x hx).resolve_right (by simp [hwk])) hg
    | some d =>
      refine callPresO_of_guarded (hX f hf) (hclob f hf) (fun s x hx => ?_) hg
      rcases hfoot f hf s x hx with hl | ⟨d', hd', hdx⟩
      · exact .inl hl
      · rw [hwk, Option.mem_def, Option.some.injEq] at hd'
        subst hd'
        exact .inr hdx
  have hrun : ∀ {s0 s' : AState}, σ.Regions s0 →
      HaltsO aMachine (oracleOf fs tgt fun f => guarded (c f) (Y f))
        (pre ++ shiftProg pre.length p) pre.length s0 s' →
      ∃ t, OracleRun ctRegime (FrameSep F)
          (tracedOf fs tgt fun f => guarded ((c f).restrictEntry (E f)) (Y f))
          (pre ++ shiftProg pre.length p) pre.length s0 t s'
        ∧ RunL ctRegime (fun _ _ => True)
          (pre ++ shiftProg pre.length (p ++ shiftProg p.length B) ++ post)
          pre.length s0 t s' := by
    intro s0 s' hR hh
    obtain ⟨t, ho⟩ := oracleRun_of_haltsO_oracleOf ctRegime hh
    refine ⟨t, (memCheckXT_sound_at pre hw hm hR hO ho).mono_oracle ?_,
      runL_placed_of_oracleRun pre p B post ?_ ho⟩
    · rintro _ _ _ _ ⟨⟨f, hf, rfl, hp, hx⟩, he⟩
      exact ⟨f, hf, rfl, ⟨hp, he⟩, hx⟩
    · rintro _ _ _ _ ⟨f, hf, rfl, -, hx⟩
      obtain ⟨A', B', hB, hk⟩ := hblock f hf
      exact ⟨A', q f, B', hB, by rw [hk], hfree f hf, hx⟩
  obtain ⟨u₁, ho₁, hl₁⟩ := hrun hR₁ h₁
  obtain ⟨u₂, ho₂, hl₂⟩ := hrun hR₂ h₂
  obtain ⟨rfl, _⟩ := runL_det hl₁ hr₁
  obtain ⟨rfl, _⟩ := runL_det hl₂ hr₂
  have hcP := checkCertX_placed (ext' := fun t => ext (t - pre.length)) pre
    (fun t => congrArg ext (hlen t)) hc
  refine oracleRunX_trace_eq (G := G) (pub := pub)
    (O := fun f s x => (∃ d ∈ w (p.length + k f), destAt d.1 d.2 s x) ∧ E f s)
    (fun f hf g hg ht => hinj f hf g hg (by grind))
    (fun f hf => (hX f hf).restrictEntry (E f)) hcP (fun f hf x hx => ?_)
    (fun f hf s x hx => (hfoot f hf s x hx.1).imp id fun hd => ⟨hd, hx.2⟩)
    (fun q hq => ?_) (fun f _ s q hq x hx ⟨⟨d, hd, hdx⟩, he⟩ => ?_)
    (fun f hf => (congrArg ext (hlen _)).trans (hext f hf))
    (fun f hf s₁ s₂ h₁ h₂ hp => hpub f hf s₁ s₂ h₁.1 h₂.1 hp)
    ⟨b, (getD_padCert pre.length A 0).trans hb,
      PubA.agree_of_le hle (AbiLayout.pubAS_agree hag hR₁ hR₂)⟩ ho₁ ho₂
  · simp only [keptRegsX, List.mem_filter, Bool.not_eq_true'] at hx
    exact hclob f hf x hx.2
  · simp only [keptCellsX, qOk, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  · have hwf : w' (tgt f) = some d := (hw _).trans hd
    simp only [E, OutClearT, hwf] at he
    simp only [keptCellsX, List.mem_filter, List.mem_map] at hq
    obtain ⟨⟨a, ha, rfl⟩, _⟩ := hq
    refine he _ (List.mem_map.mpr ⟨a, ?_, rfl⟩) x hx hdx
    rw [hFdef, AbiLayout.ctFrameRXT, List.mem_eraseDups]
    exact ha


/-- **Constant time of a caller of a callee table at a base index.** Let the code of the table
    `T` be the region of the call-free blocks `q c.name` of its functions (`RegionBlocks`), with
    distinct symbols and nonempty codes, and let the caller `p` pass `σ.ctCheckRXT` at the
    clobber set, public argument registers, frame and destinations of `T` at the base
    `p.length`. Let the interfaces `sg` be met by the leaky runs of the blocks within the
    interface of their function. Every two runs with leakage, from the index
    `pre.length`, of `pre` followed by `p` with its region raised by `pre.length` and by `post`,
    from public-agreeing entry states satisfying `σ.Regions` under which the placed `p` halts
    with the guarded oracle of the blocks at the raised entries, have equal traces. -/
theorem calleeTab_ct_sound_at {σ : AbiLayout} {T : CalleeTab} (hnd : T.names.Nodup)
    (hneB : ∀ c ∈ T.fns, c.bytes ≠ []) {q : String → List RInstr}
    (hnoc : ∀ c ∈ T.fns, ∀ tg, RInstr.call tg ∉ q c.name)
    (hR : X86Backend.LprogBytesLinkReloc.RegionBlocks T.bytes T.names
      (fun g => T.entryOff (T.symPos g)) (fun g => T.entryIdx (T.symPos g))
      (X86Backend.LprogBytesLinkReloc.regionCode (T.regionEntries fun c => q c.name))
      (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries fun c => q c.name)))
    (pre post : List RInstr) {p : List RInstr}
    (hct : σ.ctCheckRXT T.clobB (T.ctIfc p.length) T.frame (T.ctDst p.length) p = true)
    (sg : String → CalleeSig)
    (hsg : ∀ c ∈ T.fns, CalleeSpec (runOf ctRegime (q c.name)) (sg c.name)
      ∧ (∀ x, c.clob.contains x = false → (sg c.name).clob x = false)
      ∧ (∀ s x, (sg c.name).foot s x → InFrame (s.regs "%rsp") c.frame x
        ∨ ∃ w ∈ c.outDst?, RegionSep.destAt w.1 w.2 s x)
      ∧ ∀ s₁ s₂, (sg c.name).pre s₁ → (sg c.name).pre s₂ →
        (callPub c.pubRegs).Agree s₁ s₂ → (sg c.name).pub s₁ s₂)
    {s₁ s₂ s₁' s₂' : AState} (hag : σ.PubAgree s₁ s₂) (hR₁ : σ.Regions s₁)
    (hR₂ : σ.Regions s₂)
    (h₁ : HaltsO aMachine
      (oracleOf T.names (fun f => pre.length + (p.length + T.entryIdx (T.symPos f)))
        (fun f => guarded (sg f) (runOf ctRegime (q f))))
      (pre ++ shiftProg pre.length p) pre.length s₁ s₁')
    (h₂ : HaltsO aMachine
      (oracleOf T.names (fun f => pre.length + (p.length + T.entryIdx (T.symPos f)))
        (fun f => guarded (sg f) (runOf ctRegime (q f))))
      (pre ++ shiftProg pre.length p) pre.length s₂ s₂')
    {ok₁ ok₂ : AState → JInstr 64 → Prop} {t₁ t₂ : List CTLeak} {e₁ e₂ : AState}
    (hr₁ : RunL ctRegime ok₁ (pre ++ shiftProg pre.length (p ++ shiftProg p.length
      (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries fun c => q c.name))) ++ post)
      pre.length s₁ t₁ e₁)
    (hr₂ : RunL ctRegime ok₂ (pre ++ shiftProg pre.length (p ++ shiftProg p.length
      (X86Backend.LprogBytesLinkReloc.regionProg (T.regionEntries fun c => q c.name))) ++ post)
      pre.length s₂ t₂ e₂) : t₁ = t₂ := by
  have hinjP : ∀ i < T.fns.length, ∀ j < T.fns.length, T.entryIdx i = T.entryIdx j → i = j :=
    fun i hi j hj hij => T.entryIdx_inj hnd hneB hR.decode hi hj hij
  refine ctCheckRXT_sound_at pre post (fs := T.names) (k := fun f => T.entryIdx (T.symPos f))
    (q := q) (c := sg) (pub := fun f => ((T.lookup f).map (·.pubRegs)).getD []) hct
    (fun f hf => ?_) (fun f hf => ?_) (fun f hf g hg hfg => ?_) (fun f hf => ?_)
    (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_)
    hag hR₁ hR₂ h₁ h₂ hr₁ hr₂
  all_goals obtain ⟨c, hc⟩ := T.lookup_of_mem hf
  all_goals obtain ⟨hcm, rfl⟩ := CalleeTab.lookup_spec hc
  · obtain ⟨A, B, hQ, hA⟩ := hR.block c.name hf
    rw [CalleeTab.regionCode_lookup T _ hc] at hQ
    exact ⟨A, B, hQ, hA⟩
  · exact hnoc c hcm
  · obtain ⟨d, hd⟩ := T.lookup_of_mem hg
    obtain ⟨hdm, rfl⟩ := CalleeTab.lookup_spec hd
    have hc' := CalleeTab.lookup_symPos hc
    have hd' := CalleeTab.lookup_symPos hd
    have hi := (List.getElem?_eq_some_iff.mp hc').1
    have hj := (List.getElem?_eq_some_iff.mp hd').1
    rw [hinjP _ hi _ hj hfg, hd', Option.some.injEq] at hc'
    rw [hc']
  · exact (hsg c hcm).1
  · exact fun x hx => (hsg c hcm).2.1 x (T.clob_of_clobB hcm hx)
  · refine fun s x hx => ((hsg c hcm).2.2.1 s x hx).imp
      (X86Backend.Callee.inFrame_of_le (T.frame_le hcm)) fun ⟨w, hw, hdw⟩ => ⟨w, ?_, hdw⟩
    rw [T.ctDst_entry hinjP _ hc]
    exact hw
  · rw [T.ctIfc_entry hinjP _ hc]
    simp [hc]
  · intro s₁ s₂ hp₁ hp₂ hpa
    simp only [hc, Option.map_some, Option.getD_some] at hpa
    exact (hsg c hcm).2.2.2 s₁ s₂ hp₁ hp₂ hpa


end CatCrypt.Crypto.SecureCompilation.Haxc.RegionCallCTAt
