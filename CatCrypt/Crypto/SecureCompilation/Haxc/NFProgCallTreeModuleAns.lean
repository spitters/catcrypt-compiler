/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefBackAns
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModule
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSAComp

/-!
# The chain at a skip predicate, and the typed skip predicate of a module

The relation of the chain `extChain` followed by `narrowPrep` at a skip predicate of the leaf
events (`ChainSA`) follows from side conditions on the skip predicate. The typed skip predicate
of a module (`TypedSk`) admits every answer at a typed call of a linked function; at a leaf call
with a word result, every answer has an answer related by the chain.

## Main definitions

* `ChainSA`: the chain `extChain` followed by `narrowPrep` relates the call trees at a skip
  predicate of the leaf events.
* `TypedSk`: the skip predicate of the leaf events that admits every answer at a typed call of
  a linked function and the answer of the leaf table elsewhere.

## Main results

* `chainSA_of_skip`: the chain at a skip predicate, from its side conditions at the calls of
  `CatName`, the translated and lowered events, and the inner heads.
* `RuttFA.answerOut`, `RuttFA.and_target`: answering the events outside `keep` and restricting to
  target events of a predicate.
* `dec_word_int_toNat`: a word of 64 bits read back as a source integer decodes to the word.
* `linked_of_keepL`: a leaf call kept by `keepL` is a call of a linked function.
* `compRA_extMap_word`, `chainRA_word`: the answers of the translation and the lowering, and of
  the chain, at a word result.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleAns

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.VIR.BlockLoweringExtend (transArgs)
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminComCorrect (ctMapValD)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminComCorrect (ctTransTy)
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgCatToJasmin (catToJasmin)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (CalleeRun CalleeSpec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCallMeets (CalleeKind)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall (ImgRelF)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (ACorr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (Obs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck (segOutsAt siteMap)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLinkReloc (regionProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (atPc goto)
open CatCrypt.Crypto.SecureCompilation.CT (CTLeak)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (tableOf entryCtx EntryVals enc dec)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn wordVal)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry OutTy)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (TreeCallEnv nfCallSig NFCall treeAt
  pureReader eventEnv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeExt (leafSig leafHandler linkReader
  OutRel ExtRE ExtRA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOpt (MapRE MapRA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeChain (CompRE CompRA ExtEv
  linkResOk_of_mem_linkedDecls)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeMont (mfTree innerHead)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFMontify (montEnv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (AllEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvent (IsCallEv AllEvT encAll_wordsOf
  ins_scalar_of_arrArgs)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (EvOK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefBody (imgOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsBack (callEvent)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefBack (BackRE)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSA (RuttSA ruttSA_iff_ruttS)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSAComp (RuttSA.trans_ruttFA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOracle (RuttFA AnsPred contractRACA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCompose (answerOut FrontRE FrontRA
  FrontRR)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRegion (ChainRE ChainRA ChainRR
  eq_none_of_outRel mfTree_castProg)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTarget (symOf symOf_entry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeR3 (keepL)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeContract (contractREG)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTyped (FrontRET frontRET_types)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeAnswer (length_encAll arrArgsOf_words)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeCallsLinked (contractRun)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnFrame (calleeSpec_contractRun_frame)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCompose
open _root_.Hax

/-! ## 1. The chain at a skip predicate -/

/-- **The chain at a skip predicate of the leaf events**: when the program `p` the chain
    `extChain` returns on `p0` passes the gate `regionExportableB`, at every narrowed program `q'`
    of `p` and every valuation in range, the call tree of `p0` at `linkReader` and the tree
    `mfTree` of `q'` are related by `RuttSA Sk` at the relations of the chain, the event
    relation restricted to source events of `ExtEv`. -/
def ChainSA (Sk : (e : leafSig.Event) → leafSig.Resp e → Prop)
    (tE : TreeCallEnv leafSig nfDialect) {Γ : Ctxt nfDialect} {t : NfTy}
    (p0 : NFProg nfDialect Γ [t])
    (p : NFProg jasminDialect (mapCtx (Γ.map catTy)) [mapTy (catTy t)]) : Prop :=
  regionExportableB p = true →
    ∀ (q' : NFProg jasminDialect ((mapCtx (Γ.map catTy)).map NarrowWords.wideTy)
      ([mapTy (catTy t)].map NarrowWords.wideTy)), NarrowWords.narrowPrep p = some q' →
    ∀ (V : Ctxt.Valuation Γ), (∀ (s : NfTy) (v : Ctxt.Var Γ s), InRange s (v.lookup V)) →
    ∀ (tf fuel : Nat), tf ≤ fuel →
      RuttSA Sk (fun e₀ e => ChainRE e₀ e ∧ ExtEv e₀) ChainRA (ChainRR t) (fun o => o = none)
        (treeAt linkReader tE tf p0 V)
        (mfTree fuel q' (NarrowWords.mapVal (ctMapValD (mapVal V))))

/-- **The chain at a skip predicate from its side conditions**, from
    `NFProgCallTreeCompose.ruttSA_extChain_narrowPrep`: let `Sk` admit only the answer of the leaf
    table at the calls of names of `CatName`, let every answer of `Sk` at an event related by the
    translation and the lowering have an answer of `Sk₃` related by the composed answer relation,
    and let `Sk₃` admit only the answer of `montEnv` at inner heads. Then the chain relates the
    call trees at `Sk`. -/
theorem chainSA_of_skip {bi : _root_.Hax.Builtins} (hbi : SubTable bi) (D : List ExtDecl)
    (tE : TreeCallEnv leafSig nfDialect)
    (htE : ∀ (f : String) (as rs : List NfTy) (a : Ctxt.Valuation (d := nfDialect) as),
      tE.call f as rs a = .ret none)
    {Sk : (e : leafSig.Event) → leafSig.Resp e → Prop}
    {Sk₃ : (e : (nfCallSig jasminDialect).Event) → (nfCallSig jasminDialect).Resp e → Prop}
    (hSk : ∀ e a, CatName e.name → Sk e a → a = leafHandler (tableOf bi) e)
    (hh : ∀ e₀ e, CompRE ExtRE (MapRE catToJasmin fun x => ctTransTy x) e₀ e →
      ExtEv e₀ → ∀ a₀, Sk e₀ a₀ → ∃ a, Sk₃ e a ∧
        CompRA ExtRE (MapRE catToJasmin fun x => ctTransTy x) ExtRA
          (MapRA catToJasmin fun x => ctTransTy x) e₀ e a₀ a)
    (hSk₃ : ∀ (f : String) (as rs : List JasminTy) (x : Ctxt.Valuation (d := jasminDialect) as)
      a, innerHead f = true → Sk₃ ⟨f, as, rs, x⟩ a →
        a = (montEnv (fieldEnv CallEnv.empty)).call f as rs x)
    (hD : ∀ d ∈ D, linkResOk d.ret = true)
    {Γ : Ctxt nfDialect} {t : NfTy} {p0 : NFProg nfDialect Γ [t]}
    {p : NFProg jasminDialect (mapCtx (Γ.map catTy)) [mapTy (catTy t)]}
    (hp : (extChain D Γ t).run p0 = some p) :
    ChainSA Sk tE p0 p :=
  fun hB _ hq' V hin tf fuel hle => NFProgCallTreeChain.RuttSA.comp_and
    (NFProgCallTreeCompose.ruttSA_extChain_narrowPrep hbi D tE htE hSk hh hSk₃ hD hp hB hq' V
      hin tf fuel hle)

/-! ## 2. Answering events outside `keep`, and target events of a predicate -/

section RuttFA

variable {E₁ E₂ : EventSig} {R₁ R₂ : Type}

/-- **Answering the source events outside `keep` by a handler whose answers the skip predicate
    admits keeps `RuttFA`**, when every source event related to a target event is kept. -/
theorem RuttFA.answerOut {Sk : (e : E₁.Event) → E₁.Resp e → Prop}
    {h₁ : ∀ e : E₁.Event, E₁.Resp e} {RE : E₁.Event → E₂.Event → Prop}
    {RA : (e₁ : E₁.Event) → (e₂ : E₂.Event) → E₁.Resp e₁ → E₂.Resp e₂ → Prop}
    {RR : R₁ → R₂ → Prop} {Fail : R₁ → Prop} (keep : E₁.Event → Bool)
    (hkeep : ∀ e₁ e₂, RE e₁ e₂ → keep e₁ = true) (hS : ∀ e, keep e = false → Sk e (h₁ e))
    {t₁ : CallTree E₁ R₁} {T : Nat → CallTree E₂ R₂} (h : RuttFA Sk RE RA RR Fail t₁ T) :
    RuttFA Sk RE RA RR Fail (answerOut keep h₁ t₁) T := by
  induction h with
  | ret n hT h => exact .ret n hT h
  | fail h => exact .fail h
  | @vis e₁ e₂ k₁ T K n hT he _ ih =>
    simp only [NFProgCallTreeCompose.answerOut, hkeep _ _ he, ite_true]
    exact .vis n hT he ih
  | @skip e₁ k₁ T _ ih =>
    by_cases hk : keep e₁ = true
    · simp only [NFProgCallTreeCompose.answerOut, hk, ite_true]
      exact .skip ih
    · simp only [NFProgCallTreeCompose.answerOut, hk, Bool.false_eq_true, ite_false]
      exact ih _ (hS e₁ (by simpa using hk))

/-- **A relation with a family of trees whose events satisfy a predicate** holds at the event
    relation restricted to target events that satisfy the predicate. -/
theorem RuttFA.and_target {Sk : (e : E₁.Event) → E₁.Resp e → Prop}
    {RE : E₁.Event → E₂.Event → Prop}
    {RA : (e₁ : E₁.Event) → (e₂ : E₂.Event) → E₁.Resp e₁ → E₂.Resp e₂ → Prop}
    {RR : R₁ → R₂ → Prop} {Fail : R₁ → Prop} {P : E₂.Event → Prop} {t₁ : CallTree E₁ R₁}
    {T : Nat → CallTree E₂ R₂} (h : RuttFA Sk RE RA RR Fail t₁ T) :
    (∀ n, AllEvT P (T n)) → RuttFA Sk (fun e₁ e₂ => RE e₁ e₂ ∧ P e₂) RA RR Fail t₁ T := by
  induction h with
  | ret n hT h => exact fun _ => .ret n hT h
  | fail h => exact fun _ => .fail h
  | @vis e₁ e₂ k₁ T K n hT he _ ih =>
    intro hP
    have h0 := hP (n + 0)
    rw [hT 0] at h0
    refine .vis n hT ⟨he, h0.1⟩ fun a₁ a₂ ha => ih a₁ a₂ ha fun m => ?_
    have hm := hP (n + m)
    rw [hT m] at hm
    exact hm.2 a₂
  | skip _ ih => exact fun hP => .skip fun a ha => ih a ha hP

end RuttFA

/-! ## 3. Reading back a word -/

/-- A word of 64 bits read back as a source integer decodes to the word. -/
theorem dec_word_int_toNat (w : BitVec 64) : dec (.word 64) (.int (w.toNat : Int)) = some w := by
  simp [dec, w.isLt]

/-! ## 4. The typed skip predicate -/

/-- **The typed skip predicate of the leaf events of a module** `m`: at a call of a linked
    function of `m` with the argument types of its parameters and its result type, every
    answer; at every call, the answer of the leaf table of the linked functions. -/
def TypedSk (m : HaxModule) (e : leafSig.Event) (a : leafSig.Resp e) : Prop :=
  (keepL m e = true ∧ ∀ l, m.linked.find? (·.name == e.name) = some l →
      e.argTys = l.params.map (·.2) ∧ e.ret = l.res)
    ∨ a = leafHandler (tableOf (m.linkTable CatCrypt.Crypto.Hax.hax64WExit)) e

/-- A leaf call kept by `keepL` is a call of a linked function of the same name, the first one
    `find?` returns. -/
theorem linked_of_keepL {m : HaxModule} {e : leafSig.Event} (hk : keepL m e = true) :
    ∃ l ∈ m.linked, l.name = e.name ∧ m.linked.find? (·.name == e.name) = some l := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (List.any_eq_true.mp hk))
  exact ⟨l, List.mem_of_find?_eq_some hl,
    beq_iff_eq.mp (List.find?_eq_some_iff_append.mp hl).1, hl⟩

/-- **The answers of the translation and the lowering at a word result**: at a leaf call with a
    word result, every answer has an answer related by the composed answer relation of
    `nfToCatExt` and the lowering to `jasminDialect`, the word transported. -/
theorem compRA_extMap_word {e₁ : leafSig.Event} {e₃ : (nfCallSig jasminDialect).Event}
    (hr : e₁.ret = .word 64)
    (hC : CompRE ExtRE (MapRE catToJasmin fun x => ctTransTy x) e₁ e₃) (a₁ : leafSig.Resp e₁) :
    ∃ a₃, CompRA ExtRE (MapRE catToJasmin fun x => ctTransTy x) ExtRA
      (MapRA catToJasmin fun x => ctTransTy x) e₁ e₃ a₁ a₃ := by
  obtain ⟨n₁, as₁, r₁, xs₁⟩ := e₁
  dsimp only at hr
  subst hr
  obtain ⟨e₂, hE, hM⟩ := id hC
  obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
  obtain ⟨-, has2, hrs2, -⟩ := hE
  dsimp only at has2 hrs2
  subst hrs2
  subst has2
  subst hM
  refine ⟨a₁.map fun y => transArgs catToJasmin.mapTy (fun x => ctTransTy x)
    (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)]),
    fun e₂' hE' _ => ?_⟩
  obtain ⟨n₂', as₂', rs₂', xs₂'⟩ := e₂'
  obtain ⟨-, has2', hrs2', -⟩ := hE'
  dsimp only at has2' hrs2'
  subst hrs2'
  subst has2'
  refine ⟨a₁.map fun y => (HVector.cons y .nil :
    Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)]), fun y hy => ?_, fun y hy => ?_⟩
  · refine ⟨y, ?_, rfl⟩
    rw [hy]
    rfl
  · cases a₁ with
    | none => cases hy
    | some y₀ =>
      cases hy
      rfl

/-- **The answers of the chain at a word result**: at a leaf call with a word result, every
    answer has an answer related by `ChainRA`, the word transported through the translation, the
    lowering and the widening. -/
theorem chainRA_word {e₁ : leafSig.Event} {e₄ : (nfCallSig jasminDialect).Event}
    (hr : e₁.ret = .word 64) (hC : ChainRE e₁ e₄) (a₁ : leafSig.Resp e₁) :
    ∃ a₄, ChainRA e₁ e₄ a₁ a₄ := by
  obtain ⟨n₁, as₁, r₁, xs₁⟩ := e₁
  dsimp only at hr
  subst hr
  obtain ⟨e₃, ⟨e₂, hE, hM⟩, hW⟩ := id hC
  obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
  obtain ⟨-, has2, hrs2, -⟩ := hE
  dsimp only at has2 hrs2
  subst hrs2
  subst has2
  subst hM
  subst hW
  refine ⟨a₁.map fun y => transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
    (transArgs catToJasmin.mapTy (fun x => ctTransTy x)
      (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)])), ?_⟩
  intro e₃' hA' _
  obtain ⟨e₂', hE', hM'⟩ := hA'
  obtain ⟨n₂', as₂', rs₂', xs₂'⟩ := e₂'
  obtain ⟨-, has2', hrs2', -⟩ := hE'
  dsimp only at has2' hrs2'
  subst hrs2'
  subst has2'
  subst hM'
  refine ⟨a₁.map fun y => transArgs catToJasmin.mapTy (fun x => ctTransTy x)
    (HVector.cons y .nil : Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)]),
    fun e₂'' hE'' _ => ?_, fun y hy => ?_⟩
  · obtain ⟨n₂'', as₂'', rs₂'', xs₂''⟩ := e₂''
    obtain ⟨-, has2'', hrs2'', -⟩ := hE''
    dsimp only at has2'' hrs2''
    subst hrs2''
    subst has2''
    refine ⟨a₁.map fun y => (HVector.cons y .nil :
      Ctxt.Valuation (d := catCryptDialect) [catTy (.word 64)]), fun y hy => ?_,
      fun y hy => ?_⟩
    · refine ⟨y, ?_, rfl⟩
      rw [hy]
      rfl
    · cases a₁ with
      | none => cases hy
      | some y₀ =>
        cases hy
        rfl
  · cases a₁ with
    | none => cases hy
    | some y₀ =>
      cases hy
      rfl

end CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleAns
