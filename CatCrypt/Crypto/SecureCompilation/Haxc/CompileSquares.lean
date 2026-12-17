/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Refinement.RelLaxSq
public import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeV1
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFFrontDesugar
public import CatCrypt.Crypto.SecureCompilation.RefinementSquares
public import HaxAscent.Ascent.TableCongr

/-!
# The compiler theorem at an entry as a pasting of lax squares

Five levels, each a relation from the machine entry state, and four squares of plain
relations (`RelLaxSq.LSq`). A square `LSq u f g w` has the lower-level program `u` on top
and the higher-level program `w` at the bottom: every run of `w` from an input related by
`f` is matched by a run of `u` up to `g`. This is the orientation of
`PassChain.Cert.refSq`.

```
 AState ───────────── rowM bytes ───────────────▶ AState × AState
   │ regId σ          back_sq                        │ gBack σ
 AState ─────────────── rowJ E s p ─────────────▶ Valuation [tj]   (union over Idx)
   │ regId σ          chainRow_sq                    │ equal source values
 AState ─────────────── rowN E s q ─────────────▶ Valuation [t]    (union over Idx)
   │ regId σ          front_sq  (NFEntry.sound)      │ v = enc t y
 AState ───────────── E.Runs σ s ───────────────▶ Value
```

The source row of `compile_sq` keeps the entry state (`keepEntry`), as the machine row
`rowM` does, so that a specification square whose right side depends on the entry state
pastes below it. At the hax entry the pair stage of the compiler is such a square
(`pair_sq`), and an ascent result is a square below it (`ascent_sq`).

## Main definitions

* `keepEntry r`: the relation `r` from an entry state, with the entry state kept in the output.
* `rowM bytes`: the machine level, a halting run of the decoded bytes.
* `rowJ`, `rowN`: the Jasmin-dialect level and the source level of the chain.
* `regId σ`: the identity on entry states satisfying the regions of `σ`.
* `outM σ`, `outE σ`: the right side of the compiler square, with the frame conjuncts.

## Main results

* `back_sq`, `read_sq`, `chain_sq`, `chainRow_sq`, `front_sq`: the squares of the levels.
* `compile_sq`: the compiler square at an entry, their vertical composite.
* `compileR_correct'`: the statement of `NFEntry.compileR_correct`, read off `compile_sq`.
* `bytes_of_spec`: a specification square pastes below `compile_sq`.
* `compile_refSq`: `compile_sq` as a square of predicate transformers.
* `pair_sq`, `ascent_sq`: the square of the pair stage and the square of an ascent result.
* `bytes_of_fnCorres'`: the decoded bytes of `compileA` compute the function of an ascent
  result, by `bytes_of_spec` at the vertical composite of `pair_sq` and `ascent_sq`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Refinement CatCrypt.Refinement.WRPRelSemantics CatCrypt.Refinement.RelLaxSq

namespace CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquares

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.PassChain
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgPasses
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminComCorrect (ctMapValD)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminComCorrect (ctTransTy)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (enc PDenP entryCtx EntryVals)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (AbiValOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (entryA)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (RunSafe)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrRun (runA)
open CatCrypt.Crypto.SecureCompilation.SepLogic.Addr (AccessIn)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open Ctxt (Var Valuation)
open _root_.Hax (Value Env Builtins TExpr)

/-! ## The chain square, from `Cert.refSq` -/

/-- **Descent square.** The square of the chain `extChain D` on an accepted program, with the
    Jasmin-dialect program on top and the source program at the bottom, read off
    `PassChain.Cert.refSq` of `extChainCert`. -/
theorem chain_sq {bi : Builtins} (hbi : SubTable bi) (hF : FieldLevel.FieldCalls bi)
    (hW : FieldLevel.FieldCallsWideEq bi) (tf cf : Nat) (hle : tf ≤ cf) {D : List ExtDecl}
    (E' : CallEnv jasminDialect) (hD : ExtAgree bi (catEnvOf E') D) {Γ : Ctxt nfDialect}
    {t : NfTy} {q : NFProg nfDialect Γ [t]}
    {p : NFProg jasminDialect (mapCtx (Γ.map catTy)) [mapTy (catTy t)]}
    (h : (extChain D Γ t).run q = some p) :
    LSq (fun W o => p.denoteAt E' cf W = some o)
      (fun W V => (extChainCert hbi hF hW tf cf hle E' hD Γ t).relIn V W)
      (fun o' o => (extChainCert hbi hF hW tf cf hle E' hD Γ t).relOut o o')
      (fun V o => PDenP bi tf q V = some o) := by
  intro W V o hVW hd
  exact (sq_prog_iff_refSq p q (extChainCert hbi hF hW tf cf hle E' hD Γ t).vIn
    (extChainCert hbi hF hW tf cf hle E' hD Γ t).vOut).2
    ((extChainCert hbi hF hW tf cf hle E' hD Γ t).refSq h) W V o hVW hd

/-- The output relation of the chain certificate relates a Jasmin-dialect result to a source
    result with the same source value. -/
theorem relOut_enc {bi : Builtins} (hbi : SubTable bi) (hF : FieldLevel.FieldCalls bi)
    (hW : FieldLevel.FieldCallsWideEq bi) (tf cf : Nat) (hle : tf ≤ cf) {D : List ExtDecl}
    (E' : CallEnv jasminDialect) (hD : ExtAgree bi (catEnvOf E') D) {Γ : Ctxt nfDialect}
    {t : NfTy} (ht : outTyB t = true) (o : Valuation (d := nfDialect) [t])
    (o' : Valuation (d := jasminDialect) [mapTy (catTy t)])
    (h : (extChainCert hbi hF hW tf cf hle E' hD Γ t).relOut o o') :
    denVal (mapTy (catTy t)) (oneResult o') =
      enc t (Ctxt.Var.lookup (d := nfDialect) (Γ := [t]) (t := t) .here o) := by
  have ht' := outTy_of_outTyB t ht
  obtain ⟨_, rfl, _, rfl, _, rfl, _, rfl, x2, hx2, _, rfl, _, rfl, _, rfl, _, rfl, _, rfl, _,
    rfl, _, rfl, rfl⟩ := h
  rcases x2 with _ | ⟨x, _ | _⟩
  rcases o with _ | ⟨y, _ | _⟩
  exact denVal_ctTransTy t ht' y x hx2.1

/-! ## Levels -/

section Levels

variable (E : NFEntry) (s : E.Src) (σ : AbiLayout)

/-- The index of the middle levels: a fuel `k` of the callees, a program fuel `tf`, and
    declarations `D`, with the facts `NFEntry.sound` gives about them. -/
structure Idx where
  /-- The fuel of the callees. -/
  k : Nat
  /-- The fuel of the source program. -/
  tf : Nat
  /-- The declarations. -/
  D : List ExtDecl
  /-- The program fuel is at most the fuel of the callees. -/
  hle : tf ≤ k
  /-- The declarations agree with those of the entry. -/
  hD : ∀ f as r, declared D f as r = declared (E.decls s) f as r
  /-- The table of the entry is a subtable. -/
  hsub : SubTable (E.bi s k)
  /-- The table, the declarations and the call environment of the entry agree. -/
  hag : ExtAgree (E.bi s k) (catEnvOf (E.env s k)) D

/-- The left side of every square: the same entry state, satisfying the regions of `σ`. -/
def regId : AState → AState → Prop := fun sa sa₂ => sa = sa₂ ∧ σ.Regions sa

/-- The frame conjuncts of the compiler theorem between the entry and the exit state. -/
def Frame (sa sa' : AState) : Prop :=
  sa'.regs "%rsp" = sa.regs "%rsp"
  ∧ (∀ x, SepLogic.X86.Loc.mem x
      ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
    (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
    sa'.mem x = sa.mem x)
  ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
    ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false

/-- Machine level: the decoded bytes halt from `sa`; the output keeps the entry state. -/
def rowM (bytes : List (BitVec 8)) : AState → AState × AState → Prop :=
  fun sa o => o.1 = sa ∧ ∃ prog, decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa o.2

/-- The relation `r` from an entry state, with the entry state kept in the output. -/
def keepEntry {β : Type} (r : AState → β → Prop) : AState → AState × β → Prop :=
  fun sa o => o.1 = sa ∧ r sa o.2

/-- The value side of the compiler square: `σ` reads the value back, with the frame. -/
def outM : AState × AState → Value → Prop :=
  fun o v => σ.ResultOf o.1 o.2 v ∧ Frame σ o.1 o.2

/-- The right side of the compiler square between the machine row and the source row that
    keeps the entry state: the same entry state, and `outM σ`. -/
def outE : AState × AState → AState × Value → Prop :=
  fun o o' => o.1 = o'.1 ∧ outM σ o o'.2

/-- The valuations of the Jasmin-dialect level that `σ` reads off an entry state. -/
def readJ {Γ : Ctxt jasminDialect} : AState → Valuation Γ → Prop := fun sa W => AbiValOf σ sa W

/-- The valuations of the source level that hold the encodings of an environment `σ` reads
    off an entry state. -/
def readN : AState → Valuation (entryCtx (abiEntry σ)) → Prop :=
  fun sa V => ∃ e : Env, σ.EnvOf sa e ∧ EntryVals e (abiEntry σ) V

variable {σ}

/-- Jasmin-dialect level: the structured program `p` from a valuation read off the entry
    state, at the call environment and fuel of some index. -/
def rowJ {tj : JasminTy} (p : NFProg jasminDialect (nfCtx σ) [tj]) :
    AState → Valuation (d := jasminDialect) [tj] → Prop :=
  fun sa o => ∃ i : Idx E s,
    Relation.Comp (readJ σ) (fun W o => p.denoteAt (E.env s i.k) i.k W = some o) sa o

/-- Source level of the chain: the translated program `q` from a valuation read off the entry
    state, at the table and fuel of some index. -/
def rowN (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]) :
    AState → Valuation (d := nfDialect) [q.1] → Prop :=
  fun sa o => ∃ i : Idx E s,
    Relation.Comp (readN σ) (fun V o => PDenP (E.bi s i.k) i.tf q.2 V = some o) sa o

/-- The right side of the back-half square. -/
def gBack {tj : JasminTy} : AState × AState → Valuation (d := jasminDialect) [tj] → Prop :=
  fun o x => outM σ o (denVal tj (oneResult x))

/-! ## The squares -/

/-- **Back-half square.** The decoded bytes of `compileRegion` on top, the structured program
    at the bottom. Library: `compileRegion_correct_wide`, `NFProg.denoteAt_of_callFree`,
    `callFree_of_compileRegion`. -/
theorem back_sq {tj : JasminTy} {p : NFProg jasminDialect (nfCtx σ) [tj]} {a : AbiNames}
    {P : Lprog} {bytes : List (BitVec 8)} (hJ : compileRegion σ a p = some (P, bytes))
    (hn : narrowArrB tj = false) :
    LSq (rowM bytes) (regId σ) (gBack (σ := σ)) (rowJ E s p) := by
  rintro sa _ o ⟨rfl, hreg⟩ ⟨i, W, hW, ho⟩
  rw [NFProg.denoteAt_of_callFree p (callFree_of_compileRegion hJ) _ CallEnv.empty] at ho
  obtain ⟨prog, sa', hd, hh, hR, hF⟩ := compileRegion_correct_wide hJ sa W hW hreg i.k ho hn
  exact ⟨(sa, sa'), ⟨rfl, prog, hd, hh⟩, hR, hF⟩

/-- **Reading square.** A valuation of the source level read off an entry state is the image,
    along the input relation of the chain certificate, of a valuation of the Jasmin-dialect
    level read off that state. Library: `abiValOf_mapVal`, `inRange_entry`. -/
theorem read_sq {bi : Builtins} (hbi : SubTable bi) (hF : FieldLevel.FieldCalls bi)
    (hW : FieldLevel.FieldCallsWideEq bi) (tf cf : Nat) (hle : tf ≤ cf) {D : List ExtDecl}
    (E' : CallEnv jasminDialect) (hD : ExtAgree bi (catEnvOf E') D) (t : NfTy) :
    LSq (readJ σ) (regId σ)
      (fun W V => (extChainCert hbi hF hW tf cf hle E' hD (entryCtx (abiEntry σ)) t).relIn V W)
      (readN σ) := by
  rintro sa _ V ⟨rfl, -⟩ ⟨e, he, hV⟩
  exact ⟨ctMapValD (mapVal V), abiValOf_mapVal he V hV,
    ⟨V, rfl, V, rfl, V, rfl, V, rfl, mapVal V, ⟨rfl, inRange_entry he V hV⟩, mapVal V, rfl,
      ctMapValD (mapVal V), rfl,
      ctMapValD (mapVal V), rfl, ctMapValD (mapVal V), rfl, ctMapValD (mapVal V), rfl,
      ctMapValD (mapVal V), rfl, ctMapValD (mapVal V), rfl, rfl⟩⟩

variable {E s}

/-- **The row of the chain.** The horizontal composite of the reading square with the descent
    square at each index, joined over the indices, with the right side weakened to equal
    source values. -/
theorem chainRow_sq {q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]}
    (hq : E.toNF σ s = some q) {p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)]}
    (hp : (extChain (E.decls s) _ q.1).run q.2 = some p) :
    LSq (rowJ E s p) (regId σ)
      (fun o' o => denVal (mapTy (catTy q.1)) (oneResult o') =
        enc q.1 (Ctxt.Var.lookup (d := nfDialect) (Γ := [q.1]) (t := q.1) .here o))
      (rowN E s q) := by
  refine LSq.iSup (ι := Idx E s) fun i => ?_
  have hp' : (extChain i.D _ q.1).run q.2 = some p := by rw [extChain_congr i.hD]; exact hp
  have hR := read_sq (σ := σ) i.hsub (E.fieldCalls σ s q hq i.k) (E.fieldCallsWide σ s q hq i.k)
    i.tf i.k i.hle (E.env s i.k) i.hag q.1
  have hC := chain_sq i.hsub (E.fieldCalls σ s q hq i.k) (E.fieldCallsWide σ s q hq i.k)
    i.tf i.k i.hle (E.env s i.k) i.hag hp'
  have hRC := LSq.hcomp hR hC
  exact hRC.mono (fun _ _ h => h) fun o' o h =>
    relOut_enc i.hsub (E.fieldCalls σ s q hq i.k) (E.fieldCallsWide σ s q hq i.k) i.tf i.k i.hle
      (E.env s i.k) i.hag (extChain_outTyB hp') o o' h

/-- **Front square** (the level change from the source reading to `NFProg`). Every source
    run is matched by a run of the translated program at some index. Library:
    `NFEntry.sound`. -/
theorem front_sq {q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t]}
    (hq : E.toNF σ s = some q) :
    LSq (rowN E s q) (regId σ)
      (fun o v => v = enc q.1 (Ctxt.Var.lookup (d := nfDialect) (Γ := [q.1]) (t := q.1) .here o))
      (E.Runs σ s) := by
  rintro sa _ v ⟨rfl, hreg⟩ hrun
  obtain ⟨k, D, e, V, y, hD, hsub, hag, he, hV, ⟨tf, hle, hpd⟩, hv⟩ :=
    E.sound σ s q hq sa v hreg hrun
  exact ⟨_, ⟨⟨k, tf, D, hle, hD, hsub, hag⟩, V, ⟨e, he, hV⟩, hpd⟩, hv⟩

/-! ## The pasted square -/

/-- **The compiler square at an entry.** The decoded bytes of `E.compileR` on top, the source
    semantics at the bottom with the entry state kept: the vertical composite of the
    back-half square, the row of the chain and the front square, at which the entry state of
    the output is that of the machine row. -/
theorem compile_sq {fname : String} {P : Lprog} {bytes : List (BitVec 8)}
    (hc : E.compileR s σ fname = some (P, bytes)) :
    LSq (rowM bytes) (regId σ) (outE σ) (keepEntry (E.Runs σ s)) := by
  rw [NFEntry.compileR_eq_bind] at hc
  obtain ⟨q, hq, hc⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨p, hp, hJ⟩ := Option.bind_eq_some_iff.mp hc
  have h := ((back_sq E s (compileRegion_of_compileRegionRO hJ)
    (narrowArrB_mapTy_catTy _)).vcomp (chainRow_sq hq hp)).vcomp
    (front_sq hq)
  rw [lsq_iff] at h ⊢
  rintro _ _ ⟨sa, v⟩ ⟨rfl, hreg⟩ ⟨rfl, hrun⟩
  obtain ⟨o, ho, y, ⟨x, hB, hxy⟩, rfl⟩ :=
    h sa sa v ⟨sa, ⟨sa, ⟨rfl, hreg⟩, rfl, hreg⟩, rfl, hreg⟩ hrun
  refine ⟨o, ho, ho.1, ?_⟩
  change outM σ o (denVal _ (oneResult x)) at hB
  rw [hxy] at hB
  exact hB

/-- The statement of `NFEntry.compileR_correct`, read off `compile_sq`. -/
theorem compileR_correct' (E : NFEntry) (s : E.Src) (σ : AbiLayout) (fname : String)
    (P : Lprog) (bytes : List (BitVec 8)) (hc : E.compileR s σ fname = some (P, bytes))
    (sa : AState) (hsep : σ.Regions sa) (v : Value) (hrun : E.Runs σ s sa v) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' v
      ∧ sa'.regs "%rsp" = sa.regs "%rsp"
      ∧ (∀ x, SepLogic.X86.Loc.mem x
          ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
        (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
        sa'.mem x = sa.mem x)
      ∧ ∃ body frame fuel s zf, runA frame body fuel (entryA σ sa) false = some (s, zf)
        ∧ RunSafe frame body (AccessIn (layoutMem σ sa) frame body) fuel (entryA σ sa) false := by
  obtain ⟨⟨_, sa'⟩, ⟨rfl, prog, hd, hh⟩, -, hR, hsp, hkeep, hA⟩ :=
    compile_sq hc sa sa (sa, v) ⟨rfl, hsep⟩ ⟨rfl, hrun⟩
  exact ⟨prog, sa', hd, hh, hR, hsp, hkeep, hA⟩

/-- **Compiled bytes compute a specification.** A specification square below the source
    semantics, with the entry state kept, pastes with the compiler square. -/
theorem bytes_of_spec {fname : String} {P : Lprog} {bytes : List (BitVec 8)}
    (hc : E.compileR s σ fname = some (P, bytes)) {A B : Type} {fS : AState → A → Prop}
    {gS : AState × Value → B → Prop} {spec : A → B → Prop}
    (hS : LSq (keepEntry (E.Runs σ s)) fS gS spec) :
    LSq (rowM bytes) (Relation.Comp (regId σ) fS) (Relation.Comp (outE σ) gS) spec :=
  (compile_sq hc).vcomp hS

/-- The compiler square as a square of predicate transformers. -/
theorem compile_refSq {fname : String} {P : Lprog} {bytes : List (BitVec 8)}
    (hc : E.compileR s σ fname = some (P, bytes)) :
    WRPTransformers.Sq (.mk (boxTrans (rowM bytes))) (relVHom (regId σ)) (relVHom (outE σ))
      (.mk (boxTrans (keepEntry (E.Runs σ s)))) :=
  (lsq_iff_refSq _ _ _ _).1 (compile_sq hc)

end Levels

/-! ## The pair stage and the ascent square at the hax entry -/

open _root_.Hax.Ascent (FnCorres HaxEnc callsOK fnCorres_congr)
open _root_.Hax.InlineLocalClosures (denoteSpine)
open CatCrypt.Crypto.Hax (HaxModule hax64WExit spineLamFree)

/-- **The square of the pair stage.** The source semantics of the module of the stages under
    their layout on top, the source semantics of `m` under `σ` at the bottom, both with the
    entry state kept: every state from which the layout of the stages reads back the value
    on top is one from which `σ` reads back the value at the bottom. Library:
    `haxRuns_pairStage`. -/
theorem pair_sq (m : HaxModule) (σ : AbiLayout) :
    LSq (keepEntry (haxEntry.Runs (pairStage m σ).2 (pairStage m σ).1)) (regId σ)
      (fun o o' => o.1 = o'.1 ∧
        ∀ sa', (pairStage m σ).2.ResultOf o.1 sa' o.2 → σ.ResultOf o.1 sa' o'.2)
      (keepEntry (haxRuns σ m)) := by
  rintro _ _ ⟨sa, v⟩ ⟨rfl, -⟩ ⟨rfl, hrun⟩
  obtain ⟨x, hx, hback⟩ := haxRuns_pairStage hrun
  exact ⟨(sa, x), ⟨rfl, hx⟩, rfl, hback⟩

/-- **Ascent square.** A function correspondence of the extracted body, under a table that
    is `hax64WExit` at every called name, is the square with the source semantics of the
    module of `te` on top and the graph of the function `f` at the bottom. Library:
    `fnCorres_congr`, `denoteSpine_eq_denote'`, `haxRuns_single`. -/
theorem ascent_sq {A β : Type} [HaxEnc β] (te : TExpr) (σ : AbiLayout)
    (hw : WordArrResult σ (bindConsts σ.consts te) ∨
      WordScalResult σ (bindConsts σ.consts te))
    (hsp : spineLamFree te.erase = true)
    (bi : Builtins) (ok : String → Bool) (hag : ∀ f, ok f = true → bi f = hax64WExit f)
    (hcalls : callsOK ok te.erase = true)
    (entry : A → Env) (G : A → Prop) (f : A → β) (hf : FnCorres bi te.erase entry G f)
    (hn : narrowOk te σ = false) :
    LSq (keepEntry (haxRuns σ te)) (fun sa a => σ.Regions sa ∧ G a ∧ σ.EnvOf sa (entry a))
      (fun o b => o.2 = HaxEnc.enc b) (fun a b => b = f a) := by
  rintro sa a _ ⟨hsep, hG, henv⟩ rfl
  have he : narrowEntry te σ sa = sa := by simp [narrowEntry, hn]
  obtain ⟨fuel, hr⟩ := fnCorres_congr hag hcalls hf a hG
  have hrun : (denoteSpine hax64WExit fuel te.erase).run (entry a) =
      (.val (HaxEnc.enc (f a)), (_root_.Hax.denote' hax64WExit fuel te.erase (entry a)).2) := by
    rw [denoteSpine_eq_denote' _ _ _ hsp]
    exact Prod.ext (hr fuel (Nat.le_refl fuel)) rfl
  exact ⟨(sa, _), ⟨rfl, (haxRuns_single σ te sa _).mpr ⟨entry a, fuel, _,
    (by rw [he]; exact henv), hrun, isControlFlow_false_of_wordResult hw hsep henv hrun⟩⟩, rfl⟩

/-- **Compiled bytes compute the function of an ascent result.** The statement of
    `bytes_of_fnCorres`: `compileA` on `te` is the compiler at the hax entry on the module of
    the stages, and `bytes_of_spec` pastes the vertical composite of `pair_sq` and
    `ascent_sq` below its compiler square. -/
theorem bytes_of_fnCorres' {A β : Type} [HaxEnc β] (te : TExpr) (σ : AbiLayout)
    (fname : String) (P : Lprog) (bytes : List (BitVec 8))
    (hc : compileA te σ fname = some (P, bytes))
    (hw : WordArrResult σ (bindConsts σ.consts te) ∨
      WordScalResult σ (bindConsts σ.consts te))
    (hsp : spineLamFree te.erase = true)
    (bi : Builtins) (ok : String → Bool) (hag : ∀ f, ok f = true → bi f = hax64WExit f)
    (hcalls : callsOK ok te.erase = true)
    (entry : A → Env) (G : A → Prop) (f : A → β) (hf : FnCorres bi te.erase entry G f)
    (sa : AState) (hsep : σ.Regions sa) (a : A) (hG : G a) (henv : σ.EnvOf sa (entry a))
    (hn : narrowOk te σ = false := by rfl) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ σ.ResultOf sa sa' (HaxEnc.enc (f a)) := by
  have hc' := (linkedNil_compileARegion_eq (pairStage_linked (te : HaxModule) σ) _ _).symm.trans hc
  have h := bytes_of_spec hc' ((pair_sq (te : HaxModule) σ).vcomp
    (ascent_sq te σ hw hsp bi ok hag hcalls entry G f hf hn))
  obtain ⟨⟨s₀, sa'⟩, ⟨h₀, prog, hd, hh⟩, ⟨s₁, x⟩, ⟨h₁, hR, -⟩, ⟨s₂, v⟩, ⟨h₂, hback⟩, hv⟩ :=
    h sa a (f a)
      ⟨sa, ⟨rfl, (pairStage_regions _ σ sa).2 hsep⟩, sa, ⟨rfl, hsep⟩, hsep, hG, henv⟩ rfl
  dsimp only at h₀ h₁ h₂ hR hback hv hh
  subst h₀ h₁ h₂ hv
  exact ⟨prog, sa', hd, hh, hback _ hR⟩

end CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquares
