/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.CrateStructs
public import CatCrypt.Crypto.SecureCompilation.Haxc.ClosedConsts
public import CatCrypt.Crypto.SecureCompilation.Haxc.BoolEntry

/-!
# The three source rewrites of a crate module, composed

A module of a crate function passes three source rewrites before `compileA`: the entry gets
words at its Boolean interface (`BoolEntry.boolModule`), the closed constants of the crate are
bound at the head of the entry and of each function (`ClosedConsts.bindModule`), and the
records of all bodies become tuples (`CrateStructs.structModule`). `rewriteModule` applies them
in this order.

The source semantics of the original module, `haxRunsR`, reads the entry from the Booleans
that the entry state encodes (as `BoolEntry.boolRuns`), over the values of the constants the
rewritten entry binds (as `ClosedConsts.haxRunsC`), with the struct heads answered on tuples
(as `CrateStructs.haxRunsStruct`). Under the check `rewriteOk` a run of it is a source run of
the rewritten module to the encoded result (`haxRuns_rewriteModule`), and `compileA` on the
rewritten module reads the run back (`haxc_correct_rewrite`).

The constant and Boolean steps compose through the base table: the reference table of a module
with constants answers the call `Ne` of the Boolean rebinding by the base table
(`neWord_tableC`), and the decoding of the Boolean parameters commutes with the overlay of the
constant values (`decEnv_overlay`). The struct step is last, so its theorem reads the other
two over the base table of the struct heads.

## Main definitions

* `rewriteModule`: the three rewrites of a module.
* `rewriteOk`: the check of their side conditions.
* `RunsSrc`, `haxRunsR`: the source semantics of a module with Booleans at its entry,
  constants and records.

## Main results

* `runs_bindModule_of`: a run with constants is a run of the module with bound bodies, over
  every base table.
* `runs_boolBind_of`: a run of `RunsSrc` is a run of the module with bound bodies and words at
  its entry, to the encoded result.
* `haxRuns_rewriteModule`: a run of `haxRunsR` is a source run of the rewritten module.
* `haxc_correct_rewrite`: the compiler theorem on the rewritten module.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.CrateRewrite

open _root_.Hax (TExpr Value Env Builtins StructFieldTys structHead? structBi)
open _root_.Hax.InlineLocalClosures (denoteSpine)
open CatCrypt.Crypto.Hax (HaxModule hax64WExit LinkedFn)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc.CrateStructs (structModule structModuleOk
  haxRunsStruct haxRuns_structModule)
open CatCrypt.Crypto.SecureCompilation.Haxc.ClosedConsts (bindModule tableC refBiC constsEnv
  closedConsts overlay run_bindClosed table_bindModule narrowEntry_bindModule outVal_eq_some)
open CatCrypt.Crypto.SecureCompilation.Haxc.BoolEntry (boolModule boolOk boolEntry boolParams
  neCall NeWord WordArgs decEnv BoolTyped encRes run_boolEntry_val narrowEntry_boolModule
  boolModule_linked neWord_hax64WExit)

/-! ## The rewrite -/

/-- **The three rewrites of a module**: words at the Boolean interface of the entry, then the
    closed constants of `consts` bound at the head of the entry and of each function, then the
    records of the struct layout `sf` as tuples. -/
def rewriteModule (sf : StructFieldTys) (consts : List (String × TExpr)) (σ : AbiLayout)
    (m : HaxModule) : HaxModule :=
  structModule sf (bindModule consts σ (boolModule m))

/-- **The check of the three rewrites**: the call `Ne` of the Boolean rebinding has its
    meaning in the module (`boolOk`), the struct rewrite of the module with bound constants
    passes `structModuleOk`, and `Ne` is no struct head. -/
def rewriteOk (sf : StructFieldTys) (consts : List (String × TExpr)) (σ : AbiLayout)
    (m : HaxModule) : Bool :=
  boolOk m && structModuleOk sf (bindModule consts σ (boolModule m))
    && (structHead? sf neCall).isNone

/-- The rewrites keep the linked functions. -/
theorem rewriteModule_linked (sf : StructFieldTys) (consts : List (String × TExpr))
    (σ : AbiLayout) (m : HaxModule) : (rewriteModule sf consts σ m).linked = m.linked := by
  simp only [rewriteModule, structModule, bindModule, boolModule_linked]

/-! ## The source semantics -/

/-- **The source semantics of a module with Booleans at its entry and constants, over the base
    table `bi`**: an environment that `σ` reads off the entry state binds the Boolean
    parameters to words, the constants that the entry with words at its interface binds have
    the values `ρ` of their bodies, and the entry runs from the Booleans of these words over
    `ρ` to `v`, a Boolean where the result type is one. -/
def RunsSrc (bi : Builtins) (consts : List (String × TExpr)) (σ : AbiLayout) (m : HaxModule)
    (sa : AState) (v : Value) : Prop :=
  ∃ env fuel fuelC ρ env', σ.EnvOf (narrowEntry m σ sa) env ∧
    WordArgs (boolParams m.entry) env ∧
    constsEnv (tableC consts m bi fuelC) fuel
      (closedConsts σ.envNames consts (boolModule m).entry) Env.empty = some ρ ∧
    (denoteSpine (tableC consts m bi fuelC) fuel m.entry.erase).run
      (overlay (decEnv (boolParams m.entry) env) ρ) = (.val v, env') ∧
    v.isControlFlow = false ∧ BoolTyped m.entry v

/-- **The source semantics of a module with Booleans at its entry, constants and records**:
    `RunsSrc` over the struct heads of `sf` on tuples (`Hax.structBi`) over `hax64WExit`. -/
def haxRunsR (sf : StructFieldTys) (consts : List (String × TExpr)) (σ : AbiLayout)
    (m : HaxModule) (sa : AState) (v : Value) : Prop :=
  RunsSrc (structBi sf hax64WExit) consts σ m sa v

/-! ## The constant step over a base table -/

/-- **A run with constants is a run of the module with bound bodies**, over every base table:
    from an environment that `σ` reads off the entry state, with the values `ρ` of the bound
    constants. -/
theorem runs_bindModule_of (bi : Builtins) (consts : List (String × TExpr)) (σ : AbiLayout)
    (m : HaxModule) (sa : AState) (v : Value) {env : Env} {fuel fuelC : Nat} {ρ env' : Env}
    (henv : σ.EnvOf (narrowEntry m σ sa) env)
    (hρ : constsEnv (tableC consts m bi fuelC) fuel
      (closedConsts σ.envNames consts m.entry) Env.empty = some ρ)
    (hr : (denoteSpine (tableC consts m bi fuelC) fuel m.entry.erase).run (overlay env ρ) =
      (.val v, env'))
    (hv : v.isControlFlow = false) :
    HaxModule.Runs bi σ (bindModule consts σ m) (narrowEntry (bindModule consts σ m) σ sa) v := by
  have hk := run_bindClosed (tableC consts m bi fuelC) fuel σ.envNames consts m.entry env
    fun x hx => by
      cases he : env x with
      | none => rfl
      | some w => exact absurd (henv.2.2 x (by simp [he])) hx
  rw [hρ, Option.bind_some, hr, outVal_eq_some.2 ⟨rfl, hv⟩] at hk
  simp only [HaxModule.Runs, narrowEntry_bindModule, table_bindModule]
  exact ⟨env, fuel, fuelC, _, henv, Prod.ext (outVal_eq_some.1 hk).1 rfl, hv⟩

/-! ## The Boolean step with constants -/

/-- At a name no function of `fs` has, the reference table with constants is `bi`. -/
theorem refBiC_of_find_none (consts : List (String × TExpr)) (fs : List CatCrypt.Crypto.Hax.ModFn)
    (bi : Builtins) (fuel n : Nat) {g : String} (hg : fs.find? (·.name == g) = none)
    (vals : List Value) : refBiC consts fs bi fuel n g vals = bi g vals := by
  cases n <;> simp only [refBiC, hg]

/-- Where `boolOk` holds and `Ne` is no struct head, each Boolean parameter is rebound by the
    disequality of the table with constants over the struct heads. -/
theorem neWord_tableC {sf : StructFieldTys} {consts : List (String × TExpr)} {m : HaxModule}
    (hok : boolOk m = true) (hne : structHead? sf neCall = none) (fuelC : Nat) :
    ∀ x ∈ boolParams m.entry, NeWord (tableC consts m (structBi sf hax64WExit) fuelC) := by
  intro x hx n hn
  simp only [boolOk, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, List.all_eq_true,
    bne_iff_ne] at hok
  rcases hok with h | ⟨hf, hl⟩
  · simp [h] at hx
  · rw [tableC, refBiC_of_find_none _ _ _ _ _ (by simpa using hf), HaxModule.linkTable,
      CatCrypt.Crypto.Hax.linkBi_of_find_none _ _ (by simpa using hl)]
    simp only [structBi, hne]
    exact neWord_hax64WExit n hn

/-- The decoding of the Boolean parameters commutes with the overlay of constant values when
    the environment binds each Boolean parameter to a word. -/
theorem decEnv_overlay {B : List String} {env : Env} (ρ : Env) (hw : WordArgs B env) :
    decEnv B (overlay env ρ) = overlay (decEnv B env) ρ := by
  funext x
  simp only [decEnv, overlay]
  split
  · rename_i hx
    obtain ⟨n, -, h⟩ := hw x (by simpa using hx)
    simp [h]
  · rfl

/-- The overlay of constant values keeps the words of the Boolean parameters. -/
theorem wordArgs_overlay {B : List String} {env : Env} (ρ : Env) (hw : WordArgs B env) :
    WordArgs B (overlay env ρ) := by
  intro x hx
  obtain ⟨n, hn, h⟩ := hw x hx
  exact ⟨n, hn, by simp [overlay, h]⟩

/-- The Boolean rewrite keeps the table with constants. -/
theorem tableC_boolModule (consts : List (String × TExpr)) (m : HaxModule) (bi : Builtins)
    (fuelC : Nat) : tableC consts (boolModule m) bi fuelC = tableC consts m bi fuelC := by
  unfold boolModule
  split <;> rfl

/-- **A run with Booleans and constants is a run of the module with bound bodies and words at
    its entry**, to the encoded result, over every base table whose table with constants
    answers `Ne` by the disequality. -/
theorem runs_boolBind_of {bi : Builtins} {consts : List (String × TExpr)} {σ : AbiLayout}
    {m : HaxModule} {sa : AState} {v : Value} (hok : boolOk m = true)
    (hne : ∀ fuelC, ∀ x ∈ boolParams m.entry, NeWord (tableC consts m bi fuelC))
    (h : RunsSrc bi consts σ m sa v) :
    HaxModule.Runs bi σ (bindModule consts σ (boolModule m))
      (narrowEntry (bindModule consts σ (boolModule m)) σ sa) (encRes m.entry v) := by
  obtain ⟨env, fuel, fuelC, ρ, env', henv, hw, hρ, hr, hcf, hv⟩ := h
  obtain ⟨⟨env'', h'⟩, hcf'⟩ := run_boolEntry_val _ fuel m.entry (hne fuelC)
    (wordArgs_overlay ρ hw) (by rwa [decEnv_overlay ρ hw]) hv hcf
  have he : (boolModule m).entry = boolEntry m.entry := by simp [boolModule, hok]
  refine runs_bindModule_of bi consts σ (boolModule m) sa _ (env' := env'')
    (by rwa [narrowEntry_boolModule])
    (by rwa [tableC_boolModule]) ?_ hcf'
  rw [tableC_boolModule, he]
  exact h'

/-! ## The composed theorems -/

/-- **A run of the source with Booleans, constants and records is a source run of the
    rewritten module**, to the encoded result, under the check `rewriteOk`. -/
theorem haxRuns_rewriteModule {sf : StructFieldTys} {consts : List (String × TExpr)}
    {σ : AbiLayout} {m : HaxModule} {sa : AState} {v : Value}
    (hok : rewriteOk sf consts σ m = true) (h : haxRunsR sf consts σ m sa v) :
    haxRuns σ (rewriteModule sf consts σ m) sa (encRes m.entry v) := by
  simp only [rewriteOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hok
  exact haxRuns_structModule hok.1.2 (runs_boolBind_of hok.1.1 (neWord_tableC hok.1.1 hok.2) h)

section Correct

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (HaltsO)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (tabOracle LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.Haxc.AccessBytes (HaltsIn)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)

/-- **The compiler theorem on the three rewrites of a module.** Under the check `rewriteOk`,
    when `compileA` returns bytes on the rewritten module, every run of the source with
    Booleans at its entry, constants and records (`haxRunsR`) is read back at the encoding of
    its result (`BoolEntry.encRes`), with the conclusion of `haxc_correct_auto_access`. -/
theorem haxc_correct_rewrite (sf : StructFieldTys) (consts : List (String × TExpr))
    (m : HaxModule) (σ : AbiLayout) (fname : String) (P : Lprog) (bytes : List (BitVec 8))
    (hok : rewriteOk sf consts σ m = true)
    (hc : compileA (rewriteModule sf consts σ m) σ fname = some (P, bytes))
    (sa : AState) (hsep : σ.Regions sa) (v : Value) (hrun : haxRunsR sf consts σ m sa v)
    (hnd : (m.linked.map (·.name)).Nodup := by exact List.nodup_nil)
    (hk : ∀ l ∈ m.linked, LinkedKernel l := by exact fun _ h => nomatch h) :
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' (encRes m.entry v)
        ∧ sa'.regs "%rsp" = sa.regs "%rsp"
        ∧ (∀ x, SepLogic.X86.Loc.mem x
            ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
          (∀ p ∈ σ.regions,
            SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
          sa'.mem x = sa.mem x)
        ∧ HaltsIn (layoutMem σ sa) prog 0 sa sa')
      ∨ ∃ cs : List CalleeData, cs.Sublist (m.linked.filterMap LinkedFn.calleeData)
          ∧ cs ≠ [] ∧ (cs.map (·.name)).Nodup
          ∧ ∃ (pc Q : List RInstr) (k : String → Nat) (q : String → List RInstr),
            (∀ c ∈ cs, decodeLprog c.bytes = some (q c.name))
            ∧ decodeLprog (cs.flatMap (·.bytes)) = some Q
            ∧ (∀ c ∈ cs, ∃ A B,
              Q = A ++ shiftProg A.length (q c.name) ++ B ∧ A.length = k c.name)
            ∧ prog = pc ++ shiftProg pc.length Q
            ∧ (∃ sa', HaltsC aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' (encRes m.entry v))
            ∧ ∃ sa', HaltsO aMachine (tabOracle cs pc.length k q) pc 0 sa sa'
              ∧ σ.ResultOf sa sa' (encRes m.entry v)) := by
  have hl := rewriteModule_linked sf consts σ m
  have h := haxc_correct_auto_access (rewriteModule sf consts σ m) σ fname P bytes hc sa hsep _
    (haxRuns_rewriteModule hok hrun) (by rwa [hl]) (by rwa [hl])
  rwa [hl] at h

end Correct

end CatCrypt.Crypto.SecureCompilation.Haxc.CrateRewrite
