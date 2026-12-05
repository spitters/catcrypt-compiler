/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.R3UCallFree
public import CatCrypt.Crypto.SecureCompilation.Haxc.NarrowStage

/-!
# The conclusion of `R3StatementFA TypedAns` at a module without linked functions, with narrow
parameters

On a module whose narrow parameters are read at their widths (`narrowOk`), `compileA` compiles
the module of the narrow stage (`narrowStage`) under the layout without widths. The call tree of
the entry of that module is the call tree of the entry of the source module from the
environment in which each narrow parameter is cut to its width (`nfTree_maskArgs`): the
bindings `maskArgs` call `maskCall`, which the tree table of the module answers without an
event. An environment that the layout reads off the entry state at the widths is such a cut of
an environment that the layout reads off the entry state itself (`exists_envOf_maskRel`).

## Main results

* `nfTree_maskArgs`: the call tree of `maskArgs σ L te` is the call tree of `te` from the
  environment with the narrow parameters cut.
* `compileA_narrowStage`: `compileA` at the module and layout of the narrow stage is `compileA`.
* `R3Concl`: the conclusion of `R3StatementFA TypedAns` at a module, a layout and bytes.
* `r3FA_of_narrowStage`: the conclusion at the narrow stage gives the conclusion at the module,
  for any linked functions.
* `r3FA_callFreeK_narrow`: the conclusion at a module without a pair tail after the narrow
  stage whose staged chain output has no `call`.
* `r3FA_callFree_narrow`: the same at a module without linked functions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.R3UNarrow

open _root_.Hax (TExpr Value Env ImpExpr Builtins)
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (entryCtx)
open CatCrypt.Crypto.Hax (HaxModule hax64WExit)
open CatCrypt.Crypto.Hax.NFInline (crateOp)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeContract (contractREG)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOracle (RuttFA SkipAns TypedAns
  contractRACA)

/-- The tree table of a module answers `maskCall` by the leaf of its base table when no
    function and no linked function of the module has that name. -/
theorem moduleTreeTable_mask {m : HaxModule} (hf : m.fns.all (·.name != maskCall) = true)
    (hl : m.linked.all (·.name != maskCall) = true) (bi : Builtins) (fuelC : Nat)
    (vals : List Value) : moduleTreeTable m bi fuelC maskCall vals = .ret (bi maskCall vals) := by
  simp only [List.all_eq_true, bne_iff_ne, ne_eq] at hf hl
  have hf' : m.fns.find? (·.name == maskCall) = none :=
    List.find?_eq_none.mpr fun f h => by simpa using hf f h
  have hl' : m.linked.find? (·.name == maskCall) = none :=
    List.find?_eq_none.mpr fun l h => by simpa using hl l h
  have hb : linkTreeTable m bi maskCall vals = .ret (bi maskCall vals) := by
    simp only [linkTreeTable, hl']
  unfold moduleTreeTable
  cases m.depth with
  | zero => simp only [refBiT, hf', hb]
  | succ n => simp only [refBiT, hf', hb]

/-- **The call tree of the bindings `maskArgs`.** At a tree table that answers `maskCall` by the
    leaf of `hax64WExit`, for parameters with distinct names whose widths are at most `64`, the
    call tree of `maskArgs σ L te` from `E` is the call tree of `te` from an environment `E'` in
    `MaskRel` with `E`. -/
theorem nfTree_maskArgs {Ev : EventSig} {σ : AbiLayout} {bt : TreeTable Ev}
    (hbt : ∀ vals, bt maskCall vals = .ret (hax64WExit maskCall vals)) (fuel : Nat)
    (te : TExpr) :
    ∀ (L : List AbiArg), (L.map (·.name)).Nodup →
      (∀ a ∈ L, ∀ w, σ.widthOf a.reg = some w → w ≤ 64) →
      ∀ (E E' : Env), MaskRel σ L E E' →
        nfTree bt fuel (maskArgs σ L te).erase E = nfTree bt fuel te.erase E'
  | [], _, _, E, E', h => by
      have : E = E' := funext fun y => (h y).2 fun a ha => by simp at ha
      subst this
      rfl
  | a :: as, hnd, hw, E, E', h => by
      have hnd2 := List.nodup_cons.mp (show (a.name :: as.map (·.name)).Nodup from hnd)
      have hnd' := hnd2.2
      have hnot : ∀ b ∈ as, b.name ≠ a.name := fun b hb he =>
        hnd2.1 (he ▸ List.mem_map_of_mem (f := (·.name)) hb)
      have hw' : ∀ b ∈ as, ∀ w, σ.widthOf b.reg = some w → w ≤ 64 :=
        fun b hb => hw b (List.mem_cons_of_mem _ hb)
      cases hwa : σ.widthOf a.reg with
      | none =>
          simp only [maskArgs, hwa]
          refine nfTree_maskArgs hbt fuel te as hnd' hw' E E' fun y => ⟨?_, ?_⟩
          · exact fun b hb => (h y).1 b (List.mem_cons_of_mem _ hb)
          · intro hy
            refine (h y).2 fun b hb hby => ?_
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hwa
            · exact hy b hb hby
      | some w =>
          obtain ⟨n, hn, hE, hE'⟩ := (h a.name).1 a List.mem_cons_self w rfl hwa
          have hw0 : w ≤ 64 := hw a List.mem_cons_self w hwa
          have hmask : bt maskCall [.int (n : Int), .int ((2 ^ w - 1 : Nat) : Int)]
              = .ret (some (.int ((n % 2 ^ w : Nat) : Int))) := by
            rw [hbt, hax64WExit_mask hn hw0]
          simp only [maskArgs, hwa]
          change denoteSpineT bt fuel (.letBind a.name (.app maskCall [.var a.name,
            .lit (.int ((2 ^ w - 1 : Nat) : Int))]) (maskArgs σ as te).erase) E = _
          rw [denoteSpineT]
          rotate_left
          · intro _ _ h
            cases h
          have hb : ∀ {α β : Type} (x : TM Ev α) (f : α → TM Ev β) (s : Env),
              (x >>= f) s = (x s).bind fun p => f p.1 p.2 := fun _ _ _ => rfl
          have hg : ∀ s : Env, (get : TM Ev Env) s = .ret (s, s) := fun _ => rfl
          have hp : ∀ {α : Type} (x : α) (s : Env), (pure x : TM Ev α) s = .ret (x, s) :=
            fun _ _ => rfl
          have hmod : ∀ (f : Env → Env) (s : Env), (modify f : TM Ev PUnit) s = .ret (⟨⟩, f s) :=
            fun _ _ => rfl
          have hlift : ∀ {α : Type} (t : CallTree Ev α) (s : Env),
              (StateT.lift t : TM Ev α) s = t.bind fun a => .ret (a, s) := fun _ _ => rfl
          simp only [denoteT, denoteAppT, denoteArgsT, hb, hg, hp, hE, _root_.Hax.Value.ofLit,
            CallTree.bind]
          simp only [Option.map, hb, hlift, hmask, CallTree.bind, hp, hmod]
          refine nfTree_maskArgs hbt fuel te as hnd' hw' _ E' fun y => ⟨?_, ?_⟩
          · intro b hb' w' hby hbw
            have hya : y ≠ a.name := hby ▸ hnot b hb'
            obtain ⟨n', hn', h1, h2⟩ := (h y).1 b (List.mem_cons_of_mem _ hb') w' hby hbw
            refine ⟨n', hn', ?_, h2⟩
            simp [_root_.Hax.Env.extend, hya, h1]
          · intro hy
            by_cases hya : y = a.name
            · subst hya
              simp [_root_.Hax.Env.extend, hE']
            · rw [show _root_.Hax.Env.extend E a.name _ y = E y by
                simp [_root_.Hax.Env.extend, hya]]
              refine (h y).2 fun b hb hby => ?_
              rcases List.mem_cons.mp hb with rfl | hb
              · exact absurd hby.symm hya
              · exact hy b hb hby

/-- **The environment before the bindings `maskArgs`.** When the narrow parameters are read at
    their widths, an environment that `σ` reads off the entry state at the widths `σ.clean sa`
    is in `MaskRel` with an environment that `σ` reads off `sa` itself: the latter binds each
    narrow parameter to its whole register. -/
theorem exists_envOf_maskRel {m : HaxModule} {σ : AbiLayout} (hok : narrowOk m σ = true)
    {sa : AState} {env : Env} (henv : σ.EnvOf (σ.clean sa) env) :
    ∃ env₀, σ.EnvOf sa env₀ ∧ MaskRel σ σ.args env₀ env := by
  obtain ⟨hwid, hnd, hcs, -, -⟩ := narrowOk_spec hok
  obtain ⟨hA, hC, hN⟩ := henv
  let nar : AbiArg → Bool := fun a => (σ.widthOf a.reg).isSome
  let env₀ : Env := fun y =>
    match σ.args.find? (fun a => a.name == y && nar a) with
    | some a => some (a.read sa)
    | none => env y
  have huniq : ∀ a ∈ σ.args, ∀ b ∈ σ.args, a.name = b.name → a = b := by
    intro a ha b hb hab
    exact List.inj_on_of_nodup_map hnd ha hb hab
  have hfind : ∀ a ∈ σ.args, nar a = true →
      σ.args.find? (fun b => b.name == a.name && nar b) = some a := by
    intro a ha hn
    have hs : (σ.args.find? (fun b => b.name == a.name && nar b)).isSome := by
      rw [List.find?_isSome]; exact ⟨a, ha, by simp [hn]⟩
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
    have hb' := List.find?_some hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb'
    rw [hb, huniq b (List.mem_of_find?_eq_some hb) a ha hb'.1]
  have hfind0 : ∀ y, (∀ a ∈ σ.args, a.name = y → nar a = false) →
      σ.args.find? (fun b => b.name == y && nar b) = none := by
    intro y hy
    exact List.find?_eq_none.mpr fun b hb hb' => by
      simp only [Bool.and_eq_true, beq_iff_eq] at hb'
      rw [hy b hb hb'.1] at hb'
      exact Bool.false_ne_true hb'.2
  refine ⟨env₀, ⟨fun a ha => ?_, fun c hc => ?_, fun y hy => ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · cases hn : nar a
    · have h0 := hfind0 a.name fun b hb hab => huniq b hb a ha hab ▸ hn
      simp only [env₀, h0, hA a ha]
      have hw : σ.widthOf a.reg = none := by simpa [nar] using hn
      rw [AbiLayout.read_clean_of_none hw]
    · simp only [env₀, hfind a ha hn]
  · have h0 := hfind0 c.1 fun b hb hbc => absurd hbc (hcs c hc b hb)
    simp only [env₀, h0, hC c hc]
  · simp only [env₀] at hy
    split at hy
    · rename_i b hb
      have hb' := List.find?_some hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb'
      exact List.mem_append_left _ (hb'.1 ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hb))
    · exact hN y hy
  · intro a ha w hay haw
    have hn : nar a = true := by simp [nar, haw]
    have hk : a.kind = .scalar := (hwid _ (mem_widths_of_widthOf haw)).2 a ha rfl
    refine ⟨(sa.regs a.reg).toNat, (sa.regs a.reg).isLt, ?_, ?_⟩
    · subst hay
      simp only [env₀, hfind a ha hn, AbiArg.read, hk]
    · subst hay
      rw [hA a ha, AbiLayout.read_clean_of_width hk haw]
  · intro hy
    have h0 := hfind0 y fun b hb hby => by simpa [nar] using hy b hb hby
    simp only [env₀, h0]

/-- The narrow stage of the narrow stage is the narrow stage. -/
theorem narrowStage_narrowStage (m : HaxModule) (σ : AbiLayout) :
    narrowStage (narrowStage m σ).1 (narrowStage m σ).2 = narrowStage m σ := by
  cases hok : narrowOk m σ
  · simp [narrowStage, hok]
  · rw [show narrowStage m σ = _ from ite_eq_left hok]
    exact narrowStage_of_widths_nil rfl _

/-- **`compileA` at the narrow stage**: `compileA` at the module and the layout of the narrow
    stage is `compileA` at the module and the layout. -/
theorem compileA_narrowStage (m : HaxModule) (σ : AbiLayout) (fname : String) :
    compileA (narrowStage m σ).1 (narrowStage m σ).2 fname = compileA m σ fname := by
  simp only [compileA, pairStage, narrowStage_narrowStage]

/-- **The conclusion of `R3StatementFA TypedAns`** at a module `m`, a layout `σ` and bytes:
    the bytes decode to a program, and from every entry state the source call tree of the entry
    of `m` from an environment that `σ` reads off the entry state `narrowEntry m σ sa` is related
    by `RuttFA (SkipAns TypedAns m)` at `contractREG m`, `contractRACA TypedAns m`,
    `resRel σ sa` and `srcFail` to the target trees of the decoded program. -/
def R3Concl (m : HaxModule) (σ : AbiLayout) (bytes : List (BitVec 8)) : Prop :=
  ∃ (pc Q : List RInstr) (sym : Nat → String),
    decodeLprog bytes = some (pc ++ shiftProg pc.length Q) ∧
    ∀ (sa : AState), σ.Regions sa → ∀ env, σ.EnvOf (narrowEntry m σ sa) env →
      ∀ fuelC fuel,
        RuttFA (SkipAns TypedAns m) (contractREG m) (contractRACA TypedAns m) (resRel σ sa)
          srcFail
          (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel
            m.entry.erase env)
          (fun fuelT => targetTree aMachine pc sym (linkRead m) fuelT 0 sa)

/-- **The conclusion of `R3StatementFA TypedAns` from the narrow stage.** When the narrow
    parameters of `m` are read at their widths (`narrowOk`), the conclusion at the module and
    the layout of the narrow stage gives the conclusion at `m` and `σ`. The linked functions of
    `m` are arbitrary. -/
theorem r3FA_of_narrowStage {m : HaxModule} {σ : AbiLayout} {bytes : List (BitVec 8)}
    (hok : narrowOk m σ = true) (h : R3Concl (narrowStage m σ).1 (narrowStage m σ).2 bytes) :
    R3Concl m σ bytes := by
  have hs : narrowStage m σ
      = ({ m with entry := maskArgs σ σ.args m.entry }, { σ with widths := [] }) :=
    ite_eq_left hok
  rw [hs] at h
  obtain ⟨pc, Q, sym, hd, hR⟩ := h
  refine ⟨pc, Q, sym, hd, fun sa hreg env henv fuelC fuel => ?_⟩
  rw [narrowEntry, ite_eq_left hok] at henv
  obtain ⟨env₀, henv₀, hrel⟩ := exists_envOf_maskRel hok henv
  obtain ⟨hwid, hnd, -, hf, hlm⟩ := narrowOk_spec hok
  have hw64 : ∀ a ∈ σ.args, ∀ w, σ.widthOf a.reg = some w → w ≤ 64 :=
    fun _ _ _ h => (hwid _ (mem_widths_of_widthOf h)).1
  have h := hR sa hreg env₀ (by rw [narrowEntry_of_widths_nil rfl]; exact henv₀) fuelC fuel
  have ht := nfTree_maskArgs (moduleTreeTable_mask hf hlm hax64WExit fuelC) fuel m.entry
    σ.args hnd hw64 env₀ env hrel
  change RuttFA _ _ _ _ _ (nfTree (moduleTreeTable m hax64WExit fuelC) fuel
    (maskArgs σ σ.args m.entry).erase env₀) _ at h
  rw [ht] at h
  exact h

/-- The narrow stage leaves no narrow parameter read at its width. -/
theorem narrowOk_narrowStage (m : HaxModule) (σ : AbiLayout) :
    narrowOk (narrowStage m σ).1 (narrowStage m σ).2 = false := by
  cases hok : narrowOk m σ
  · simp [narrowStage, hok]
  · rw [show narrowStage m σ = _ from ite_eq_left hok]
    simp [narrowOk]

/-- **The conclusion of `R3StatementFA TypedAns` at a module whose staged chain output has no
    `call`.** Let `compileA` return `(P, bytes)` on a module `m`, let the module and the layout
    of the narrow stage have no pair tail, let the output of the chain on the program of
    `haxToNF` at the narrow stage have no `call`, and let the bodies of the calls of the
    functions of `m` satisfy `GoodCall m`. Then `R3Concl m σ bytes` holds. -/
theorem r3FA_callFreeK_narrow {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hpt : pairTailOf (narrowStage m σ).1 (narrowStage m σ).2 = none)
    (hcfT : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry (narrowStage m σ).2)) [t])
      (p : NFProg jasminDialect (nfCtx (narrowStage m σ).2) [mapTy (catTy q.1)]),
      haxToNF (narrowStage m σ).2 (narrowStage m σ).1 = some q →
      (extChain (linkedDecls (narrowStage m σ).1 hax64WExit) _ q.1).run q.2 = some p →
      p.callFree = true)
    (hgood : ∀ g as r b, crateOp (m.prepared nfBody) (.call g as r) m.linkSig = some b →
      ∀ o, b.HasOp o → NFCallTreeFrontModule.OpOk (NFCallTreeFrontModule.GoodCall m) o) :
    R3Concl m σ bytes := by
  have hc' := (compileA_narrowStage m σ fname).trans hc
  have hn' := narrowOk_narrowStage m σ
  cases hok : narrowOk m σ
  · have hs : narrowStage m σ = (m, σ) := by simp [narrowStage, hok]
    rw [hs] at hc' hn' hpt hcfT
    exact R3UCallFree.r3FA_callFreeK hc' hn' hpt hcfT hgood
  · have hs : narrowStage m σ
        = ({ m with entry := maskArgs σ σ.args m.entry }, { σ with widths := [] }) :=
        ite_eq_left hok
    refine r3FA_of_narrowStage hok ?_
    rw [hs] at hc' hn' hpt hcfT ⊢
    exact R3UCallFree.r3FA_callFreeK hc' hn' hpt hcfT hgood

/-- **The conclusion of `R3StatementFA TypedAns` at a module without linked functions, with or
    without narrow parameters.** Let `compileA` return `(P, bytes)` on a module `m` without
    linked functions, and let the module and the layout of the narrow stage have no pair tail;
    let the bodies of the calls of the functions of `m` satisfy `GoodCall m`. Then
    `R3Concl m σ bytes` holds. -/
theorem r3FA_callFree_narrow {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hl : m.linked = []) (hpt : pairTailOf (narrowStage m σ).1 (narrowStage m σ).2 = none)
    (hgood : ∀ g as r b, crateOp (m.prepared nfBody) (.call g as r) m.linkSig = some b →
      ∀ o, b.HasOp o → NFCallTreeFrontModule.OpOk (NFCallTreeFrontModule.GoodCall m) o) :
    R3Concl m σ bytes := by
  cases hok : narrowOk m σ
  · have hs : narrowStage m σ = (m, σ) := by simp [narrowStage, hok]
    rw [hs] at hpt
    exact R3UCallFree.r3FA_callFree hc hl hok hpt hgood
  · have hs : narrowStage m σ
        = ({ m with entry := maskArgs σ σ.args m.entry }, { σ with widths := [] }) :=
        ite_eq_left hok
    have hc' : compileA { m with entry := maskArgs σ σ.args m.entry } { σ with widths := [] }
        fname = some (P, bytes) := by
      have h := compileA_narrowStage m σ fname
      rw [hs] at h
      exact h.trans hc
    refine r3FA_of_narrowStage hok ?_
    rw [hs] at hpt ⊢
    exact R3UCallFree.r3FA_callFree hc' hl (by simp [narrowOk]) hpt hgood

end CatCrypt.Crypto.SecureCompilation.Haxc.R3UNarrow
