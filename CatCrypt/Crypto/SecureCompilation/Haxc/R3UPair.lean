/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.R3UNarrow
public import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeV1
public import CatCrypt.Crypto.SecureCompilation.Haxc.TupleTail
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeANorm3
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeSubstTable

/-!
# The conclusion of `R3StatementFA TypedAns` at a module without linked functions

On a module and a layout with a pair tail (`pairTailOf`), the entry ends in
`let y = a[k]; (a, y)`, and `compileA` compiles the entry with that tail replaced by `a`
(`stripArrTailT`) under the array part of the layout (`AbiLayout.arrPart`). The call tree of the
entry is related to the call tree of the stripped entry (`nfTree_stripArrTail`): at equal events
and answers, a leaf of the entry with a value that is not a control-flow value is the pair of
the value `x` of the stripped entry and the word of `x` at the entry value of `k`. The layout
reads back that pair from a state from which the array part reads back `x`
(`resultOf_arrWordTail`).

## Main results

* `nfTree_stripArrTail`: the call tree of a body with a pair tail and the call tree of the
  stripped body are related by `RuttSA` at `TailRel`.
* `r3FA_callFree_pairTail`: the conclusion of `R3StatementFA TypedAns` at a module without
  linked functions, without narrow parameters and with a pair tail.
* `r3FA_callFree_all`: the conclusion of `R3StatementFA TypedAns` at a module without linked
  functions, with or without narrow parameters and with or without a pair tail.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.R3UPair

open _root_.Hax (TExpr Value Env ImpExpr Builtins Outcome)
open _root_.Hax.InlineLocalClosures (IsErr frameOk)
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (entryCtx)
open CatCrypt.Crypto.Hax (HaxModule hax64WExit isLamE)
open CatCrypt.Crypto.Hax.NFInline (crateOp)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeContract (contractREG)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeOracle (RuttFA SkipAns TypedAns
  contractRACA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSA (RuttSA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRuttSAComp (RuttSA.trans_ruttFA)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeANorm (LeafP rutt_refl rutt_withLeaf
  denoteT_keeps)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeSubstTable (denoteSpineT_letBind
  denoteSpineT_seq denoteSpineT_other)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeRepeatCount (tm_bind_run tm_pure_run
  denoteT_var_run denoteT_var_run_none)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeANorm (denoteArgsT_cons_run
  denoteArgsT_nil_run denoteT_app_run denoteT_tuple_run appKT tupleKT)

/-- **The relation of the leaves of a body with a pair tail and of the stripped body**: a value
    `v` of the body that is not a control-flow value is the pair of the value `x` of the stripped
    body, not a control-flow value, and the word `w` that `bi` reads of `x` at `kv`. -/
def TailRel (bi : Builtins) (kv : Value) (r₀ r₁ : Outcome × Env) : Prop :=
  ∀ v, r₀.1 = .val v → v.isControlFlow = false →
    ∃ x, r₁.1 = .val x ∧ x.isControlFlow = false ∧ ∃ w, bi "index" [x, kv] = some w ∧
      v = .tuple [x, w]

section Tree

variable {E : EventSig} {Sk : (e : E.Event) → E.Resp e → Prop}

/-- **The call tree of the stripped body.** At a tree table that answers `"index"` by the leaf of
    `bi`, let the spine of `e` end in the tail `let y = a[k]; (a, y)` and keep `k`
    (`keepsWordB`), and let `env` bind `k` to `kv`. Then the call tree of `e` from `env` is
    related to the call tree of the stripped body (`stripArrTailE`) at equal events and answers,
    at the relation of the leaves `TailRel bi kv` and the failure `srcFail`. -/
theorem nfTree_stripArrTail {bt : TreeTable E} {bi : Builtins}
    (hbt : ∀ vals, bt "index" vals = .ret (bi "index" vals)) (fuel : Nat) :
    ∀ (e : ImpExpr) {a k : String} {kv : Value}, spineArrTail e = some (a, k) →
      keepsWordB k e = true → ∀ {env : Env}, env k = some kv →
      RuttSA Sk (fun e₁ e₂ => e₁ = e₂) (fun _ _ a₁ a₂ => a₁ ≍ a₂) (TailRel bi kv) srcFail
        (nfTree bt fuel e env) (nfTree bt fuel (stripArrTailE e) env) := by
  intro e
  fun_induction spineArrTail e with
  | case1 y v c p hp =>
      intro a k kv hs _ env hk
      cases hs
      obtain ⟨y', he, hya⟩ := arrTailE_some hp
      cases he
      have hstrip : stripArrTailE (.letBind y (.app "index" [.var a, .var k])
          (.tuple [.var a, .var y])) = .var a := by
        simp only [stripArrTailE, hp]
      rw [hstrip, nfTree, nfTree, denoteSpineT_letBind _ _ _ _ _ (fun _ _ h => by cases h),
        denoteSpineT_other _ _ (.var a) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h),
        denoteSpineT_other _ _ (.tuple _) (fun _ _ _ h => by cases h) (fun _ _ h => by cases h),
        tm_bind_run, denoteT_app_run, denoteArgsT_cons_run]
      cases hxa : env a with
      | none =>
          rw [denoteT_var_run_none _ _ _ _ hxa]
          exact .fail fun _ h => by cases h
      | some x =>
          rw [denoteT_var_run _ _ _ _ _ hxa]
          cases hxc : x.isControlFlow
          · simp only [CallTree.bind, hxc, Bool.false_eq_true, ite_false]
            rw [denoteArgsT_cons_run, denoteT_var_run _ _ _ _ _ hk]
            cases hkc : kv.isControlFlow
            · have hlift : ∀ (t : CallTree E (Option Value)) (s : Env),
                  (StateT.lift t : TM E (Option Value)) s = t.bind fun r => .ret (r, s) :=
                fun _ _ => rfl
              have hmod : ∀ (f : Env → Env) (s : Env),
                  (modify f : TM E PUnit) s = .ret (⟨⟩, f s) := fun _ _ => rfl
              simp only [CallTree.bind, hkc, Bool.false_eq_true, ite_false, denoteArgsT_nil_run,
                Option.map_some, appKT, tm_bind_run, hlift, hbt]
              cases hb : bi "index" [x, kv] with
              | none => exact .fail fun _ h => by cases h
              | some w =>
                  have key : ∀ w' : Value, w'.isControlFlow = false →
                      bi "index" [x, kv] = some w' →
                      RuttSA Sk (fun e₁ e₂ => e₁ = e₂) (fun _ _ a₁ a₂ => a₁ ≍ a₂)
                        (TailRel bi kv) srcFail
                        ((modify (Env.extend · y w') >>= fun _ =>
                          denoteT bt fuel (.tuple [.var a, .var y])) env)
                        (.ret (.val x, env)) := by
                    intro w' hw' hb'
                    have hxa' : (env.extend y w') a = some x := by
                      rw [Env.extend_other _ _ _ _ (Ne.symm hya)]
                      exact hxa
                    rw [tm_bind_run, hmod]
                    simp only [CallTree.bind]
                    rw [denoteT_tuple_run, denoteArgsT_cons_run, denoteT_var_run _ _ _ _ _ hxa']
                    simp only [CallTree.bind, hxc, Bool.false_eq_true, ite_false]
                    rw [denoteArgsT_cons_run, denoteT_var_run _ _ _ _ _ (Env.extend_same _ _ _)]
                    simp only [CallTree.bind, hw', Bool.false_eq_true, ite_false,
                      denoteArgsT_nil_run, Option.map, tupleKT, tm_pure_run]
                    exact .ret fun v hv _ => ⟨x, rfl, hxc, w', hb', by cases hv; rfl⟩
                  simp only [tm_pure_run, CallTree.bind]
                  cases w <;> first
                    | exact .fail fun _ h => by cases h; rfl
                    | exact key _ rfl hb
            · simp only [CallTree.bind, hkc, ite_true]
              exact .fail fun _ h => by cases h
          · simp only [CallTree.bind, hxc, ite_true]
            exact .fail fun _ h => by cases h
  | case2 y v c hp ih =>
      intro a k kv hs hkeep env hk
      simp only [keepsWordB, hp, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true'] at hkeep
      obtain ⟨⟨⟨hyk, hlam⟩, hfr⟩, hc⟩ := hkeep
      have hst : stripArrTailE (.letBind y v c) = .letBind y v (stripArrTailE c) := by
        simp only [stripArrTailE, hp]
      have hv : ∀ (ps : List String) (body : ImpExpr), v = .lam ps body → False :=
        fun ps body h => by subst h; simp [isLamE] at hlam
      rw [hst, nfTree, nfTree, denoteSpineT_letBind _ _ _ _ _ hv,
        denoteSpineT_letBind _ _ _ _ _ hv, tm_bind_run, tm_bind_run]
      have hP2 : LeafP (fun r : Outcome × Env => y = k → r.1 = .val kv)
          (denoteT bt fuel v env) := by
        by_cases hy : y = k
        · subst hy
          have hv' : v = .var y := by
            rcases hyk with h | h
            · exact absurd rfl h
            · cases v <;> simp_all [isSelfBind]
          subst hv'
          rw [denoteT_var_run bt fuel y env kv hk]
          exact .ret fun _ => rfl
        · exact (denoteT_keeps bt v hfr fuel env).mono fun _ _ h => absurd h hy
      have hR := RuttSA.of_rutt (Sk := Sk) (rutt_withLeaf (rutt_refl (RR := Eq)
        (Fail := fun _ => False) (fun _ => rfl) (denoteT bt fuel v env))
        ((denoteT_keeps bt v hfr fuel env).and hP2))
      refine NFProgCallTreeRuttSA.RuttSA.bind hR (fun s₁ s₂ hs₁ => ?_) (fun _ h => h.elim)
      obtain ⟨rfl, hP, hP'⟩ := hs₁
      obtain ⟨o, e1⟩ := s₁
      cases o with
      | val u =>
          have hk1 : (e1.extend y u) k = some kv := by
            by_cases hy : y = k
            · subst hy
              have hu : u = kv := by simpa using hP' rfl
              rw [hu, Env.extend_same]
            · rw [Env.extend_other _ _ _ _ (Ne.symm hy)]
              exact (hP fun ⟨_, h⟩ => by cases h).trans hk
          cases u <;> first | exact .fail (fun _ h => by cases h; rfl) | exact ih hs hc hk1
      | _ => exact .fail (fun _ h => by cases h)
  | case3 s b ih =>
      intro a k kv hs hkeep env hk
      simp only [keepsWordB, Bool.and_eq_true] at hkeep
      obtain ⟨hfr, hb⟩ := hkeep
      have hst : stripArrTailE (.seq s b) = .seq s (stripArrTailE b) := rfl
      rw [hst, nfTree, nfTree, denoteSpineT_seq, denoteSpineT_seq, tm_bind_run, tm_bind_run]
      have hR := RuttSA.of_rutt (Sk := Sk) (rutt_withLeaf (rutt_refl (RR := Eq)
        (Fail := fun _ => False) (fun _ => rfl) (denoteT bt fuel s env))
        (denoteT_keeps bt s hfr fuel env))
      refine NFProgCallTreeRuttSA.RuttSA.bind hR (fun s₁ s₂ hs₁ => ?_) (fun _ h => h.elim)
      obtain ⟨rfl, hP⟩ := hs₁
      obtain ⟨o, e1⟩ := s₁
      cases o with
      | val u =>
          have hk1 : e1 k = some kv := (hP fun ⟨_, h⟩ => by cases h).trans hk
          cases u <;> first | exact .fail (fun _ h => by cases h; rfl) | exact ih hs hb hk1
      | _ => exact .fail (fun _ h => by cases h)
  | case4 => intro a k kv hs; cases hs

end Tree

/-- The tree table of a module without a function named `index` (`indexFreeB`) answers `index`
    by the leaf of its base table. -/
theorem moduleTreeTable_index {m : HaxModule} (h : indexFreeB m = true) (bi : Builtins)
    (fuelC : Nat) (vals : List Value) :
    moduleTreeTable m bi fuelC "index" vals = .ret (bi "index" vals) := by
  simp only [indexFreeB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  have hf' : m.fns.find? (·.name == "index") = none :=
    List.find?_eq_none.mpr fun f hf => by simpa using h.1 f hf
  have hl' : m.linked.find? (·.name == "index") = none :=
    List.find?_eq_none.mpr fun l hl => by simpa using h.2 l hl
  have hb : linkTreeTable m bi "index" vals = .ret (bi "index" vals) := by
    simp only [linkTreeTable, hl']
  unfold moduleTreeTable
  cases m.depth with
  | zero => simp only [refBiT, hf', hb]
  | succ n => simp only [refBiT, hf', hb]

/-- **The relation at the array part gives the relation at a pair result.** For a layout with the
    result `.tuple [.words r n, .wordAt r i]`, a source tree related by `RuttSA` at `TailRel` (at
    the entry value of `i`) to a tree related to `T` at `resRel σ.arrPart sa` is related to `T` at
    `resRel σ sa`. -/
theorem ruttFA_pairTail {m : HaxModule} {σ : AbiLayout} {sa : AState} {r i : String} {n : Nat}
    (hσ : σ.result = .tuple [.words r n, .wordAt r i])
    {t₀ t₁ : CallTree linkSig (Outcome × Env)} {T : Nat → CallTree (kSig AState) (Option AState)}
    (h01 : RuttSA (SkipAns TypedAns m) (fun e₁ e₂ => e₁ = e₂) (fun _ _ a₁ a₂ => a₁ ≍ a₂)
      (TailRel hax64WExit (.int ((sa.regs i).toNat : Int))) srcFail t₀ t₁)
    (h12 : RuttFA (SkipAns TypedAns m) (contractREG m) (contractRACA TypedAns m)
      (resRel σ.arrPart sa) srcFail t₁ T) :
    RuttFA (SkipAns TypedAns m) (contractREG m) (contractRACA TypedAns m) (resRel σ sa) srcFail
      t₀ T := by
  have h := RuttSA.trans_ruttFA (fun e₀ e₁ he a₀ ha₀ => by subst he; exact ⟨a₀, ha₀, HEq.rfl⟩)
    (fun r₀ r₁ hr hf v hv => by
      cases hc : v.isControlFlow
      · obtain ⟨x, hx, hxc, -⟩ := hr v hv hc
        have := hf x hx
        rw [hxc] at this
        cases this
      · rfl) h01 h12
  refine h.imp (fun _ _ ha => ha) (fun _ _ ⟨_, he, h2⟩ => he ▸ h2)
    (fun e₀ _ a₀ _ _ ha e₁ he _ => by subst he; exact ⟨a₀, HEq.rfl, ha⟩)
    (fun r₀ r₂ ⟨r₁, h1, h2⟩ v hv hvc => ?_) (fun _ h => h)
  obtain ⟨x, hx, hxc, w, hw, rfl⟩ := h1 v hv hvc
  obtain ⟨s', hs', hR⟩ := h2 x hx hxc
  exact ⟨s', hs', resultOf_arrWordTail hσ hR hw⟩

/-- **The conclusion of `R3StatementFA TypedAns` at a module without linked functions, without
    narrow parameters and with a pair tail.** Let `compileA` return `(P, bytes)` on a module `m`
    without linked functions, without narrow parameters read at their widths, with a pair tail
    (`pairTailOf`), and let the module and the layout of the pair tail stage satisfy the condition
    of the front on the source program of the entry; let the bodies of the calls of the functions
    of `m` satisfy `GoodCall m`. Then the conclusion of `R3UCallFree.r3FA_callFree` holds at `m`
    and `σ`. -/
theorem r3FA_callFree_pairTail {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hl : m.linked = []) (hn : narrowOk m σ = false) {d : String × String}
    (hpt : pairTailOf m σ = some d)
    (hint : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ.arrPart)) [t])
      (p : NFProg nfDialect (entryCtx (abiEntry σ.arrPart)) [q.1]),
      haxToNF σ.arrPart { m with entry := stripArrTailT m.entry } = some q →
      nfSrcProgC ({ m with entry := stripArrTailT m.entry }.prepared nfBody
          ++ { m with entry := stripArrTailT m.entry }.linkedFns) σ.arrPart
        (bindConsts σ.arrPart.consts (stripArrTailT m.entry)) = some ⟨q.1, p⟩ →
      ∀ o, p.HasOp o → NFCallTreeFrontModule.OpOk NFCallTreeGoodCall.IntArgFree o)
    (hgood : ∀ g as r b, crateOp (m.prepared nfBody) (.call g as r) m.linkSig = some b →
      ∀ o, b.HasOp o → NFCallTreeFrontModule.OpOk (NFCallTreeFrontModule.GoodCall m) o) :
    ∃ (pc Q : List RInstr) (sym : Nat → String),
      decodeLprog bytes = some (pc ++ shiftProg pc.length Q) ∧
      ∀ (sa : AState), σ.Regions sa → ∀ env, σ.EnvOf (narrowEntry m σ sa) env →
        ∀ fuelC fuel,
          RuttFA (SkipAns TypedAns m) (contractREG m) (contractRACA TypedAns m) (resRel σ sa)
            srcFail
            (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel
              m.entry.erase env)
            (fun fuelT => targetTree aMachine pc sym (linkRead m) fuelT 0 sa) := by
  obtain ⟨hdat, hfree⟩ := pairTailOf_spec hpt
  obtain ⟨r, n, a, hσ, htail, hka, hkeep⟩ := arrWordTailOf_spec hdat
  have hpt₂ : pairTailOf { m with entry := stripArrTailT m.entry } σ.arrPart = none := by
    simp [pairTailOf, AbiLayout.arrPart, hσ]
  have hn₂ : narrowOk { m with entry := stripArrTailT m.entry } σ.arrPart = false := by
    unfold AbiLayout.arrPart
    split <;> exact hn
  have hc₂ : compileA { m with entry := stripArrTailT m.entry } σ.arrPart fname
      = some (P, bytes) := by
    rw [pairTailOf_none_compileA_eq hpt₂ fname hn₂, ← pairTailOf_some_compileA_eq hpt fname hn]
    exact hc
  obtain ⟨pc, Q, sym, hd, hR⟩ := R3UCallFree.r3FA_callFree hc₂ hl hn₂ hpt₂ hint hgood
  refine ⟨pc, Q, sym, hd, fun sa hreg env henv fuelC fuel => ?_⟩
  have hne : narrowEntry m σ sa = sa := by simp [narrowEntry, hn]
  rw [hne] at henv
  have hne₂ : narrowEntry { m with entry := stripArrTailT m.entry } σ.arrPart sa = sa := by
    simp [narrowEntry, hn₂]
  have h := hR sa ((arrPart_regions σ sa).2 hreg) env
    (by rw [hne₂]; exact (arrPart_envOf σ sa env).2 henv) fuelC fuel
  have hs := nfTree_stripArrTail (Sk := SkipAns TypedAns m)
    (moduleTreeTable_index hfree hax64WExit fuelC) fuel m.entry.erase htail hkeep
    (envOf_scalarArg hka henv)
  rw [← erase_stripArrTailT] at hs
  exact ruttFA_pairTail hσ hs h

/-- **The conclusion of `R3StatementFA TypedAns` at a module without linked functions.** Let
    `compileA` return `(P, bytes)` on a module `m` without linked functions, let the module and
    the layout of the stages before the front (`pairStage`: the narrow stage, then the pair tail
    stage) satisfy the condition of the front on the source program of the entry (no argument of
    type `int`), and let the bodies of the calls of the functions of `m` satisfy `GoodCall m`.
    Then the bytes decode to a program without `call`, and from every entry state the source call
    tree of the entry of `m` from an environment that `σ` reads off the entry state
    `narrowEntry m σ sa` is related by `RuttFA (SkipAns TypedAns m)` at `contractREG m`,
    `contractRACA TypedAns m`, `resRel σ sa` and `srcFail` to the target trees of the decoded
    program. -/
theorem r3FA_callFree_all {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hl : m.linked = [])
    (hint : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry (pairStage m σ).2)) [t])
      (p : NFProg nfDialect (entryCtx (abiEntry (pairStage m σ).2)) [q.1]),
      haxToNF (pairStage m σ).2 (pairStage m σ).1 = some q →
      nfSrcProgC ((pairStage m σ).1.prepared nfBody ++ (pairStage m σ).1.linkedFns)
        (pairStage m σ).2
        (bindConsts (pairStage m σ).2.consts (pairStage m σ).1.entry) = some ⟨q.1, p⟩ →
      ∀ o, p.HasOp o → NFCallTreeFrontModule.OpOk NFCallTreeGoodCall.IntArgFree o)
    (hgood : ∀ g as r b, crateOp (m.prepared nfBody) (.call g as r) m.linkSig = some b →
      ∀ o, b.HasOp o → NFCallTreeFrontModule.OpOk (NFCallTreeFrontModule.GoodCall m) o) :
    ∃ (pc Q : List RInstr) (sym : Nat → String),
      decodeLprog bytes = some (pc ++ shiftProg pc.length Q) ∧
      ∀ (sa : AState), σ.Regions sa → ∀ env, σ.EnvOf (narrowEntry m σ sa) env →
        ∀ fuelC fuel,
          RuttFA (SkipAns TypedAns m) (contractREG m) (contractRACA TypedAns m) (resRel σ sa)
            srcFail
            (nfTree (moduleTreeTable m CatCrypt.Crypto.Hax.hax64WExit fuelC) fuel
              m.entry.erase env)
            (fun fuelT => targetTree aMachine pc sym (linkRead m) fuelT 0 sa) := by
  cases hpt : pairTailOf (narrowStage m σ).1 (narrowStage m σ).2 with
  | none =>
      have hps : pairStage m σ = narrowStage m σ := by
        simp only [pairStage, pairTailStage, hpt]
      rw [hps] at hint
      exact R3UNarrow.r3FA_callFree_narrow hc hl hpt hint hgood
  | some d =>
      cases hok : narrowOk m σ
      · have hs : narrowStage m σ = (m, σ) := by simp [narrowStage, hok]
        rw [hs] at hpt
        have hps : pairStage m σ = ({ m with entry := stripArrTailT m.entry }, σ.arrPart) := by
          simp only [pairStage, pairTailStage, hs, hpt]
        rw [hps] at hint
        exact r3FA_callFree_pairTail hc hl hok hpt hint hgood
      · have hs : narrowStage m σ
            = ({ m with entry := maskArgs σ σ.args m.entry }, { σ with widths := [] }) :=
          ite_eq_left hok
        have hc' : compileA { m with entry := maskArgs σ σ.args m.entry }
            { σ with widths := [] } fname = some (P, bytes) := by
          have h := R3UNarrow.compileA_narrowStage m σ fname
          rw [hs] at h
          exact h.trans hc
        rw [hs] at hpt
        have hps : pairStage m σ = ({ m with entry := stripArrTailT (maskArgs σ σ.args m.entry) },
            ({ σ with widths := [] } : AbiLayout).arrPart) := by
          simp only [pairStage, pairTailStage, hs, hpt]
        rw [hps] at hint
        obtain ⟨pc, Q, sym, hd, hR⟩ := r3FA_callFree_pairTail hc' hl (by simp [narrowOk]) hpt
          hint hgood
        refine ⟨pc, Q, sym, hd, fun sa hreg env henv fuelC fuel => ?_⟩
        rw [narrowEntry, ite_eq_left hok] at henv
        obtain ⟨env₀, henv₀, hrel⟩ := R3UNarrow.exists_envOf_maskRel hok henv
        obtain ⟨hwid, hnd, -, hf, hlm⟩ := narrowOk_spec hok
        have hw64 : ∀ a ∈ σ.args, ∀ w, σ.widthOf a.reg = some w → w ≤ 64 :=
          fun _ _ _ h => (hwid _ (mem_widths_of_widthOf h)).1
        have h := hR sa hreg env₀ (by rw [narrowEntry_of_widths_nil rfl]; exact henv₀) fuelC fuel
        have ht := R3UNarrow.nfTree_maskArgs
          (R3UNarrow.moduleTreeTable_mask hf hlm hax64WExit fuelC) fuel m.entry σ.args hnd hw64
          env₀ env hrel
        change RuttFA _ _ _ _ _ (nfTree (moduleTreeTable m hax64WExit fuelC) fuel
          (maskArgs σ σ.args m.entry).erase env₀) _ at h
        rw [ht] at h
        exact h

end CatCrypt.Crypto.SecureCompilation.Haxc.R3UPair
