/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionCallCTAt
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall

/-!
# Constant time of the bytes of `compileA` at a base index

The constant-time fact of a calling body of `compileA`, placed after a prefix and before a
suffix, from entry states with a source run.

## Main results

* `kernelKind_sig_facts`: the interface of the kind of a linked kernel meets the facts the
  gate `ctCheckRXT` needs of a callee.
* `NFEntry.linked_ct_at`: equal traces of two runs of the bytes of a calling body of an
  entry at a base index.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkedCTAt

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCTCall (callPub)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (phys)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (CalleeSpec InFrame runOf)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionCallCTAt (calleeTab_ct_sound_at)
open CatCrypt.Crypto.Hax (LinkedFn HaxModule)

/-- The interface of the kind of a linked kernel `l` at the data `c` of its code `qk` is a
    specification of `qk`, has the clobber set of `c`, a footprint in the frame of `c` or its
    destination, and the public relation implied by agreement on the public registers. -/
theorem kernelKind_sig_facts {l : LinkedFn} (hk : LinkedKernel l) {c : CalleeData}
    (hlc : l.calleeData = some c) {qk : List RInstr} (hq : decodeLprog c.bytes = some qk) :
    CalleeSpec (runOf ctRegime qk) (kernelKind l c).sig
      ∧ (∀ x, c.clob.contains x = false → (kernelKind l c).sig.clob x = false)
      ∧ (∀ s x, (kernelKind l c).sig.foot s x → InFrame (s.regs "%rsp") c.frame x
        ∨ ∃ w ∈ c.outDst?, RegionSep.destAt w.1 w.2 s x)
      ∧ ∀ s₁ s₂, (kernelKind l c).sig.pre s₁ → (kernelKind l c).sig.pre s₂ →
        (callPub c.pubRegs).Agree s₁ s₂ → (kernelKind l c).sig.pub s₁ s₂ := by
  obtain ⟨hcres, -, -, hcclob, hcframe, -, -, -, -, -, hcpubRegs, -⟩ :=
    LinkedFn.calleeData_eq hlc
  obtain ⟨-, hspec, -, -⟩ := hk.kind_facts hlc
  obtain ⟨qk', hqk, hm⟩ := hk.contract_code hlc
  obtain rfl := Option.some.inj (hq.symm.trans hqk)
  obtain ⟨args, res, hks⟩ : ∃ args res, (kernelKind l c).sig = l.contractSig args res := by
    unfold kernelKind
    cases c.res <;> exact ⟨_, _, rfl⟩
  have hX := X86Backend.ImageAddrCallMeets.CalleeKind.calleeSpec_of_spec (hspec _ hm)
  refine ⟨hX, fun x hx => ?_, ?_, fun s₁ s₂ _ _ hpa => ?_⟩
  · rw [hks]
    change l.clob.contains x = false
    rw [← hcclob]
    exact hx
  · rw [hks]
    change ∀ s x, (l.contractSig c.args c.res.reg?).foot s x → _
    rw [hcframe]
    rcases (hk.code c hlc).1 with ⟨hL, -⟩ | ⟨po, n, hL, -⟩
    · exact fun s x hf =>
        .inl (X86Backend.LinkedFnContract.footBelow_contractSig hL.result _ _ s x hf)
    · obtain ⟨n0, kd, hcr⟩ : ∃ n0 kd, c.res = .out n0 kd := by
        cases h' : c.res with
        | reg r =>
            rw [h'] at hcres
            simp [LinkedFn.calleeRes, hL.result] at hcres
        | out n0 kd => exact ⟨n0, kd, rfl⟩
      obtain ⟨r0, a0, hres0, hak, har, -⟩ := LinkedFn.calleeRes_out (hcr ▸ hcres)
      rw [hL.result] at hres0
      cases hres0
      have hmap : c.args.map phys = l.layout.args.map (·.reg) := by
        have h2 := congrArg (List.map Prod.fst) hL.args
        rw [← CalleeData.ins_map_fst]
        simpa [List.map_map, Function.comp_def] using h2.symm
      have hrd : phys c.resReg = phys po := by
        have h3 := congrArg (·[kd]?) hmap
        simp only [List.getElem?_map, hak, Option.map_some] at h3
        obtain ⟨y, hy, hyp⟩ := Option.map_eq_some_iff.mp h3
        simp only [CalleeData.resReg, hcr, List.getD_eq_getElem?_getD, hy,
          Option.getD_some]
        rw [hyp, har]
      intro s x hf
      rcases X86Backend.LinkedFnContract.footBelowOut_contractSig hL _ _ s x hf with
        h | ⟨j, hj, hx⟩
      · exact .inl h
      · refine .inr ⟨(phys c.resReg, n), by simp [CalleeData.outDst?, hcr], j, hj, ?_⟩
        rw [hrd]
        exact hx
  · rw [hks]
    change l.pubRegsAgree s₁ s₂
    refine ⟨hpa.1 _ List.mem_cons_self,
      fun a ha hp => hpa.1 _ (List.mem_cons_of_mem _ ?_)⟩
    rw [hcpubRegs]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, hp⟩, rfl⟩


/-- Two runs, from the base index `pre.length`, of the bytes of a calling body of an entry placed
    between `pre` and `post`, from public-agreeing entry states with source runs, have equal
    traces. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.Haxc.NFEntry.linked_ct_at (E : NFEntry)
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
      = some (P, bytes))
    {prog : List RInstr} (hd : decodeLprog bytes = some prog) (pre post : List RInstr)
    {s₁ s₂ e₁ e₂ : AState} {t₁ t₂ : List CT.CTLeak} (hR₁ : σ.Regions s₁) (hR₂ : σ.Regions s₂)
    (hr₁ : ∃ v, E.Runs σ s s₁ v) (hr₂ : ∃ v, E.Runs σ s s₂ v) (hag : σ.PubAgree s₁ s₂)
    (hrun₁ : RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post)
      pre.length s₁ t₁ e₁)
    (hrun₂ : RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post)
      pre.length s₂ t₂ e₂) :
    t₁ = t₂ := by
  obtain ⟨-, w, hw, hJb, hcfw, -⟩ := compileRegion_ctx (nfCtx_wide σ) h1
  obtain ⟨T, ⟨r0, hr0, hcT⟩, -, -, hndT, hneB, pr, hct, hrest⟩ :=
    regionBack_spec_callee hJb (hcfw.trans hcf)
  obtain ⟨T', ⟨w', r0', hw', hr0', hcT'⟩, -, -, -, -, hdq, -, sg, hsg, H⟩ :=
    E.call_halts_tab_at hnd hk hq0 hp hcf h1 pre []
  rw [hw, Option.some.injEq] at hw'
  subst hw'
  rw [hr0, Option.some.injEq] at hr0'
  subst hr0'
  rw [hcT, Option.some.injEq, Option.some.injEq] at hcT'
  subst hcT'
  obtain ⟨hnoc, hRB, hdB⟩ := hrest (fun c => moduleBlock (E.linked s) c.name) hdq
  have hfacts : ∀ c ∈ T.fns, CalleeSpec (runOf ctRegime (moduleBlock (E.linked s) c.name))
        (sg c.name)
      ∧ (∀ x, c.clob.contains x = false → (sg c.name).clob x = false)
      ∧ (∀ s x, (sg c.name).foot s x → InFrame (s.regs "%rsp") c.frame x
        ∨ ∃ w ∈ c.outDst?, RegionSep.destAt w.1 w.2 s x)
      ∧ ∀ s₁ s₂, (sg c.name).pre s₁ → (sg c.name).pre s₂ →
        (callPub c.pubRegs).Agree s₁ s₂ → (sg c.name).pub s₁ s₂ := by
    intro c hc
    obtain ⟨l, hl, hlc, hsgc⟩ := hsg c hc
    rw [hsgc]
    exact kernelKind_sig_facts (hk l hl) hlc (hdq c hc)
  obtain ⟨v₁, hv₁⟩ := hr₁
  obtain ⟨v₂, hv₂⟩ := hr₂
  obtain ⟨pc₁, hd₁, -, sa₁', hO₁, -⟩ := H s₁ hR₁ v₁ hv₁
  obtain ⟨pc₂, hd₂, -, sa₂', hO₂, -⟩ := H s₂ hR₂ v₂ hv₂
  rw [hdB, Option.some.injEq] at hd₁ hd₂
  obtain rfl := eq_of_append_shiftProg hd₁.symm
  obtain rfl := eq_of_append_shiftProg hd₂.symm
  rw [hd, Option.some.injEq] at hdB
  subst hdB
  rw [List.append_nil] at hO₁ hO₂
  exact calleeTab_ct_sound_at hndT hneB hnoc hRB pre post hct sg hfacts hag hR₁ hR₂ hO₁ hO₂
    hrun₁ hrun₂

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkedCTAt
