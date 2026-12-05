/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.R3UPair
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeGoodCheck

/-!
# The conclusion of `R3StatementFA TypedAns` at every result of `compileA`

`compileA m σ fname` runs the stages `pairStage` (the narrow stage, then the pair tail stage)
and compiles the staged module. The output of the chain on the staged program either has no
`call` (`R3UPair.r3FA_callFreeK_all`) or keeps a call of a linked function
(`NFCallTreeGoodCheck.r3FA_of_shape_goodBodies` at the staged module, then
`R3UPair.r3FA_of_pairStage`). `r3FA_compileA` splits on these two cases and states its
hypotheses at the module `m`; the stages keep the functions and the linked functions of `m`
(`pairStage_fst`), so the hypotheses transfer to the staged module.

The side conditions of `r3FA_compileA`, all on the linked functions and the functions of `m`:

* `hnd`: the names of the linked functions are distinct. Bool check:
  `(m.linked.map (·.name)).Nodup` is decidable.
* `hk`: each linked function is a `LinkedKernel`, a structure of propositions on its meaning,
  precondition and code; no Bool check of it exists, and the kernels of `HashTemplate` prove it
  one by one (`keccakF_linked`, `chachaKernel_linked`, ...).
* `hgb`: the check `goodBodiesB m` of the bodies of the functions (a Bool function). The
  call-free case needs only its consequence `GoodCall` (`goodCall_of_bodies`).

The other premises of `r3FA_of_shape_goodBodies` follow: the names of the linked functions are
no inner heads, since `haxToNF` checks `linkNameOk` (`R3UGate.haxToNF_eq_some_innerHead`); the
conditions `spineArgsOk` hold for every expression (`NFCallTreeInlineSpine.spineArgsOk_eq_true`);
the tree call environment is the one that answers every call by `none`.

## Main results

* `pairStage_fst`: the staged module is `m` with another entry.
* `pairTailOf_pairStage`, `narrowOk_pairStage`, `compileA_pairStage`: the staged module and
  layout have no pair tail and no narrow parameter, and `compileA` at them is `compileA m σ`.
* `r3FA_compileA`: `R3Concl m σ bytes` for every result `(P, bytes)` of `compileA m σ fname`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Universal

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (entryCtx)
open CatCrypt.Crypto.Hax (HaxModule hax64WExit)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall

/-- The module of the stages is the module with another entry. -/
theorem pairStage_fst (m : HaxModule) (σ : AbiLayout) :
    ∃ e, (pairStage m σ).1 = { m with entry := e } := by
  unfold pairStage pairTailStage narrowStage
  split <;> split <;> exact ⟨_, rfl⟩

/-- The module and the layout of the stages have no narrow parameter read at its width. -/
theorem narrowOk_pairStage (m : HaxModule) (σ : AbiLayout) :
    narrowOk (pairStage m σ).1 (pairStage m σ).2 = false := by
  have hn := R3UNarrow.narrowOk_narrowStage m σ
  unfold pairStage
  cases hpt : pairTailOf (narrowStage m σ).1 (narrowStage m σ).2 with
  | none => simpa [pairTailStage, hpt] using hn
  | some d =>
      obtain ⟨hs, -, hn₂, -⟩ := R3UPair.pairTailStage_some hn hpt
      rw [hs]
      exact hn₂

/-- The module and the layout of the stages have no pair tail. -/
theorem pairTailOf_pairStage (m : HaxModule) (σ : AbiLayout) :
    pairTailOf (pairStage m σ).1 (pairStage m σ).2 = none := by
  have hn := R3UNarrow.narrowOk_narrowStage m σ
  unfold pairStage
  cases hpt : pairTailOf (narrowStage m σ).1 (narrowStage m σ).2 with
  | none => simp [pairTailStage, hpt]
  | some d =>
      obtain ⟨hs, hpt₂, -⟩ := R3UPair.pairTailStage_some hn hpt
      rw [hs]
      exact hpt₂

/-- `compileA` at the module and the layout of the stages is `compileA` at `m` and `σ`. -/
theorem compileA_pairStage (m : HaxModule) (σ : AbiLayout) (fname : String) :
    compileA (pairStage m σ).1 (pairStage m σ).2 fname = compileA m σ fname := by
  rw [pairTailOf_none_compileA_eq (pairTailOf_pairStage m σ) fname (narrowOk_pairStage m σ)]
  rfl

/-- **The conclusion of `R3StatementFA TypedAns` at every result of `compileA`.** Let `compileA`
    return `(P, bytes)` on a module `m` and a layout `σ`, let the names of the linked functions
    of `m` be distinct, each linked function a `LinkedKernel`, and let
    the functions of `m` pass `goodBodiesB`. Then `R3Concl m σ bytes` holds, with or without
    narrow parameters, with or without a pair tail, and whether or not the output of the chain
    keeps a call. -/
theorem r3FA_compileA {m : HaxModule} {σ : AbiLayout} {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hgb : NFCallTreeGoodCheck.goodBodiesB m = true) :
    R3UNarrow.R3Concl m σ bytes := by
  have hc' := (compileA_pairStage m σ fname).trans hc
  have hn' := narrowOk_pairStage m σ
  have hpt' := pairTailOf_pairStage m σ
  obtain ⟨e, he⟩ := pairStage_fst m σ
  by_cases hcf : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry (pairStage m σ).2)) [t])
      (p : NFProg jasminDialect (nfCtx (pairStage m σ).2) [mapTy (catTy q.1)]),
      haxToNF (pairStage m σ).2 (pairStage m σ).1 = some q →
      (extChain (linkedDecls (pairStage m σ).1 hax64WExit) _ q.1).run q.2 = some p →
      p.callFree = true
  · obtain ⟨hfp, hbody, hintB⟩ :=
      NFCallTreeGoodCheck.goodBodiesB_sound (m := (pairStage m σ).1) (by rw [he]; exact hgb)
    have hgood := NFCallTreeR3Linked.goodCall_of_bodies hc' hn' hpt' hfp hbody hintB
    rw [he] at hgood
    exact R3UPair.r3FA_callFreeK_all hc hcf hgood
  · refine R3UPair.r3FA_of_pairStage ?_
    have hcf' : ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry (pairStage m σ).2)) [t])
        (p : NFProg jasminDialect (nfCtx (pairStage m σ).2) [mapTy (catTy q.1)]),
        haxToNF (pairStage m σ).2 (pairStage m σ).1 = some q →
        (extChain (linkedDecls (pairStage m σ).1 hax64WExit) _ q.1).run q.2 = some p →
        p.callFree = false := by
      intro q p hq hp
      apply Bool.eq_false_iff.mpr
      intro htrue
      apply hcf
      intro q' p' hq' hp'
      rw [hq] at hq'
      cases hq'
      rw [hp] at hp'
      cases hp'
      exact htrue
    have hca : compileARegion (pairStage m σ).1 (pairStage m σ).2 fname = some (P, bytes) := by
      rw [← pairTailOf_none_compileA_eq hpt' fname hn']
      exact hc'
    have hca' := (NFEntry.compileR_eq_bind haxEntry (pairStage m σ).1 (pairStage m σ).2 fname
      ((pairStage m σ).1.linked.filterMap CatCrypt.Crypto.Hax.LinkedFn.calleeData)).symm.trans hca
    obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp hca'
    have hin := R3UGate.haxToNF_eq_some_innerHead hq
    exact NFCallTreeGoodCheck.r3FA_of_shape_goodBodies hc' (by rw [he]; exact hnd)
      (by rw [he]; exact hk) hn' hpt' hcf' ⟨fun _ _ _ _ => .ret none⟩ (fun _ _ _ _ => rfl)
      hin (NFCallTreeInlineSpine.spineArgsOk_eq_true _)
      (fun _ _ => NFCallTreeInlineSpine.spineArgsOk_eq_true _) (by rw [he]; exact hgb)

/- The side conditions of `r3FA_compileA` other than `hc` hold at the module of one function. -/
example (te : _root_.Hax.TExpr) :
    ((HaxModule.single te).linked.map (·.name)).Nodup ∧
    (∀ l ∈ (HaxModule.single te).linked, LinkedKernel l) ∧
    NFCallTreeGoodCheck.goodBodiesB (HaxModule.single te) = true := by
  simp [HaxModule.single, NFCallTreeGoodCheck.goodBodiesB]

end CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Universal
