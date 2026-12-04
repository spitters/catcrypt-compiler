/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTyped
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3EvKinds

/-!
# The arguments along the chain at word and word-array types

`NFProgCallTreeEvent.encAll_wordsOf` relates the encodings of the arguments of a leaf call to the
words of the arguments of the call of `jasminDialect` the chain relates to it, at argument types
each a word or an integer. At argument types of `wordArrTy`, which adds arrays of `64`-bit words,
the encodings are the source values `insVals` of those words at the parameter kinds of the
argument types (`encAll_insVals`): a scalar takes one word, an array of `n` words the next `n`.

With it, the front relation `FrontRET` and the chain relation carry a back relation whose events
satisfy `contractREG` at the source values `insVals (linkedKinds l)` of their words over to the
composed relation (`contractREG_of_compK_back`), at linked functions whose parameters pass
`wordArrTy`.

## Main results

* `wordArrTy_cases`: a type of `wordArrTy` is the `64`-bit word, the integer or an array of
  `64`-bit words.
* `encAll_insVals`: the encodings of word and word-array arguments related along the chain are
  the source values of the words of the transported arguments at their kinds.
* `kinds_frontRET`: the kinds of the transported argument types of a leaf call related by
  `FrontRET` are the parameter kinds of the linked function.
* `LinkedKernel.linkedKinds_eq_ins`: the parameter kinds of a linked kernel are the kinds of the
  parameters of its data.
* `contractREG_of_compK_back`: the composed event relation at a back relation that implies
  `contractREG` at the source values of its words implies `contractREG`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeArgsArr

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.BlockLoweringExtend (transArgs)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminComCorrect (ctTransTy)
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgCatToJasmin (catToJasmin)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions (wordsOf)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (enc encAll hax64NFWordTy)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn wordVal insVals)
open CatCrypt.Crypto.SecureCompilation.Haxc (kindOfTy linkedKinds)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (NFCall)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeExt (leafSig)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeChain (CompRE)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRegion (ChainRE)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvent (IsCallEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeContract (contractREG)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeTyped (FrontRET)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open _root_.Hax

/-- **The types of words and word arrays**: a type of `wordArrTy` is the `64`-bit word, the
    integer or an array of `64`-bit words. -/
theorem wordArrTy_cases {a : NfTy} (h : wordArrTy a = true) :
    a = .word 64 ∨ a = .int ∨ ∃ n, a = .arr n (.word 64) := by
  unfold wordArrTy at h
  split at h
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · unfold hax64NFWordTy at h
    split at h <;> grind

/-- The source values of words at an array kind of `n` words followed by further kinds: the
    first `n` words as a source array, the rest at the further kinds. -/
theorem insVals_words_append (n : Nat) (ks : List ArgKind)
    (L W : List (BitVec 64)) (hL : L.length = n) :
    insVals (.words n :: ks) (L ++ W) = .array (L.map wordVal) :: insVals ks W := by
  subst hL
  simp [insVals]

/-- **The encodings of word and word-array arguments along the chain.** At argument types of
    `wordArrTy`, the encodings of arguments related by `VRelL` to arguments of `catCryptDialect`
    are the source values `insVals` of the words of their transports to `jasminDialect` and
    through the widening, at the kinds of the transported argument types. -/
theorem encAll_insVals : ∀ (as : List NfTy), (as.all wordArrTy = true) →
    ∀ (x : HVector NfTy.denote as) (y : Ctxt.Valuation (d := catCryptDialect) (as.map catTy)),
      VRelL as x y →
      encAll as x = insVals
        ((((as.map catTy).map catToJasmin.mapTy).map NarrowWords.widenP.mapTy).map kindOfTy)
        (wordsOf (transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
          (transArgs catToJasmin.mapTy (fun x => ctTransTy x) y)))
  | [], _, .nil, .nil, _ => rfl
  | a :: as, ha, .cons x xs, .cons y ys, ⟨hxy, hr⟩ => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    have ih := encAll_insVals as ha.2 xs ys hr
    rcases wordArrTy_cases ha.1 with rfl | rfl | ⟨n, rfl⟩
    · rw [encAll, ih]
      cases hxy
      rfl
    · rw [encAll, ih]
      subst hxy
      rfl
    · rw [encAll, ih]
      change _ = insVals (.words n :: _)
        (List.ofFn (fun j => (NarrowWords.transTy
          (ctTransTy (t := catTy (NfTy.arr n (NfTy.word 64))) y) j).setWidth 64) ++ _)
      rw [insVals_words_append _ _ _ _ (List.length_ofFn)]
      simp only [enc, List.map_ofFn, Function.comp_def, wordVal]
      congr 2
      refine congrArg List.ofFn (funext fun j => ?_)
      congr 1
      rw [show NarrowWords.transTy (ctTransTy (t := catTy (NfTy.arr n (NfTy.word 64))) y) j
          = (y j).setWidth (NarrowWords.wideW 64) from rfl, hxy j,
        show NarrowWords.wideW 64 = 64 from rfl]
      simp

/-- **The kinds of the transported argument types of a leaf call related by `FrontRET`** are the
    parameter kinds `linkedKinds l` of the linked function `l` of its name. -/
theorem kinds_frontRET {m : HaxModule} {e₀ : linkSig.Event} {e₁ : leafSig.Event}
    (h : FrontRET m e₀ e₁) {l : LinkedFn}
    (hl : m.linked.find? (·.name == LinkCall.name e₀) = some l) :
    (((e₁.argTys.map catTy).map catToJasmin.mapTy).map NarrowWords.widenP.mapTy).map kindOfTy
      = linkedKinds l := by
  rw [h.2 l hl]
  simp only [linkedKinds, List.map_map, Function.comp_def, NarrowWords.widenP,
    NFCallTreeR3EvKinds.kindOfTy_wideTy]
  rfl

/-- **The parameter kinds of a linked kernel are the kinds of the parameters of its data**: at
    the data `c` of a linked kernel `l` of either shape, `linkedKinds l = c.ins.map (·.2)`. -/
theorem LinkedKernel.linkedKinds_eq_ins {l : LinkedFn} (K : LinkedKernel l) {c : CalleeData}
    (hc : l.calleeData = some c) : linkedKinds l = c.ins.map (·.2) := by
  rw [K.kinds c hc]
  rcases (K.code c hc).1 with ⟨hL, -⟩ | ⟨po, n, hL, -⟩
  · have h2 := congrArg (List.map Prod.snd) hL.args
    simpa [List.map_map, Function.comp_def] using h2
  · have h2 := congrArg (List.map Prod.snd) hL.args
    simpa [List.map_map, Function.comp_def] using h2

/-- **The composed event relation at a back relation that implies `contractREG`.** Let the
    parameters of the linked functions of `m` pass `wordArrTy` and their results `linkResOk`, and
    let the back relation `B` relate a call `ev` of `jasminDialect` of a linked function `l` to a
    target call event of the linked reader only where `contractREG` relates the call of `ev.name`
    at the source values of the words of `ev.args` at the kinds `linkedKinds l` to it. A source
    call related to a target call event of the linked reader at the entry of a call by the
    composition of the event relations of the front, the chain and `B` is related to it by
    `contractREG`. -/
theorem contractREG_of_compK_back {m : HaxModule}
    (hparA : ∀ l ∈ m.linked, (∀ p ∈ l.params, wordArrTy p.2 = true) ∧ linkResOk l.res = true)
    {B : NFCall jasminDialect → (kSig AState).Event → Prop}
    (hB : ∀ (ev : NFCall jasminDialect) (e₅ : (kSig AState).Event) (l : LinkedFn),
      m.linked.find? (·.name == ev.name) = some l → B ev e₅ → IsCallEv (linkRead m) e₅ →
        contractREG m ⟨ev.name, insVals (linkedKinds l) (wordsOf ev.args)⟩ e₅)
    {e₀ : linkSig.Event} {e₅ : (kSig AState).Event}
    (h : CompRE (FrontRET m) (CompRE ChainRE
      (fun e₄ e₅ => B e₄ e₅ ∧ IsCallEv (linkRead m) e₅)) e₀ e₅) :
    contractREG m e₀ e₅ := by
  obtain ⟨e₁, hFT, e₄, ⟨e₃, ⟨e₂, hE, hM⟩, hW⟩, hB', hcall⟩ := h
  obtain ⟨hn1, ha1, l, hl, -⟩ := hFT.1
  have hlm := List.mem_of_find?_eq_some hl
  have hall : e₁.argTys.all wordArrTy = true := by
    rw [hFT.2 l hl]
    grind
  have hkinds := kinds_frontRET hFT hl
  obtain ⟨n₂, as₂, rs₂, xs₂⟩ := e₂
  obtain ⟨hn2, hty2, -, hv2⟩ := hE
  dsimp only at hn2 hty2
  subst hty2
  subst hM
  subst hW
  generalize hev : (⟨n₂, ((e₁.argTys.map catTy).map catToJasmin.mapTy).map
      NarrowWords.widenP.mapTy, (rs₂.map catToJasmin.mapTy).map NarrowWords.widenP.mapTy,
      transArgs NarrowWords.widenP.mapTy (fun x => NarrowWords.transTy x)
        (transArgs catToJasmin.mapTy (fun x => ctTransTy x) xs₂)⟩ :
      NFProgCallTree.NFCall jasminDialect) = ev at hB'
  have hevn : ev.name = e₀.name := by rw [← hev, ← hn1, ← hn2]
  have he₀ : e₀ = ⟨ev.name, insVals (linkedKinds l) (wordsOf ev.args)⟩ := by
    obtain ⟨n₀, a₀⟩ := e₀
    dsimp only at hn1 ha1 hl hevn ⊢
    rw [hevn, ha1, encAll_insVals _ hall _ _ hv2, hkinds, ← hev]
  rw [he₀]
  exact hB ev e₅ l (by rw [hevn]; exact hl) hB' hcall

end CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeArgsArr
