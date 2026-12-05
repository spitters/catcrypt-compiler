/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeGoodCall
public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeModuleAns
public import CatCrypt.Crypto.SecureCompilation.Haxc.R3UHandlerFacts
public import CatCrypt.Crypto.SecureCompilation.Haxc.ExportChainOps

/-!
# Calls through the narrow-word stages and events of tree combinators

Mask elimination and the carry pairs, two of the stages of `narrowPrep`, keep `callsAll C`
at every predicate `C` on the calls. The tree combinators `obind`, `ofoldl` and `owhileIter`
keep a condition on the events of a call tree.

## Main results

* `callsAll_maskElimGo`, `callsAll_carryPairGo`: the two stages keep `callsAll C`.
* `allEv_obind`, `allEv_ofoldl`, `allEv_owhileIter`: the combinators keep `AllEv G`.
* `allEv_mono`: `AllEv` is monotone in the condition.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Ev

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.PassChain
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgPasses
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminComCorrect (ctMapValD)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgCatToJasmin (catToJasmin
  catToJasmin_regionTypes)
open CatCrypt.Crypto.SecureCompilation.VIR.NarrowWords (wideTy narrowPrep maskElimGo
  carryPairGo carryInsert)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (tableOf entryCtx hax64NFWordTy)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (TreeCallEnv nfCallSig obind ofoldl
  owhileIter treeAt pureReader)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeMont (mfTree mfEnv innerHead)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFMontify (montTag?)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (AllEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (EvOK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeWebs (resLen)
open CatCrypt.Crypto.SecureCompilation.Haxc.ChainTotal (callsAll callsAll_rename?)
open CatCrypt.Crypto.SecureCompilation.Haxc.ExportChainOps
open _root_.Hax.FieldTag (fieldHeadB)
open Ctxt (Valuation)

/-! ## The narrow-word stages -/

/-- Mask elimination keeps `callsAll C`: it keeps every call at its symbol and signature. -/
theorem callsAll_maskElimGo (C : String → List JasminTy → List JasminTy → Bool)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) :
    ∀ {Δ : Ctxt jasminDialect} (A : NarrowWords.Facts Γ) (ren : Ctxt.Hom Γ Δ),
      callsAll C (maskElimGo p A ren) = callsAll C p := by
  induction p with
  | ret vs => intro Δ A ren; rfl
  | var e k ih =>
      intro Δ A ren
      simp only [maskElimGo]
      split
      · split
        · exact ih _ _
        · exact ih _ _
      · exact ih _ _
  | forLoop count inits body k ihb ihk =>
      intro Δ A ren
      simp only [maskElimGo, callsAll, ihb, ihk]
  | ifThenElse cond thn els k iht ihe ihk =>
      intro Δ A ren
      simp only [maskElimGo, callsAll, iht, ihe, ihk]
  | whileLoop inits body k ihb ihk =>
      intro Δ A ren
      simp only [maskElimGo, callsAll, ihb, ihk]
  | call f args k ih =>
      intro Δ A ren
      simp only [maskElimGo, callsAll, ih]

/-- The carry pairs keep `callsAll C`: an inserted binding is no call. -/
theorem callsAll_carryPairGo (C : String → List JasminTy → List JasminTy → Bool)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) :
    ∀ prev : Option (Nat × List Nat), callsAll C (carryPairGo prev p) = callsAll C p := by
  induction p with
  | ret vs => intro prev; rfl
  | var e k ih =>
      intro prev
      unfold carryPairGo
      split
      · split
        · simp only [callsAll, ih]
        · unfold carryInsert
          split
          · rename_i e' k' he hk
            simp only [callsAll, callsAll_rename? _ _ hk, ih]
          · simp only [callsAll, ih]
      · simp only [callsAll, ih]
  | forLoop count inits body k ihb ihk =>
      intro prev
      simp only [carryPairGo, callsAll, ihb, ihk]
  | ifThenElse cond thn els k iht ihe ihk =>
      intro prev
      simp only [carryPairGo, callsAll, iht, ihe, ihk]
  | whileLoop inits body k ihb ihk =>
      intro prev
      simp only [carryPairGo, callsAll, ihb, ihk]
  | call fn args k ih =>
      intro prev
      simp only [carryPairGo, callsAll, ih]

/-! ## The events of the tree -/

section Tree

variable {E : EventSig} {G : E.Event → Prop}

/-- `obind` of a tree and continuations whose events meet `G` has its events in `G`. -/
theorem allEv_obind {α β : Type} {t : CallTree E (Option α)} {k : α → CallTree E (Option β)}
    (ht : AllEv G t) (hk : ∀ a, AllEv G (k a)) : AllEv G (obind t k) := by
  induction t with
  | ret o =>
      cases o with
      | none => trivial
      | some a => exact hk a
  | vis e c ih => exact ⟨ht.1, fun a => ih a (ht.2 a)⟩

/-- `AllEv` is monotone in the condition. -/
theorem allEv_mono {R : Type} {G' : E.Event → Prop} (hG : ∀ e, G e → G' e) :
    ∀ {t : CallTree E R}, AllEv G t → AllEv G' t := by
  intro t
  induction t with
  | ret _ => intro _; trivial
  | vis e c ih => exact fun ht => ⟨hG e ht.1, fun a => ih a (ht.2 a)⟩

/-- A fold of steps whose events meet `G` has its events in `G`. -/
theorem allEv_ofoldl {α β : Type} {f : β → α → CallTree E (Option β)}
    (hf : ∀ b a, AllEv G (f b a)) : ∀ (l : List α) (b : β), AllEv G (ofoldl f l b)
  | [], _ => trivial
  | a :: l, b => allEv_obind (hf b a) fun b' => allEv_ofoldl hf l b'

/-- An exit-flag iteration of a body whose events meet `G` has its events in `G`. -/
theorem allEv_owhileIter {d : Dialect.{0, 0}} [TyDenote d.Ty] [HasBoolBit d] {cs : List d.Ty}
    {s : Valuation cs → CallTree E (Option (Valuation (HasBitType.bit (d := d) :: cs)))}
    (hs : ∀ a, AllEv G (s a)) : ∀ (n : Nat) (a : Valuation cs),
      AllEv G (owhileIter s n a)
  | 0, _ => trivial
  | n + 1, a => allEv_obind (hs a) fun r => by
      split
      · exact allEv_owhileIter hs n _
      · trivial

end Tree

end CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Ev
