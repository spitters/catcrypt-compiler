/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall

/-!
# The refusal of a module at the call signatures of its linked functions

The refusal `HaxModule.refusal?` of a module reads its linked functions only through their
callees (`LinkedFn.callee`): their names, parameters and result types. A linked function can
therefore be replaced, in a refusal, by the signature stand-in `LinkedFn.sigStandIn` of its
name, parameters and result type, which carries the empty contract and no code. A refusal
decided by evaluation at the stand-ins does not evaluate the meaning, the contract or the
bytes of a linked kernel.

## Main definitions

* `LinkedFn.sigStandIn`: the linked function of a call signature, with the empty contract
  and no code.

## Main results

* `refusal?_linked_callee`: the refusal of a module is a function of the callees of its
  linked functions.
* `refusal?_sigStandIn`: the refusal of a module is its refusal at the signature stand-ins
  of its linked functions.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc

open CatCrypt.Crypto.Hax (HaxModule LinkedFn ModFn)
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect (NfTy)

/-- **The signature stand-in** of the call signature `name : params → res`: the linked
    function with that name, those parameters and that result type, the layout `layout`
    (empty by default), no meaning, the empty contract (no entry state satisfies `pre`) and
    no code. -/
def _root_.CatCrypt.Crypto.Hax.LinkedFn.sigStandIn (name : String)
    (params : List (String × NfTy)) (res : NfTy) (layout : AbiLayout := default) :
    LinkedFn where
  name := name
  params := params
  res := res
  sem := fun _ => none
  sem_res := fun _ _ h => by cases h
  layout := layout
  pre := fun _ => False
  foot := fun _ _ => False
  post := fun _ _ => False
  pub := fun _ _ => True
  pub_of_regs := fun _ _ _ _ => trivial
  post_sem := fun _ _ _ h => h.elim
  clob := []
  frame := 0
  bytes := []

/-- The callee of the signature stand-in of a linked function is its callee (an unfolding
    lemma of `LinkedFn.sigStandIn` and `LinkedFn.callee`). -/
@[simp] theorem _root_.CatCrypt.Crypto.Hax.LinkedFn.sigStandIn_callee (l : LinkedFn)
    (layout : AbiLayout) : (LinkedFn.sigStandIn l.name l.params l.res layout).callee =
      l.callee := rfl

/-- **The refusal is a function of the callees of the linked functions**: two modules
    with the same entry, callees and depth whose linked functions have the same callees have
    the same refusal. -/
theorem refusal?_linked_callee (σ : AbiLayout) (te : _root_.Hax.TExpr) (fs : List ModFn)
    (d : Nat) (ls ls' : List LinkedFn) (h : ls'.map LinkedFn.callee = ls.map LinkedFn.callee) :
    HaxModule.refusal? σ ⟨te, fs, d, ls'⟩ = HaxModule.refusal? σ ⟨te, fs, d, ls⟩ := by
  have hall : ∀ g : CatCrypt.Crypto.Hax.ImpToNF.CrateFn → Bool,
      (ls'.all fun l => g l.callee) = (ls.all fun l => g l.callee) := by
    intro g
    simpa [List.all_map, Function.comp_def] using congrArg (fun xs => xs.all g) h
  have hfind : ∀ g : CatCrypt.Crypto.Hax.ImpToNF.CrateFn → Bool,
      ((ls'.find? fun l => g l.callee).map fun l => l.name) =
        ((ls.find? fun l => g l.callee).map fun l => l.name) := by
    intro g
    have e := congrArg (fun xs => (xs.find? g).map CatCrypt.Crypto.Hax.ImpToNF.CrateFn.name) h
    simp only [List.find?_map, Option.map_map, Function.comp_def] at e
    exact e
  have h1 : (ls'.all fun l => linkNameOk l.name) = (ls.all fun l => linkNameOk l.name) :=
    hall fun c => linkNameOk c.name
  have h2 : ls'.all linkSigOk = ls.all linkSigOk :=
    hall fun c => (c.params.all fun p => linkResOk p.2) && linkResOk c.res
  have h3 : ((ls'.find? fun l => !linkSigOk l).map fun l => l.name) =
      ((ls.find? fun l => !linkSigOk l).map fun l => l.name) :=
    hfind fun c => !((c.params.all fun p => linkResOk p.2) && linkResOk c.res)
  have h4 : ((ls'.find? fun l => !linkNameOk l.name).map fun l => l.name) =
      ((ls.find? fun l => !linkNameOk l.name).map fun l => l.name) :=
    hfind fun c => !linkNameOk c.name
  simp only [HaxModule.refusal?, HaxModule.linkedFns, HaxModule.inline?, HaxModule.linkSig,
    HaxModule.prepared, h1, h2, h3, h4, h]
  rfl

/-- **The refusal at the signature stand-ins**: the refusal of a module whose linked
    functions have the call signatures `ss` (name, parameters, result type) is its refusal at
    the signature stand-ins of `ss`. A refusal evaluated on the right-hand side evaluates no
    meaning, contract or code of a linked function. -/
theorem refusal?_sigStandIn (σ : AbiLayout) (te : _root_.Hax.TExpr) (fs : List ModFn)
    (d : Nat) (ls : List LinkedFn) (ss : List (String × List (String × NfTy) × NfTy))
    (h : ls.map (fun l => (l.name, l.params, l.res)) = ss) :
    HaxModule.refusal? σ ⟨te, fs, d, ls⟩ =
      HaxModule.refusal? σ ⟨te, fs, d, ss.map fun s => LinkedFn.sigStandIn s.1 s.2.1 s.2.2⟩ := by
  refine (refusal?_linked_callee σ te fs d _ _ ?_).symm
  subst h
  simp only [List.map_map, Function.comp_def]
  rfl

end CatCrypt.Crypto.SecureCompilation.Haxc
