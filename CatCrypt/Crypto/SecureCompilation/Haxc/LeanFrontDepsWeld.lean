/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquaresLinked
public import HaxAscent.Ascent.TableCongr

/-!
# From a linked function to a field of a Deps instance

An extraction generic over a class of operations corresponds to a Lean function under a table
`bi` that answers each operation by a field of an instance (the generated table of the
extraction at the instance). The compiled code calls linked kernels `ls` in place of the
operations, and the compiler theorem `leanFront_correct_linked` takes the correspondence
under `linkBi ls hax64WExit`, the table of the module of the entry and the linked functions
(`table_entryLinked`). A correspondence moves from `bi` to `linkBi ls hax64WExit` when the
second table includes the first on every name the entry calls: each linked function returns
the value `bi` returns at its name, and at every other called name `hax64WExit` returns the
value `bi` returns. Inclusion, not agreement, is asked: off the encoded values of its sizes a
linked function may return `none` where `bi` returns a value only if no run of the entry
reaches such a call, and a run that ends in a value under `bi` is the same run under every
larger table (`denote'_mono`).

## Main results

* `fnCorres_of_tableLE`: a function correspondence holds under every table that includes
  the table on the called names.
* `linkBi_tableLE`: the table of linked functions includes `bi` on the names accepted by
  `ok` when each linked function includes `bi` at its name and the base table includes `bi`
  at every other accepted name.
* `fnCorres_linked_of_deps`: a correspondence under `bi` is a correspondence under
  `linkBi ls hax64WExit`; `fnCorres_linked_of_deps_eq` is its form under agreement.
* `ascent_sq_deps`: the ascent square at the module of an entry and linked functions, from a
  correspondence under `bi`.
* `leanFront_correct_deps`: the compiled bytes of that module compute the function of a
  correspondence under `bi`, as the pasting of `bytes_of_spec_linked` and `ascent_sq_deps`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontDepsWeld

open CatCrypt.Refinement CatCrypt.Refinement.RelLaxSq
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquares
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsC)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.Hax (hax64WExit spineLamFree HaxModule LinkedFn linkBi)
open _root_.Hax (TExpr Value Env Builtins ImpExpr denote')
open _root_.Hax.Ascent (FnCorres HaxEnc enc bindParams callsOK denote'_mono)

/-- **A function correspondence holds under a larger table.** Let `bi'` return the value
    `bi` returns wherever `bi` returns one on a name accepted by `ok`, and let every call of
    `e` be to such a name. A correspondence of `e` under `bi` is one under `bi'`. -/
theorem fnCorres_of_tableLE {bi bi' : Builtins} {ok : String → Bool}
    (hsub : ∀ g, ok g = true → ∀ args r, bi g args = some r → bi' g args = some r)
    {e : ImpExpr} (he : callsOK ok e = true) {A β : Type} [HaxEnc β] {entry : A → Env}
    {G : A → Prop} {f : A → β} (h : FnCorres bi e entry G f) : FnCorres bi' e entry G f := by
  intro a hG
  obtain ⟨f₀, hr⟩ := h a hG
  refine ⟨f₀, fun fuel hf => ?_⟩
  have h1 : denote' bi fuel e (entry a) = (.val (enc (f a)), (denote' bi fuel e (entry a)).2) :=
    Prod.ext (hr fuel hf) rfl
  rw [denote'_mono hsub he fuel (entry a) _ _ h1]

/-- **The table of linked functions includes a table on the accepted names.** Let each linked
    function of `ls` return the value `bi` returns at its name, and let `base` return the
    value `bi` returns at every name accepted by `ok` that no linked function has. Then
    `linkBi ls base` returns the value `bi` returns at every name accepted by `ok`. -/
theorem linkBi_tableLE {bi base : Builtins} {ok : String → Bool} {ls : List LinkedFn}
    (hl : ∀ l ∈ ls, ∀ args r, bi l.name args = some r → l.sem args = some r)
    (hbase : ∀ g, ok g = true → (∀ l ∈ ls, l.name ≠ g) →
      ∀ args r, bi g args = some r → base g args = some r) :
    ∀ g, ok g = true → ∀ args r, bi g args = some r → linkBi ls base g args = some r := by
  intro g hg args r hb
  cases hf : ls.find? (·.name == g) with
  | none =>
      rw [CatCrypt.Crypto.Hax.linkBi_of_find_none ls base hf]
      grind [List.find?_eq_none]
  | some l =>
      rw [CatCrypt.Crypto.Hax.linkBi_of_find_some ls base hf]
      grind [List.mem_of_find?_eq_some]

/-- **The weld of a Deps table to linked kernels.** Let every call of `e` be to a name
    accepted by `ok`, let each linked function of `ls` return the value `bi` returns at its
    name, and let `hax64WExit` return the value `bi` returns at every other accepted name. A
    correspondence of `e` under `bi` is a correspondence under `linkBi ls hax64WExit`. -/
theorem fnCorres_linked_of_deps {bi : Builtins} {ok : String → Bool} {ls : List LinkedFn}
    (hl : ∀ l ∈ ls, ∀ args r, bi l.name args = some r → l.sem args = some r)
    (hbase : ∀ g, ok g = true → (∀ l ∈ ls, l.name ≠ g) →
      ∀ args r, bi g args = some r → hax64WExit g args = some r)
    {e : ImpExpr} (he : callsOK ok e = true) {A β : Type} [HaxEnc β] {entry : A → Env}
    {G : A → Prop} {f : A → β} (h : FnCorres bi e entry G f) :
    FnCorres (linkBi ls hax64WExit) e entry G f :=
  fnCorres_of_tableLE (linkBi_tableLE hl hbase) he h

/-- **The weld under agreement**: the statement of `fnCorres_linked_of_deps` when each linked
    function agrees with `bi` at its name and `hax64WExit` agrees with `bi` at every other
    accepted name. -/
theorem fnCorres_linked_of_deps_eq {bi : Builtins} {ok : String → Bool} {ls : List LinkedFn}
    (hl : ∀ l ∈ ls, ∀ args, l.sem args = bi l.name args)
    (hbase : ∀ g, ok g = true → (∀ l ∈ ls, l.name ≠ g) → hax64WExit g = bi g)
    {e : ImpExpr} (he : callsOK ok e = true) {A β : Type} [HaxEnc β] {entry : A → Env}
    {G : A → Prop} {f : A → β} (h : FnCorres bi e entry G f) :
    FnCorres (linkBi ls hax64WExit) e entry G f :=
  fnCorres_linked_of_deps (fun l hm args r hb => by rw [hl l hm args]; exact hb)
    (fun g hg hn args r hb => by rw [hbase g hg hn]; exact hb) he h

/-- **The ascent square at the module of an entry and linked functions, from a Deps table.**
    Under the hypotheses of `fnCorres_linked_of_deps` on the erased entry `te.erase`, a
    correspondence under `bi` is the square with the source semantics of the module
    `⟨te, [], 0, ls⟩` on top and the graph of `f` at the bottom (`ascent_sq_linked`). -/
theorem ascent_sq_deps {A β : Type} [HaxEnc β] [HaxEnc.Plain β] (te : TExpr)
    (ls : List LinkedFn) (σ : AbiLayout) (fuelC : Nat) (hsp : spineLamFree te.erase = true)
    (bi : Builtins) (ok : String → Bool)
    (hl : ∀ l ∈ ls, ∀ args r, bi l.name args = some r → l.sem args = some r)
    (hbase : ∀ g, ok g = true → (∀ l ∈ ls, l.name ≠ g) →
      ∀ args r, bi g args = some r → hax64WExit g args = some r)
    (he : callsOK ok te.erase = true)
    (ps : A → List (String × Value)) (G : A → Prop) (f : A → β)
    (hf : FnCorres bi te.erase (fun a => bindParams (ps a)) G f)
    (hnd : σ.envNames.Nodup) (hn : narrowOk ⟨te, [], 0, ls⟩ σ = false) :
    LSq (keepEntry (haxRuns σ ⟨te, [], 0, ls⟩))
      (fun sa a => G a ∧ σ.canonEnv sa = bindParams (ps a))
      (fun o b => o.2 = enc b) (fun a b => b = f a) :=
  ascent_sq_linked ⟨te, [], 0, ls⟩ σ fuelC hsp ps G f
    (by rw [table_entryLinked]; exact fnCorres_linked_of_deps hl hbase he hf) hnd hn

/-- **Compiled bytes compute the function of a correspondence under a Deps table, with
    linked kernels.** Let the linked functions `ls` have distinct names and each be a linked
    kernel, let `compileA` return `(P, bytes)` on the module `⟨te, [], 0, ls⟩`, and let the
    entry correspond to `f` under `bi`, where each linked function returns the value `bi`
    returns at its name and `hax64WExit` the value `bi` returns at every other name the entry
    calls. From every entry state `sa` satisfying `σ.Regions` whose canonical environment is
    `bindParams (ps a)` for an argument `a` in the guard, the bytes decode to a program that
    halts, at the address machine or through its calls, in a state from which `σ` reads back
    the encoding of `f a`. Pasting of `bytes_of_spec_linked` and `ascent_sq_deps`. -/
theorem leanFront_correct_deps {A β : Type} [HaxEnc β] [HaxEnc.Plain β] (te : TExpr)
    (ls : List LinkedFn) (σ : AbiLayout) (fname : String) (P : Lprog)
    (bytes : List (BitVec 8)) (hc : compileA ⟨te, [], 0, ls⟩ σ fname = some (P, bytes))
    (hsp : spineLamFree te.erase = true) (bi : Builtins) (ok : String → Bool)
    (hl : ∀ l ∈ ls, ∀ args r, bi l.name args = some r → l.sem args = some r)
    (hbase : ∀ g, ok g = true → (∀ l ∈ ls, l.name ≠ g) →
      ∀ args r, bi g args = some r → hax64WExit g args = some r)
    (he : callsOK ok te.erase = true)
    (ps : A → List (String × Value)) (G : A → Prop) (f : A → β)
    (hf : FnCorres bi te.erase (fun a => bindParams (ps a)) G f)
    (hndL : (ls.map (·.name)).Nodup) (hk : ∀ l ∈ ls, LinkedKernel l)
    (hnd : σ.envNames.Nodup) (sa : AState) (hsep : σ.Regions sa) (a : A) (hG : G a)
    (hcanon : σ.canonEnv sa = bindParams (ps a))
    (hn : narrowOk ⟨te, [], 0, ls⟩ σ = false := by rfl) :
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' (enc (f a)))
        ∨ ∃ sa', HaltsC aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' (enc (f a))) := by
  have h := bytes_of_spec_linked ⟨te, [], 0, ls⟩ σ hndL hk hc
    (ascent_sq_deps te ls σ 0 hsp bi ok hl hbase he ps G f hf hnd hn)
  obtain ⟨⟨s₀, sa'⟩, ⟨h₀, prog, hd, hh⟩, ⟨s₁, x⟩, ⟨h₁, hR, -⟩, hx⟩ :=
    h sa a (f a) ⟨sa, ⟨rfl, hsep⟩, hG, hcanon⟩ rfl
  dsimp only at h₀ h₁ hR hx hh
  subst h₀ h₁ hx
  rcases hh with hh | hh
  · exact ⟨prog, hd, .inl ⟨sa', hh, hR⟩⟩
  · exact ⟨prog, hd, .inr ⟨sa', hh, hR⟩⟩

end CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontDepsWeld
