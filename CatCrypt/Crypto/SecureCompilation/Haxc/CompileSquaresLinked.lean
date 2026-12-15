/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquares
public import CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontLinked

/-!
# The compiler square at a module with linked kernels

`compile_sq` is the compiler square at an entry whose program halts at the address machine. A
module `m` whose linked functions are linked kernels with distinct names compiles to bytes
whose program halts either at the address machine (`Halts`) or through its calls of the
linked kernels (`HaltsC`) (`haxc_correct_auto`). The machine row `rowMC bytes` admits both
runs. On a run through the calls the compiler theorem states the stack register and the
memory outside the stack words and the pointer regions, and no run of the structured address
program, so the right side `outEC σ` carries these two frame conjuncts (`FrameC`) in place
of `Frame`.

```
 AState ───────────── rowMC bytes ─────────────▶ AState × AState
   │ regId σ        compileLinked_sq               │ outEC σ
 AState ──────── keepEntry (haxRuns σ m) ──────▶ AState × Value
   │ canonEnv = bindParams (ps a)  ascent_sq_linked │ o.2 = enc b
   A ──────────────── b = f a ───────────────────▶ β
```

## Main definitions

* `rowMC bytes`: the machine level, a halting run of the decoded bytes at the address machine
  or through the calls of linked kernels.
* `FrameC σ`, `outMC σ`, `outEC σ`: the stack and memory frame, and the right side of the
  linked compiler square.

## Main results

* `rowM_le_rowMC`, `outE_le_outEC`: the machine row and the right side of `compile_sq` are
  included in those of the linked square.
* `compileLinked_sq`: the compiler square at a module with linked kernels.
* `bytes_of_spec_linked`: a specification square pastes below `compileLinked_sq`.
* `ascent_sq_linked`: an ascent result under the table of a module as a square below the
  source semantics of the module.
* `leanFront_correct_linked'`: the statement of `leanFront_correct_linked`, by
  `bytes_of_spec_linked` at `ascent_sq_linked`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Refinement CatCrypt.Refinement.RelLaxSq

namespace CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquares

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsC)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open CatCrypt.Crypto.Hax (hax64WExit spineLamFree HaxModule)
open _root_.Hax (Value)
open _root_.Hax.Ascent (FnCorres HaxEnc enc bindParams)

/-! ## The machine row and the right side -/

/-- Machine level with linked kernels: the decoded bytes halt from `sa`, at the address
    machine or through the calls; the output keeps the entry state. -/
def rowMC (bytes : List (BitVec 8)) : AState → AState × AState → Prop :=
  fun sa o => o.1 = sa ∧ ∃ prog, decodeLprog bytes = some prog ∧
    (Halts aMachine prog 0 sa o.2 ∨ HaltsC aMachine prog 0 sa o.2)

/-- The frame conjuncts of the compiler theorem at a module with linked kernels: the stack
    register, and the memory outside the stack words and the pointer regions of `σ`. -/
def FrameC (σ : AbiLayout) (sa sa' : AState) : Prop :=
  sa'.regs "%rsp" = sa.regs "%rsp"
  ∧ ∀ x, SepLogic.X86.Loc.mem x
      ∉ wordsLocs (frameWords (sa.regs "%rsp") σ.frameLo σ.frameHi) →
    (∀ p ∈ σ.regions, SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
    sa'.mem x = sa.mem x

/-- The value side of the linked compiler square: `σ` reads the value back, with `FrameC`. -/
def outMC (σ : AbiLayout) : AState × AState → Value → Prop :=
  fun o v => σ.ResultOf o.1 o.2 v ∧ FrameC σ o.1 o.2

/-- The right side of the linked compiler square: the same entry state, and `outMC σ`. -/
def outEC (σ : AbiLayout) : AState × AState → AState × Value → Prop :=
  fun o o' => o.1 = o'.1 ∧ outMC σ o o'.2

/-- The machine row of `compile_sq` is included in the linked machine row. -/
theorem rowM_le_rowMC (bytes : List (BitVec 8)) (sa : AState) (o : AState × AState)
    (h : rowM bytes sa o) : rowMC bytes sa o := by
  obtain ⟨h1, prog, hd, hh⟩ := h
  exact ⟨h1, prog, hd, .inl hh⟩

/-- The right side of `compile_sq` is included in that of the linked square. -/
theorem outE_le_outEC (σ : AbiLayout) (o : AState × AState) (o' : AState × Value)
    (h : outE σ o o') : outEC σ o o' := by
  obtain ⟨h1, hR, hsp, hkeep, -⟩ := h
  exact ⟨h1, hR, hsp, hkeep⟩

/-! ## The linked compiler square -/

/-- **The compiler square at a module with linked kernels.** Let the linked functions of `m`
    have distinct names (`hndL`) and each be a linked kernel (`hk`). The decoded bytes of
    `compileA m σ fname` on top, the source semantics of `m` with the entry state kept at the
    bottom: every source run is matched by a halting run of the bytes, at the address machine
    or through the calls, from whose final state `σ` reads back the value, with `FrameC`.
    Library: `haxc_correct_auto`. -/
theorem compileLinked_sq (m : HaxModule) (σ : AbiLayout) (hndL : (m.linked.map (·.name)).Nodup)
    (hk : ∀ l ∈ m.linked, LinkedKernel l) {fname : String} {P : Lprog}
    {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes)) :
    LSq (rowMC bytes) (regId σ) (outEC σ) (keepEntry (haxRuns σ m)) := by
  rintro _ _ ⟨sa, v⟩ ⟨rfl, hsep⟩ ⟨rfl, hrun⟩
  obtain ⟨prog, hd, h⟩ := haxc_correct_auto m σ fname P bytes hc sa hsep v hrun hndL hk
  rcases h with ⟨sa', hh, hR, hsp, hkeep, -⟩
    | ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨sa', hh, hR, hsp, hkeep⟩, -⟩
  · exact ⟨(sa, sa'), ⟨rfl, prog, hd, .inl hh⟩, rfl, hR, hsp, hkeep⟩
  · exact ⟨(sa, sa'), ⟨rfl, prog, hd, .inr hh⟩, rfl, hR, hsp, hkeep⟩

/-- **Compiled bytes compute a specification, with linked kernels.** A specification square
    below the source semantics of `m`, with the entry state kept, pastes with the linked
    compiler square. -/
theorem bytes_of_spec_linked (m : HaxModule) (σ : AbiLayout)
    (hndL : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    {fname : String} {P : Lprog} {bytes : List (BitVec 8)}
    (hc : compileA m σ fname = some (P, bytes)) {A B : Type} {fS : AState → A → Prop}
    {gS : AState × Value → B → Prop} {spec : A → B → Prop}
    (hS : LSq (keepEntry (haxRuns σ m)) fS gS spec) :
    LSq (rowMC bytes) (Relation.Comp (regId σ) fS) (Relation.Comp (outEC σ) gS) spec :=
  (compileLinked_sq m σ hndL hk hc).vcomp hS

/-- **Ascent square at a module.** A function correspondence of the entry of `m` under the
    table `m.table hax64WExit fuelC` is the square with the source semantics of `m` on top and
    the graph of `f` at the bottom, from entry states whose canonical environment is
    `bindParams (ps a)`. Library: `haxRuns_of_fnCorres_leanFrontLinked`. -/
theorem ascent_sq_linked {A β : Type} [HaxEnc β] [HaxEnc.Plain β] (m : HaxModule)
    (σ : AbiLayout) (fuelC : Nat) (hsp : spineLamFree m.entry.erase = true)
    (ps : A → List (String × Value)) (G : A → Prop) (f : A → β)
    (hf : FnCorres (m.table hax64WExit fuelC) m.entry.erase (fun a => bindParams (ps a)) G f)
    (hnd : σ.envNames.Nodup) (hn : narrowOk m σ = false) :
    LSq (keepEntry (haxRuns σ m)) (fun sa a => G a ∧ σ.canonEnv sa = bindParams (ps a))
      (fun o b => o.2 = enc b) (fun a b => b = f a) := by
  rintro sa a _ ⟨hG, hcanon⟩ rfl
  exact ⟨(sa, _), ⟨rfl, haxRuns_of_fnCorres_leanFrontLinked m σ fuelC hsp ps G f hf hnd sa a hG
    hcanon hn⟩, rfl⟩

/-- **Compiled bytes compute the function of an ascent result, with linked kernels, as a
    pasting.** The statement of `leanFront_correct_linked`, by `bytes_of_spec_linked` at
    `ascent_sq_linked`. -/
theorem leanFront_correct_linked' {A β : Type} [HaxEnc β] [HaxEnc.Plain β] (m : HaxModule)
    (σ : AbiLayout) (fname : String) (P : Lprog) (bytes : List (BitVec 8))
    (hc : compileA m σ fname = some (P, bytes)) (fuelC : Nat)
    (hsp : spineLamFree m.entry.erase = true)
    (ps : A → List (String × Value)) (G : A → Prop) (f : A → β)
    (hf : FnCorres (m.table hax64WExit fuelC) m.entry.erase (fun a => bindParams (ps a)) G f)
    (hndL : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (hnd : σ.envNames.Nodup) (sa : AState) (hsep : σ.Regions sa) (a : A) (hG : G a)
    (hcanon : σ.canonEnv sa = bindParams (ps a)) (hn : narrowOk m σ = false := by rfl) :
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' (enc (f a)))
        ∨ ∃ sa', HaltsC aMachine prog 0 sa sa' ∧ σ.ResultOf sa sa' (enc (f a))) := by
  have h := bytes_of_spec_linked m σ hndL hk hc
    (ascent_sq_linked m σ fuelC hsp ps G f hf hnd hn)
  obtain ⟨⟨s₀, sa'⟩, ⟨h₀, prog, hd, hh⟩, ⟨s₁, x⟩, ⟨h₁, hR, -⟩, hx⟩ :=
    h sa a (f a) ⟨sa, ⟨rfl, hsep⟩, hG, hcanon⟩ rfl
  dsimp only at h₀ h₁ hR hx hh
  subst h₀ h₁ hx
  rcases hh with hh | hh
  · exact ⟨prog, hd, .inl ⟨sa', hh, hR⟩⟩
  · exact ⟨prog, hd, .inr ⟨sa', hh, hR⟩⟩

end CatCrypt.Crypto.SecureCompilation.Haxc.CompileSquares
