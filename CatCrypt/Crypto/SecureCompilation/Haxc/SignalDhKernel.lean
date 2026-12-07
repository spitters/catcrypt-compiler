/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhLinked
public import CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontLinked

/-!
# The Signal entry `dh` at a linked X25519 kernel

A linked function `l` named `x25519` that is a linked kernel and whose meaning at two encoded
arrays in a guard `G` is the encoding of the method `x25519` of an instance of
`DoubleRatchetDeps` gives the byte theorem of the entry `dh`. The kernel of a region-compiled
program has that meaning when its reference function returns the words of the method.

## Main results

* `linkBi_x25519_of_name`: the table of one linked function named `x25519` answers the call
  with the meaning of the function.
* `dh_fnCorres_kernel`: the literal of `dh` corresponds to `Doubleratchet.dh` under that table.
* `dh_correct_of_kernel`: the compiled bytes of `dh` at a linked X25519 kernel compute
  `Doubleratchet.dh`.
* `kernel_sem_of_ref`: the meaning of a region kernel at two encoded arrays.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhKernel

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhLinked
open CatCrypt.Crypto.SecureCompilation.HashTemplate (ProgKernelData)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsC)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.Hax (hax64WExit spineLamFree HaxModule LinkedFn linkBi)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)
open _root_.Hax.Ascent (FnCorres enc bindParams)
open Doubleratchet (DoubleRatchetDeps)

/-- The table of one linked function named `x25519` answers the call `x25519` with the meaning
    of the function. -/
theorem linkBi_x25519_of_name (l : LinkedFn) (hname : l.name = "x25519") (bi : _root_.Hax.Builtins)
    (vals : List Value) : linkBi [l] bi "x25519" vals = l.sem vals := by
  simp [linkBi, hname]

/-- **The literal of `dh` under the table of a linked function with the meaning of the
    method**: for a guard `G` on the two arrays under which `l` returns the encoding of
    `x25519` of the instance. -/
theorem dh_fnCorres_kernel (D : Type) [Inhabited D] [DoubleRatchetDeps D] (l : LinkedFn)
    (hname : l.name = "x25519") (G : Array Int → Array Int → Prop)
    (hl : ∀ a b, G a b →
      l.sem [enc a, enc b] = some (enc (DoubleRatchetDeps.x25519 (Self := D) a b))) :
    FnCorres (linkBi [l] hax64WExit) Doubleratchet.dh_texpr.erase
      (A := Array Int × Array Int × Unit)
      (fun a => bindParams [("sk", enc a.1), ("pk", enc a.2.1)])
      (fun a => G a.1 a.2.1)
      (fun a => Doubleratchet.dh (D := D) a.1 a.2.1) := by
  rw [show Doubleratchet.dh_texpr.erase = Doubleratchet.dh_impExpr from rfl]
  intro a ha
  refine ⟨3, fun fuel hf => ?_⟩
  have hsk : (bindParams [("sk", enc a.1), ("pk", enc a.2.1)]) "sk" = some (enc a.1) := by
    simp [bindParams, _root_.Hax.Env.extend]
  have hpk : ((bindParams [("sk", enc a.1), ("pk", enc a.2.1)]).extend "sk" (enc a.1)) "pk"
      = some (enc a.2.1) := by
    simp [bindParams, _root_.Hax.Env.extend]
  have hcf : ∀ x : Array Int, (enc x).isControlFlow = false := fun x => rfl
  have e1 := _root_.Hax.Ascent.denote'_var (bi := linkBi [l] hax64WExit) (fuel := fuel) hsk
  have e2 := _root_.Hax.Ascent.denote'_var (bi := linkBi [l] hax64WExit) (fuel := fuel) hpk
  have fsk : (((bindParams [("sk", enc a.1), ("pk", enc a.2.1)]).extend "sk" (enc a.1)).extend
      "pk" (enc a.2.1)) "sk" = some (enc a.1) := by
    simp [_root_.Hax.Env.extend]
  have fpk : (((bindParams [("sk", enc a.1), ("pk", enc a.2.1)]).extend "sk" (enc a.1)).extend
      "pk" (enc a.2.1)) "pk" = some (enc a.2.1) := by
    simp [_root_.Hax.Env.extend]
  have hargs := _root_.Hax.Ascent.denoteArgs'_cons (bi := linkBi [l] hax64WExit) (fuel := fuel)
    (_root_.Hax.Ascent.denote'_var (bi := linkBi [l] hax64WExit) (fuel := fuel) fsk) (hcf _)
    (_root_.Hax.Ascent.denoteArgs'_cons (bi := linkBi [l] hax64WExit) (fuel := fuel)
      (_root_.Hax.Ascent.denote'_var (bi := linkBi [l] hax64WExit) (fuel := fuel) fpk) (hcf _)
      (_root_.Hax.Ascent.denoteArgs'_nil _ _ _))
  have hb : linkBi [l] hax64WExit "x25519" [enc a.1, enc a.2.1]
      = some (enc (DoubleRatchetDeps.x25519 (Self := D) a.1 a.2.1)) := by
    rw [linkBi_x25519_of_name l hname]
    exact hl _ _ ha
  rw [Doubleratchet.dh_impExpr, _root_.Hax.Ascent.denote'_letBind _ _ e1 (hcf _),
    _root_.Hax.Ascent.denote'_letBind _ _ e2 (hcf _),
    _root_.Hax.Ascent.denote'_app (linkBi [l] hax64WExit) fuel hargs hb]
  rfl

/-- **The compiled bytes of `dh` at a linked X25519 kernel** compute `Doubleratchet.dh`: the
    statement of `leanFront_correct_linked` at the module of `dh` with the one linked kernel
    `l`. -/
theorem dh_correct_of_kernel (D : Type) [Inhabited D] [DoubleRatchetDeps D] (l : LinkedFn)
    (hname : l.name = "x25519") (hk : LinkedKernel l) (G : Array Int → Array Int → Prop)
    (hl : ∀ a b, G a b →
      l.sem [enc a, enc b] = some (enc (DoubleRatchetDeps.x25519 (Self := D) a b)))
    (σ : AbiLayout) (P : Lprog) (bytes : List (BitVec 8))
    (hc : compileA ⟨Doubleratchet.dh_texpr, [], 0, [l]⟩ σ "dh" = some (P, bytes))
    (hnd : σ.envNames.Nodup) (sa : AState) (hsep : σ.Regions sa) (sk pk : Array Int)
    (hG : G sk pk) (hcanon : σ.canonEnv sa = bindParams [("sk", enc sk), ("pk", enc pk)])
    (hn : narrowOk ⟨Doubleratchet.dh_texpr, [], 0, [l]⟩ σ = false) :
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa'
          ∧ σ.ResultOf sa sa' (enc (Doubleratchet.dh (D := D) sk pk)))
        ∨ ∃ sa', HaltsC aMachine prog 0 sa sa'
          ∧ σ.ResultOf sa sa' (enc (Doubleratchet.dh (D := D) sk pk))) :=
  leanFront_correct_linked ⟨Doubleratchet.dh_texpr, [], 0, [l]⟩ σ "dh" P bytes hc 0 (by rfl)
    (fun a : Array Int × Array Int × Unit => [("sk", enc a.1), ("pk", enc a.2.1)])
    (fun a => G a.1 a.2.1) (fun a => Doubleratchet.dh (D := D) a.1 a.2.1)
    (by rw [table_entryLinked]; exact dh_fnCorres_kernel D l hname G hl)
    (List.nodup_singleton _) (fun l' hl' => by rw [List.mem_singleton.mp hl']; exact hk)
    hnd sa hsep (sk, pk, ()) hG hcanon hn

/-- **The meaning of a region kernel at two encoded arrays**: where the reference function of
    the data returns words whose source value is the encoding of `f`, the kernel returns the
    encoding of `f`. -/
theorem kernel_sem_of_ref (d : ProgKernelData) (h : d.check = true)
    (f : Array Int → Array Int → Array Int) (G : Array Int → Array Int → Prop)
    (href : ∀ a b, G a b → ∃ r, d.ref [enc a, enc b] = some r ∧ arrVal r = enc (f a b)) :
    ∀ a b, G a b → (d.kernel h).sem [enc a, enc b] = some (enc (f a b)) := by
  intro a b hG
  obtain ⟨r, hr, hv⟩ := href a b hG
  change (d.ref [enc a, enc b]).map arrVal = _
  grind

end CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhKernel
