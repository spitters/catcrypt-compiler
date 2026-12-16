/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhKernel
public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked
public import CatCryptCore.Crypto.Signal.DoubleRatchet.SurfaceDeps

/-!
# The X25519 byte kernel at the source values of the double ratchet

The source value of a 32-byte key of the double-ratchet extraction is an integer array of `32`
entries in `[0, 256)`. At two such arrays the byte kernel `X25519Linked.x25519Kernel` returns
the encoding of the method `x25519` of the instance `DrSpec`, the RFC 7748 function
`Spec.x25519_spec` at the decoded keys. The kernel takes the scalar as its first argument and
the u-coordinate as its second, the order of the call `x25519 sk pk` of the entry `dh`, so the
compiled bytes of `dh` with the kernel linked compute `Doubleratchet.dh` at `DrSpec`.

## Main definitions

* `KeyBytes`: an integer array of `32` entries in `[0, 256)`.
* `dhModK`: the module of the entry `dh` with the byte kernel as its linked function.

## Main results

* `dec_enc_keyBytes`: a key array decodes as `32` words below `256` whose bytes are
  `decodeKey` of the array.
* `arrVal_bytesArr`: the source value of the words of 32 bytes is the encoding of
  `vecToArrayInt` of the bytes.
* `x25519KRef_enc`: the reference function of the kernel at two key arrays.
* `x25519Kernel_sem`: the meaning of the kernel at the scalar `sk` and the u-coordinate `pk`
  is the encoding of `DoubleRatchetDeps.x25519 (Self := DrSpec) sk pk`.
* `dh_correct_spec`: the compiled bytes of `dh` with the kernel linked compute
  `Doubleratchet.dh (D := DrSpec)`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhX25519

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhKernel (kernel_sem_of_ref dh_correct_of_kernel)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts HaltsC)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open _root_.Hax.Ascent (bindParams)
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519BytesSpec (bytesArr)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (stackGet)
open CatCrypt.Crypto.KeyAgreement.X25519 (Spec.x25519_spec Spec.X25519Word)
open CatCrypt.Crypto.Hax (HaxModule)
open CatCrypt.Crypto.Hax.ImpToNF (dec dec_arr_word)
open CatCrypt.Hax.ReprBridge (vecToArrayInt)
open CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps (DrSpec decodeKey)
open _root_.Hax (Value)
open _root_.Hax.Ascent (enc)
open Doubleratchet (DoubleRatchetDeps)

/-- A 32-byte key as a source array: `32` integer entries, each in `[0, 256)`. -/
def KeyBytes (a : Array Int) : Prop :=
  a.size = 32 ∧ ∀ x ∈ a, 0 ≤ x ∧ x < 256

/-- **The module of `dh` at the byte kernel**: the entry `Doubleratchet.dh`, no callee, and
    the linked function `x25519KernelAbi hck`, the byte kernel at the System V convention. -/
noncomputable def dhModK (hck : x25519KCICheck = true) : HaxModule :=
  ⟨Doubleratchet.dh_texpr, [], 0, [x25519KernelAbi hck]⟩

/-- **A key array decodes as 32 bytes**: the source value of a key array decodes as `32`
    words below `256` whose low bytes are `decodeKey` of the array. -/
theorem dec_enc_keyBytes (a : Array Int) (h : KeyBytes a) :
    ∃ W, dec (.arr 32 (.word 64)) (enc a) = some W ∧ (∀ i, (W i).toNat < 256) ∧
      wordsBytes W = decodeKey a := by
  obtain ⟨hs, hr⟩ := h
  have henc : enc a = Value.array (a.toList.map Value.int) := rfl
  obtain ⟨W, hd, he⟩ := dec_arr_word (n := 32) (a.toList.map Value.int)
    (by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      obtain ⟨h0, h1⟩ := hr x (Array.mem_toList_iff.mp hx)
      exact ⟨x.toNat, by grind, by omega⟩)
    (by simp [hs])
  have hW : ∀ i : Fin 32, a[i.1]? = some ((W i).toNat : Int) := by
    intro i
    have hl : a.toList.map Value.int = List.ofFn fun j : Fin 32 => Value.int ((W j).toNat : Int) :=
      Value.array.inj he
    have h2 := congrArg (·[i.1]?) hl
    simp only [List.getElem?_map, List.getElem?_ofFn, Array.getElem?_toList] at h2
    rcases h3 : a[i.1]? with _ | x <;> simp_all
  refine ⟨W, henc ▸ hd, ?_, ?_⟩
  · intro i
    have hm : ((W i).toNat : Int) ∈ a := by grind
    have := (hr _ hm).2
    omega
  · ext i hi
    have h1 := hW ⟨i, hi⟩
    simp [wordsBytes, CatCrypt.Crypto.Signal.DoubleRatchet.SurfaceDeps.decodeVec,
      Array.getD_eq_getD_getElem?, h1]

/-- **The source value of the words of 32 bytes** is the encoding of `vecToArrayInt` of the
    bytes. -/
theorem arrVal_bytesArr (v : Spec.X25519Word) : arrVal (bytesArr v) = enc (vecToArrayInt v) := by
  change Value.array _ = Value.array ((vecToArrayInt v).toList.map Value.int)
  congr 1
  apply List.ext_getElem (by simp [vecToArrayInt])
  intro j h1 h2
  simp [stackGet, bytesArr, vecToArrayInt]
  grind

/-- **The reference function of the byte kernel at two key arrays**: at the u-coordinate `pk`
    and the scalar `sk`, the words of `Spec.x25519_spec` at the decoded keys. -/
theorem x25519KRef_enc (sk pk : Array Int) (hs : KeyBytes sk) (hp : KeyBytes pk) :
    x25519KRef [enc sk, enc pk]
      = some (bytesArr (Spec.x25519_spec (decodeKey sk) (decodeKey pk))) := by
  obtain ⟨P, hP, hP256, hPb⟩ := dec_enc_keyBytes pk hp
  obtain ⟨S, hS, hS256, hSb⟩ := dec_enc_keyBytes sk hs
  dsimp only [x25519KRef]
  rw [hS, Option.bind_some, hP, Option.bind_some, hPb, hSb]
  grind

/-- **The meaning of the byte kernel at two key arrays**: at the scalar `sk` and the
    u-coordinate `pk`, the encoding of the method `x25519` of `DrSpec` at `sk` and `pk`. -/
theorem x25519Kernel_sem (hck : x25519KCICheck = true) :
    ∀ sk pk, KeyBytes sk ∧ KeyBytes pk →
      (x25519KernelAbi hck).sem [enc sk, enc pk]
        = some (enc (DoubleRatchetDeps.x25519 (Self := DrSpec) sk pk)) :=
  kernel_sem_of_ref (x25519KData x25519KFrame (x25519KFrame_fit hck) (x25519KLevel_of_check hck))
    (x25519K_check hck) (fun s p => DoubleRatchetDeps.x25519 (Self := DrSpec) s p)
    (fun s p => KeyBytes s ∧ KeyBytes p)
    (fun s p h => ⟨_, x25519KRef_enc s p h.1 h.2, arrVal_bytesArr _⟩)

/-- **The compiled bytes of `dh` at the X25519 byte kernel compute `Doubleratchet.dh` at
    `DrSpec`**: where `compileA` compiles the module `dhModK hck` to `bytes` under a layout
    `σ` whose canonical environment at `sa` binds two key arrays `sk` and `pk`, the decoded
    program halts with the encoding of `Doubleratchet.dh (D := DrSpec) sk pk` as its result.
    The emitter row `x25519` of `linked-kernel-emit` evaluates `hck` outside Lean, because
    the bytes of the kernel come from `frameCompile`. -/
theorem dh_correct_spec (hck : x25519KCICheck = true) (σ : AbiLayout) (P : Lprog)
    (bytes : List (BitVec 8)) (hc : compileA (dhModK hck) σ "dh" = some (P, bytes))
    (hnd : σ.envNames.Nodup) (sa : AState) (hsep : σ.Regions sa) (sk pk : Array Int)
    (hG : KeyBytes sk ∧ KeyBytes pk)
    (hcanon : σ.canonEnv sa = bindParams [("sk", enc sk), ("pk", enc pk)])
    (hn : narrowOk (dhModK hck) σ = false) :
    ∃ prog, decodeLprog bytes = some prog ∧
      ((∃ sa', Halts aMachine prog 0 sa sa'
          ∧ σ.ResultOf sa sa' (enc (Doubleratchet.dh (D := DrSpec) sk pk)))
        ∨ ∃ sa', HaltsC aMachine prog 0 sa sa'
          ∧ σ.ResultOf sa sa' (enc (Doubleratchet.dh (D := DrSpec) sk pk))) :=
  dh_correct_of_kernel DrSpec (x25519KernelAbi hck) rfl (x25519KernelAbi_linked hck)
    (fun s p => KeyBytes s ∧ KeyBytes p) (x25519Kernel_sem hck) σ P bytes hc hnd sa hsep sk pk
    hG hcanon hn

end CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhX25519
