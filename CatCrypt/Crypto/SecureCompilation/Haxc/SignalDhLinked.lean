/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LeanFront
public import CatCryptCore.Crypto.Signal.DoubleRatchet.Extraction.Doubleratchet_haxpipe

/-!
# The double-ratchet entry `dh` with the X25519 function linked

The entry `dh` of the haxpipeT extraction of the double ratchet (`Doubleratchet.dh`) is the call
`x25519 sk pk` of the method of `DoubleRatchetDeps`. This module gives the System V layout of
that call and the decoding of integer arrays; the module `SignalDhKernel` states the byte
theorem of `dh` at a linked X25519 kernel, and `SignalDhX25519` instantiates it at the byte
kernel `X25519Linked.x25519Kernel`.

## Main definitions

* `intsOf`: the integer array a source array of integers encodes.
* `x25519Abi`: the layout of `x25519` and of the entry `dh`: the scalar `sk` at `%rdi`, the
  point `pk` at `%rsi`, the result written over the `32` words at `%rdi`.

## Main results

* `intsOf_enc`: `intsOf` reads back the encoding of an integer array.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhLinked

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect (NfTy)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn linkBi hax64WExit)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value Builtins)
open _root_.Hax.Ascent (FnCorres enc bindParams AllP)
open Doubleratchet (DoubleRatchetDeps)

/-- The integer array a source array of integers encodes; `none` on every other value. -/
def intsOf : Value → Option (Array Int)
  | .array vs => (vs.mapM fun (w : Value) => match w with
      | Value.int n => some n
      | _ => none).map List.toArray
  | _ => none

/-- `intsOf` reads back the encoding of an integer array. -/
theorem intsOf_enc (a : Array Int) : intsOf (enc a) = some a := by
  obtain ⟨l⟩ := a
  simp only [intsOf, enc]
  induction l <;> simp_all

/-- **The layout of `x25519` and of `dh`**: the scalar `sk` at `%rdi` and the point `pk` at
    `%rsi`, each `32` words, the result written over the `32` words at `%rdi`, and the stack
    words from `-4096` to `8`, which cover the frame of the calling body and the return word
    of the call. -/
def x25519Abi : AbiLayout :=
  { args := [⟨"sk", "%rdi", .words 32⟩, ⟨"pk", "%rsi", .words 32⟩], consts := [],
    result := .words "%rdi" 32, bounds := [], frameLo := -4096, frameHi := 8 }

end CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhLinked
