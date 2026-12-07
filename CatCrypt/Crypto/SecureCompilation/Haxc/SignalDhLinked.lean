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
`x25519 sk pk` of the method of `DoubleRatchetDeps`. This module states its module for
`compileA`, with `x25519` a linked function: the record `x25519Linked f` has the meaning `f` on
two arrays of `32` words, the System V layout `x25519Abi` (the scalar `sk` at `%rdi`, the point
`pk` at `%rsi`, the result written over the `32` words at `%rdi`), and as code the keep block
`lea 0(%rsp), %rsp; lea 0(%rsp), %rsp; ret`, a stub of the linked code at which the region back
half accepts the call. The contract of the record states the meaning; the keep
block does not meet it, so the record is not a `LinkedKernel`.

## Main definitions

* `intsOf`: the integer array a source array of integers encodes.
* `x25519Abi`: the layout of `x25519` and of the entry `dh`.
* `x25519Sem f`: the meaning of the linked function at `f`.
* `x25519Linked f`: the linked function `x25519` with the meaning `f`.
* `dhMod f`: the module of the entry `dh` with `x25519Linked f`.

## Main results

* `intsOf_enc`: `intsOf` reads back the encoding of an integer array.
* `linkBi_x25519`: the leaf of `x25519` in the table `linkBi [x25519Linked f] bi`.
* `dh_fnCorres`: the literal of `dh` corresponds to `Doubleratchet.dh` under the table
  `linkBi [x25519Linked (DoubleRatchetDeps.x25519 (Self := D))] hax64WExit`, for the arguments
  at which the result of `x25519` is `32` words.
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

/-- **The meaning of the linked `x25519` at `f`**: on two integer arrays, the encoding of `f`
    at them when it is `32` words; `none` otherwise. -/
def x25519Sem (f : Array Int → Array Int → Array Int) : List Value → Option Value
  | [a, b] => do
      let x ← intsOf a
      let y ← intsOf b
      let v := enc (f x y)
      if (dec (.arr 32 (.word 64)) v).isSome then some v else none
  | _ => none

/-- **The linked function `x25519` with the meaning `f`**: two parameters and a result of `32`
    words at the layout `x25519Abi`; the contract states that the result read back is the
    meaning at the arguments; the code is the keep block
    `lea 0(%rsp), %rsp; lea 0(%rsp), %rsp; ret` with an empty frame. -/
def x25519Linked (f : Array Int → Array Int → Array Int) : LinkedFn where
  name := "x25519"
  params := [("sk", .arr 32 (.word 64)), ("pk", .arr 32 (.word 64))]
  res := .arr 32 (.word 64)
  sem := x25519Sem f
  sem_res := by
    intro vals v h
    unfold x25519Sem at h
    split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨x, -, y, -, h⟩ := h
      split at h
      · cases h; assumption
      · cases h
    · cases h
  layout := x25519Abi
  pre := fun _ => True
  foot := fun _ _ => False
  post := fun sa sa' => ∀ v, x25519Sem f (x25519Abi.args.map (·.read sa)) = some v →
    x25519Abi.ResultOf sa sa' v
  pub := fun s₁ s₂ => s₁.regs "%rsp" = s₂.regs "%rsp"
  pub_of_regs := fun _ _ h _ => h
  post_sem := fun _ _ v _ h hs => h v hs
  clob := []
  frame := 0
  bytes := [0x48, 0x8D, 0x24, 0x24, 0x48, 0x8D, 0x24, 0x24, 0xC3]

/-- **The module of `dh`**: the entry `Doubleratchet.dh`, no callee, and the linked function
    `x25519Linked f`. -/
def dhMod (f : Array Int → Array Int → Array Int) : HaxModule :=
  { entry := Doubleratchet.dh_texpr, fns := [], depth := 0, linked := [x25519Linked f] }

/-- **The leaf of the linked `x25519`**: at two integer arrays at which `f` is `32` words, the
    table `linkBi [x25519Linked f] bi` answers the call `x25519` with the encoding of `f`. -/
theorem linkBi_x25519 (f : Array Int → Array Int → Array Int) (bi : Builtins)
    (a b : Array Int) (h : AllP (fun r : Array Int => (dec (.arr 32 (.word 64)) (enc r)).isSome)
      #[f a b]) :
    linkBi [x25519Linked f] bi "x25519" [enc a, enc b] = some (enc (f a b)) := by
  have h' : (dec (.arr 32 (.word 64)) (enc (f a b))).isSome = true := h _ (by simp)
  rw [CatCrypt.Crypto.Hax.linkBi_of_find_some _ _ (l := x25519Linked f) rfl]
  change x25519Sem f [enc a, enc b] = _
  rw [x25519Sem, intsOf_enc, intsOf_enc]
  grind

/-- **The literal of `dh` is validated** under the table of the linked `x25519` at the method
    of an instance of `DoubleRatchetDeps`, for the arguments at which the result of `x25519`
    is `32` words. -/
theorem dh_fnCorres (D : Type) [Inhabited D] [DoubleRatchetDeps D] :
    FnCorres (linkBi [x25519Linked (DoubleRatchetDeps.x25519 (Self := D))] hax64WExit)
      Doubleratchet.dh_texpr.erase (A := Array Int × Array Int × Unit)
      (fun a => bindParams [("sk", enc a.1), ("pk", enc a.2.1)])
      (fun a => AllP (fun r : Array Int => (dec (.arr 32 (.word 64)) (enc r)).isSome)
        #[DoubleRatchetDeps.x25519 (Self := D) a.1 a.2.1])
      (fun a => Doubleratchet.dh (D := D) a.1 a.2.1) := by
  rw [show Doubleratchet.dh_texpr.erase = Doubleratchet.dh_impExpr from rfl]
  ascend_reified (Doubleratchet.dh (D := D)) using [linkBi_x25519]
    guard fun a => AllP (fun r : Array Int => (dec (.arr 32 (.word 64)) (enc r)).isSome)
      #[DoubleRatchetDeps.x25519 (Self := D) a.1 a.2.1]

end CatCrypt.Crypto.SecureCompilation.Haxc.SignalDhLinked
