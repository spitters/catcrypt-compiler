/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Bytes
public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbsSolinas
public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.SolinasInstances
public import CatCrypt.Crypto.SecureCompilation.Haxc.AbiLayout
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel

/-!
# The program, layout, store policy and clobber set of the X25519 byte kernel

The program `x25519KProg` of the linked X25519 kernel `X25519Linked.x25519Kernel`: the byte
kernel `X25519Bytes.x25519BytesBody` at the Solinas record of `2 ^ 255 - 19` and the constant
`121665`. With it, the layout `x25519KAbi` at which the frame size of its code is read, and the
store policy and clobber set of its check. The module defines no constant whose value runs the
back half, so an executable that imports it computes no compile at start-up.

## Main definitions

* `x25519KProg`: the byte kernel at the Solinas record of `2 ^ 255 - 19`.
* `x25519KAbi`: the layout of the kernel, the secret-key bytes at `%rdi` and the u-coordinate
  bytes at `%rsi`, the result written over the secret-key bytes.
* `x25519KClob`, `x25519KPol`: the clobber set and the store policy of the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.HashTemplate (redZone)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (StorePol)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs (arrTy)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbsSolinas (lowerOpL)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.SolinasInstances (curve25519)

/-- **The X25519 byte kernel** at the Solinas record of `2 ^ 255 - 19` and the constant
    `121665`: the u-coordinate bytes (the head of the context) and the secret-key bytes in, the
    32 bytes of the result out, written over the secret-key bytes. -/
def x25519KProg : NFProg jasminDialect X25519Bytes.inCtx [arrTy 32] :=
  X25519Bytes.x25519BytesBody (lowerOpL curve25519) (p := 2 ^ 255 - 19)
    (121665 : ZMod (2 ^ 255 - 19))

/-- **The layout of the X25519 byte kernel** at which the frame size of the code is read: the
    secret-key bytes `sk` (32 words) at `%rdi`, the u-coordinate bytes `pk` (32 words) at
    `%rsi`, the result the 32 words at `%rdi`, and the stack words at the displacements from
    `-4096` to `-8`. The context of the kernel is the reversed parameter list. -/
def x25519KAbi : AbiLayout :=
  AbiLayout.mk [⟨"sk", "%rdi", .words 32⟩, ⟨"pk", "%rsi", .words 32⟩] [] (.words "%rdi" 32) []
    (-4096) (-8) [] []

/-- The registers the code of the X25519 byte kernel may change: every general-purpose
    register other than the stack register. -/
def x25519KClob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- **The store policy of the X25519 byte kernel**: the red zone of `redZone` bytes, and the
    out window of the 32 words of the secret-key array at the entry value of `%rdi`. -/
def x25519KPol : StorePol := ⟨redZone, [("%rdi", 0, 256)]⟩

end CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked
