/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaCha
public import CatCrypt.Crypto.SecureCompilation.Haxc.AbiLayout
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel

/-!
# The layout, store policy and clobber set of the ChaCha20 block kernel

The layout `chachaKAbi` of the linked ChaCha20 block `ChaChaLinked.chachaKernel` at which the
frame size of its code is read, at the u64-slot layout: each 32-bit word of the arrays is held
in a 64-bit slot with zero high bits. With it, the store policy and the clobber set of the
check `narrowFrameCheck` of the kernel. The module defines no constant whose value runs the
back half, so an executable that imports it computes no compile at start-up.

## Main definitions

* `chachaKAbi`: the u64-slot layout of the ChaCha20 block.
* `chachaKClob`, `chachaKPol`: the clobber set and the store policy of the kernel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaChaLinked

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee (StorePol)

/-- **The u64-slot layout of the ChaCha20 block** at which the frame size of the code is read:
    the input state `s` (16 slots) at `%rdi`, the output array `o` (16 slots) at `%rsi`, the
    result the 16 slots at `%rsi`, and the stack words at the displacements from `-4096` to
    `-8`. -/
def chachaKAbi : AbiLayout :=
  AbiLayout.mk [⟨"o", "%rsi", .words 16⟩, ⟨"s", "%rdi", .words 16⟩] [] (.words "%rsi" 16) []
    (-4096) (-8) [] []

/-- The registers the code of the ChaCha20 block may change: every general-purpose register
    other than the stack register. -/
def chachaKClob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- **The store policy of the ChaCha20 block**: the red zone of `redZone` bytes, and the out
    window of the 16 slots of the output array at the entry value of `%rsi`. -/
def chachaKPol : StorePol := ⟨redZone, [("%rsi", 0, 128)]⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaChaLinked
