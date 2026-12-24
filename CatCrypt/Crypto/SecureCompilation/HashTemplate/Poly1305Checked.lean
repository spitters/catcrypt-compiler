/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305LoopBytes
public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305LoopBytes

/-!
# The checks of the Poly1305 kernel and of its block loop hold

The theorems of `Poly1305Linked` and `Poly1305LoopBytes` take two closed Booleans as hypotheses:
the back half accepts the block step, and `compileA` accepts the block loop with room for `B`
blocks. Both are evaluated here by compiled code, the second at `B = 1100`, the 17600 bytes of one
TLS record with the padding and the length block of the AEAD of RFC 8439, section 2.8.

## Main results

* `polyKCICheck_true`: the block step is accepted, so `Poly1305Linked.polyKernel` is a linked kernel.
* `polyLoopCheck_tls`: the block loop is accepted at 1100 blocks, so
  `Poly1305Loop.polyLoop_correct` and `Poly1305Loop.polyLoop_ct` hold there with no hypothesis on
  the compiler.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Checked

open CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked (polyKCICheck)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Loop (polyLoopCheck)

/-- The back half accepts the Poly1305 block step. -/
theorem polyKCICheck_true : polyKCICheck = true := by
  native_decide

/-- `compileA` accepts the block loop with room for 1100 blocks. -/
theorem polyLoopCheck_tls : polyLoopCheck 1100 polyKCICheck_true = true := by
  native_decide

end CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Checked
