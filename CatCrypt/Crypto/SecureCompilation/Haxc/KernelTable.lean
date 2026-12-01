/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkTable
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedAbi
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaChaLinked
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128Linked

/-!
# The table of the proved hash and symmetric kernels

The table of linkable kernels (`LinkTable.Table`) of the executable `haxc-linked`: the
template kernels at the System V calling convention, each with its theorem `*_linked`:

| name | linked function | theorem |
|---|---|---|
| `sha512_compress` | `Sha2Linked.sha512KernelAbi` | `Sha2Linked.sha512KernelAbi_linked` |
| `blake2b_compress` | `Blake2Linked.blake2bKernelAbi` | `Blake2Linked.blake2bKernelAbi_linked` |
| `keccak_f` | `KeccakLinked.keccakFKernelAbi` | `KeccakLinked.keccakFKernelAbi_linked` |
| `blake2s_compress` | `Blake2sLinked.blake2sKernelAbi` | `Blake2sLinked.blake2sKernelAbi_linked` |
| `chacha20_block` | `ChaChaLinked.chachaKernelAbi` | `ChaChaLinked.chachaKernelAbi_linked` |
| `gf128_mul` | `Gf128Linked.gf128KernelAbi` | `Gf128Linked.gf128KernelAbi_linked` |

## Main definitions

* `kernelTable`: the table of these six kernels.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.KernelTable

open CatCrypt.Crypto.SecureCompilation.HashTemplate
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkTable (Entry Table)

/-- **The table of the proved hash and symmetric kernels** at the System V calling
    convention. -/
def kernelTable : Table where
  entries :=
    [⟨Sha2Linked.sha512KernelAbi, Sha2Linked.sha512KernelAbi_linked⟩,
     ⟨Blake2Linked.blake2bKernelAbi, Blake2Linked.blake2bKernelAbi_linked⟩,
     ⟨KeccakLinked.keccakFKernelAbi, KeccakLinked.keccakFKernelAbi_linked⟩,
     ⟨Blake2sLinked.blake2sKernelAbi, Blake2sLinked.blake2sKernelAbi_linked⟩,
     ⟨ChaChaLinked.chachaKernelAbi, ChaChaLinked.chachaKernelAbi_linked⟩,
     ⟨Gf128Linked.gf128KernelAbi, Gf128Linked.gf128KernelAbi_linked⟩]
  nodup := by decide

end CatCrypt.Crypto.SecureCompilation.Haxc.KernelTable
