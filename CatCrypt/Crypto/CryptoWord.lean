/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.CryptoWord

/-! Re-export of `CatCryptCore.Crypto.CryptoWord` from the CatCrypt-core package,
so existing `import CatCrypt.Crypto.CryptoWord` lines resolve to the upstream library.
Declarations and namespaces (`CatCrypt.*`) are provided by the upstream module. -/

@[expose] public section

deprecated_module (since := "2026-12-10")
