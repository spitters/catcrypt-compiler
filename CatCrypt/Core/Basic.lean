/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Core.Basic

/-! Re-export of `CatCryptCore.Core.Basic` from the CatCrypt-core package,
so existing `import CatCrypt.Core.Basic` lines resolve to the upstream library.
Declarations and namespaces (`CatCrypt.*`) are provided by the upstream module. -/

@[expose] public section

deprecated_module (since := "2026-12-10")
