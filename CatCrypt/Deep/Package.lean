/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Deep.Package

/-! Re-export of `CatCryptCore.Deep.Package` from the CatCrypt-core package,
so existing `import CatCrypt.Deep.Package` lines resolve to the upstream library.
Declarations and namespaces (`CatCrypt.*`) are provided by the upstream module. -/

@[expose] public section

deprecated_module (since := "2026-12-10")
