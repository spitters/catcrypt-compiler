/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.ExtChainCT
public import CatCrypt.Crypto.SecureCompilation.Haxc.ExtChainCT

/-!
# The instruction-selection step and its constant-time certificate

The rule set `IselStep.iselRules`, its soundness `IselStep.iselStep_sound` and the
independence `IselStep.iselRules_indep` are in `Haxc/IselRules.lean`; the constant-time
certificate `IselStep.iselCTStep` of the step is in `Haxc/ExtChainCT.lean`. This module
imports both.
-/
