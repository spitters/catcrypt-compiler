/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.AdxChainFuse
public import CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW

/-!
# The flag-reading carry add is a direct instruction

The link `ADCX:64 D, [D, S]` of a carry chain held in the machine carry flag is printed
`adcx S, D`. Its byte piece `adcxFPieces` and the carry-flag agreement `CfAt` of the address
machine and the x86 machine are defined in `DecodePrintedAddrW`.

## Main results

* `adcxF_allDirect`: the machine instruction of the flag-reading link is direct.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.CarryFlagAgree

open CatCrypt.Crypto.SecureCompilation.X86Backend.AdxChainFuse (adcx_isDirect)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (adcxFPieces)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MachineConstantTime (IsDirect)

/-- The machine instruction of the flag-reading link is a direct instruction. -/
theorem adcxF_allDirect (D S : String) :
    ∀ j ∈ (adcxFPieces D S).map Prod.snd, IsDirect j := by
  simpa [adcxFPieces] using adcx_isDirect _ _

end CatCrypt.Crypto.SecureCompilation.X86Backend.CarryFlagAgree
