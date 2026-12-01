/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseCSFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseCSFront

@[expose] public section

set_option autoImplicit false

/-!
# The basecase product on the `addmul_1` position, exported without the `ADC` rewrite

`MpnMulBasecaseCSFront.bcProgC` is GMP's row schedule as one front program: an outer runtime
loop over the rows of `vp` and an inner runtime loop of `un + 1` positions, each position the
one-limb `addmul_1` trip of `MpnAddmulUnrollFront` (chain A `s1 := lo + cy`, chain B
`s2 := s1 + rp[jd + t]`, carry limb `hi + kA + kB`), with the carry limb in the scratch cell
`rp[un + vn]` and a masked flush trip, compiled through the carry-selecting nested route
(`FrontRoutePlan.compileNested .carrySelect`).

Run 1 exported it with `MpnAddSubUnrollFront.adcOfFused`, because the byte encoder encoded the
fused carry-in sentinel of `AdxChainFuse.fuseAdxChain` as `bt $0, %rax`. Since VeriHax's batch
B2a the encoder emits no `bt` there, so this module exports the program with the `mulx` fusion
and the chain fusion only.

## Main results

* `amRowsLprog`: the export of `bcProgC` under the symbol `mpn_mul_basecase_am`, with
  `FuseMulHi.fuseMulHiLprog` and `AdxChainFuse.fuseAdxChain`, without `adcOfFused`.
* `amRowsObj`: its object bytes; the encoder accepts it (`#guard`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmFront

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit

/-- The symbol of the exported basecase. -/
def amRowsName : String := "mpn_mul_basecase_am"

/-- The export of `MpnMulBasecaseCSFront.bcProgC` (the five-argument ABI of
    `bcRtLprogOpt`) with the `mulx` fusion and the chain fusion, without the `ADC` rewrite. -/
def amRowsLprog : Option Lprog :=
  MpnMulBasecaseCSFront.bcProgC.map (fun c => AdxChainFuse.fuseAdxChain
    (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbi c amRowsName (argName 0) [argName 1, argName 2]
        (fun _ => none) (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"]
        [64, 64, 64, 64, 64])
      (saveRdx := true)))

/-- The object bytes of `amRowsLprog`. -/
def amRowsObj : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes amRowsLprog

-- The encoder accepts the export.
#guard amRowsObj.isSome

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmFront
