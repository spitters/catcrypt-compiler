/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit
public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront

@[expose] public section

set_option autoImplicit false

/-!
# The basecase product as one front program over the carry-selecting nested route

`MpnMulBasecaseFrontEmit.bcProgOpt` compiles GMP's row schedule (an outer runtime loop over the
rows of `vp`, an inner runtime loop of `un + 1` `addmul_1` positions with a masked flush trip,
the carry limb in the scratch cell `rp[un + vn]`) through the plain nested route. This module
compiles the same two bodies through the carry-selecting nested route
(`FrontRoutePlan.compileNested .carrySelect`), whose `ltu` windows render as `adcx` chains, and
exports it as `bcRtLprogOpt` does, followed by `AdxChainFuse.fuseAdxChain` and
`MpnAddSubUnrollFront.adcOfFused` (the `ADC` rewrite of the fused carry-ins, see
`MpnAddSubUnrollFront`).

This is the front half of a one-program basecase. The export of this module has no machine-level
proof; `MpnMulAmBytesCorrect.mpn_mul_basecase_am_correct` proves the product for the object of
the export of `bcProgC` without `adcOfFused` (`MpnMulAmFront`). Measured on the export of this
module: 0 mismatches against GMP; 1.9–2.3× the time of the row driver over the one-limb
`addmul_1` kernel at every size from 4 to 2048 limbs (about 8× GMP `mpn_mul_basecase`; the plain
route is about 10.7×).

## Main results

* `bcProgC`: the carry-selecting nested program; the front accepts both bodies (`#guard`).
* `bcLprogC`, `bcObjC`: its export and object bytes; the encoder accepts it (`#guard`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseCSFront

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit

/-- The basecase through the carry-selecting nested route: the bodies of
    `MpnMulBasecaseFrontEmit.bcProgOpt`. -/
def bcProgC : Option (ComL Gouter AR) :=
  Dialects.FrontRoutePlan.compileNested (Γouter := Gouter) (accCTy := .memref NR)
    (invCTys := Ginv) .carrySelect
    vmCount "cnt" cntBodyLowCT
    vmBody "rp" rowBodyLowCT
    bcOuterCount bcInit bcInvs

/-- The export of `bcProgC` under the C symbol `fname` (the five-argument ABI of
    `bcRtLprogOpt`), with the `mulx` fusion, the chain fusion and the `ADC` rewrite. -/
def bcLprogC (fname : String) : Option Lprog :=
  bcProgC.map (fun c => MpnAddSubUnrollFront.adcOfFused (AdxChainFuse.fuseAdxChain
    (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbi c fname (argName 0) [argName 1, argName 2]
        (fun _ => none) (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"]
        [64, 64, 64, 64, 64])
      (saveRdx := true))))

/-- The object bytes of `bcLprogC "mpn_mul_basecase_cs"`. -/
def bcObjC : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (bcLprogC "mpn_mul_basecase_cs")

-- The carry-selecting nested front accepts both bodies, and the spine is the nested node.
#guard bcProgC.isSome
#guard (bcProgC.map (fun c => match c with
  | .forLoopNRtNested _ _ _ _ _ _ => true
  | _ => false)) = some true

-- The encoder accepts the export.
#guard bcObjC.isSome

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseCSFront
