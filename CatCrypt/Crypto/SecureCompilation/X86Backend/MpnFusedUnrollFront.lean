/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront

@[expose] public section

set_option autoImplicit false

/-!
# Run 1's unrolled kernels exported without the `ADC` rewrite

`MpnAddSubUnrollFront` and `MpnAddmulUnrollFront` export the unrolled `add_n`, `sub_n`,
`addmul_1` and `submul_1` trips with `MpnAddSubUnrollFront.adcOfFused`, which rewrote each fused
`ADCX` carry-in (`AdxChainFuse`'s sentinel `cfCarrySentinel`) to `MOV`/`ADC`, because the byte
encoder encoded that sentinel as `bt $0, %rax`. VeriHax's batch B2a makes the encoder emit no
`bt` there, so the fused chains encode as printed. This module exports the same front programs
(`addUProg`, `subUProg`, `addmulUProg`, `submulUProg`) with the chain fusion (and, for the
multiplications, the `mulx` fusion) only.

Without the rewrite the encoder also accepts `addmul_1` at eight limbs per trip, which the
`ADC` rewrite (an `ADC` with a spilled source) had blocked; `submul_1` at eight limbs is still
refused.

## Main results

* `addUFObj`, `subUFObj`, `addmulUFObj`, `submulUFObj`: the object bytes of the exports without
  `adcOfFused`, for every unroll factor `u`; the encoder accepts `u = 1, 2, 4`, and `u = 8` for
  `addmul_1` (`#guard`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (ΓouterCarry mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
  (addUProg subUProg addUName subUName)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
  (Γam addmulUProg submulUProg addmulUName submulUName)

/-- The add/sub export of `MpnAddSubUnrollFront.exportU` without `adcOfFused`. -/
def exportUF (name : String) (prog : Option (ComL ΓouterCarry (mapTy (.sword 64)))) :
    Option Lprog :=
  prog.map (fun c => AdxChainFuse.fuseAdxChain
    (ComL.toLprogPhysAbiScalarAcc c name (fun _ => none) mpnSeedImm gmpAbiArgs [64, 64, 64, 64]))

/-- The addmul/submul export of `MpnAddmulUnrollFront.exportAm` without `adcOfFused`. -/
def exportAmF (name : String) (prog : Option (ComL Γam (mapTy (.sword 64)))) : Option Lprog :=
  prog.map (fun c => AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
    (ComL.toLprogPhysAbiScalarAcc c name (fun _ => none) mpnSeedImm gmpAbiArgs [64, 64, 64, 64])
    (saveRdx := true)))

/-- The add program of `u` limbs per trip, without `adcOfFused`. -/
def addULprogF (u : Nat) : Option Lprog := exportUF (addUName u) (addUProg u)

/-- The sub program of `u` limbs per trip, without `adcOfFused`. -/
def subULprogF (u : Nat) : Option Lprog := exportUF (subUName u) (subUProg u)

/-- The `addmul_1` program of `u` limbs per trip, without `adcOfFused`. -/
def addmulULprogF (u : Nat) : Option Lprog := exportAmF (addmulUName u) (addmulUProg u)

/-- The `submul_1` program of `u` limbs per trip, without `adcOfFused`. -/
def submulULprogF (u : Nat) : Option Lprog := exportAmF (submulUName u) (submulUProg u)

/-- The object bytes of `addULprogF u`. -/
def addUFObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (addULprogF u)

/-- The object bytes of `subULprogF u`. -/
def subUFObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (subULprogF u)

/-- The object bytes of `addmulULprogF u`. -/
def addmulUFObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (addmulULprogF u)

/-- The object bytes of `submulULprogF u`. -/
def submulUFObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (submulULprogF u)

-- The encoder accepts the exports without the `ADC` rewrite.
#guard (addUFObj 1).isSome && (addUFObj 2).isSome && (addUFObj 4).isSome
#guard (subUFObj 1).isSome && (subUFObj 2).isSome && (subUFObj 4).isSome
#guard (addmulUFObj 1).isSome && (addmulUFObj 2).isSome && (addmulUFObj 4).isSome
#guard (addmulUFObj 8).isSome
#guard (submulUFObj 1).isSome && (submulUFObj 2).isSome && (submulUFObj 4).isSome

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront
