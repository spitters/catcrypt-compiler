/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import all Init.Data.Repr
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.Array.Basic
import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Slice.Basic
import all Init.Data.String.Pattern.Memcmp
import all Init.Data.String.Slice.Pattern
import all Init.Data.String.Slice.Numeric
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.ToSlice
import all Init.Data.String.Decode
import all Init.Data.String.Bootstrap
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the one-limb add kernel, without compiled evaluation

`MpnAddSubUnrollFront.addUObj 1` is the object bytes of the add loop of one limb per trip:
the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `AdxChainFuse.fuseAdxChain`, `adcOfFused` and the gated
encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed add, and proves them equal to the literal object
`MpnAddU1Shipped.addU1Obj`.

## The route

* The front's `Option` is split at the carry-selected body `addU1Update` (`addUProg_one`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`addU1Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`addU1ScalarAccOfCanon_eq`).
* The chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`addU1Fused_eq`, `addU1FusedLit_encodable`,
  `addU1FusedLit_bytes`).

## Main results

* `addU1ObjBytes_eq`: `MpnAddSubUnrollFront.addUObj 1 = some MpnAddU1Shipped.addU1Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1ExportTerm

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (ΓouterCarry mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddCarryFrontPrototype (vmBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm
  (scalarAccOfCanon toLfundefPhysAbiScalarAcc_eq_ofCanon stripWidthTag_loadidx
   stripWidthTag_storeidx)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectRolledLoop (frontLoopBodyJC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The front -/

/-- The carry-selecting front accepts the trip of one limb. -/
theorem addU1FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (addUBody 1)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the trip of one limb. -/
def addU1Update : Com jasminDialect (CryptoToJasminCom.mapCtx MpnAddCarryFrontPrototype.Γbody)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (addUBody 1)).get addU1FrontOk

theorem addU1Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (addUBody 1) = some addU1Update :=
  (Option.some_get addU1FrontOk).symm

/-- The runtime-trip loop node over `addU1Update`. -/
noncomputable def addU1Com : ComL ΓouterCarry (mapTy (.sword 64)) :=
  ComL.forLoopNRt addU1Update (.there .here) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there (.there .here))
        (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `addU1Com`.** -/
theorem addUProg_one : addUProg 1 = some addU1Com := by
  unfold addUProg MpnAddNAdxRolledFrontEmit.adxRollProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = addU1Update := Option.some.inj (hu.symm.trans addU1Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans addU1Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `addU1Com` at the zero seed. -/
def addU1VirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r9"] "LOADIDX" [.arrIdx "a2" "L5_r7" 8],
      .Lopn [.reg "L5_r10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r11"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r12"] "ADCX:64" [.reg "r5", .reg "L5_r10", .reg "L5_r11"],
      .Lopn [.reg "L5_r13"] "ADCXHI:64" [.reg "r5", .reg "L5_r10", .reg "L5_r11"],
      .Lopn [.reg "L5_r14"] "ADCX:64" [.reg "L5_r8", .reg "L5_r9", .reg "L5_r13"],
      .Lopn [.reg "L5_r15"] "ADCXHI:64" [.reg "L5_r8", .reg "L5_r9", .reg "L5_r13"],
      .Lopn [.reg "L5_r16"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r17"] "ADCX:64" [.reg "L5_r16", .reg "L5_r16", .reg "L5_r15"],
      .Lopn [.reg "L5_r18"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r14"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r17"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem addU1Virt_eq : (ComL.toLfundef addU1Com mpnSeedImm).lfd_body = addU1VirtLit := by
  kernel_rfl

/-- The alias map of the store thread: the store result resolves to `a0`. -/
theorem addU1Chain_eq :
    arrChainAlias addU1VirtLit
      = (({} : Std.HashMap String String).insert "L5_r18" "a0") := by
  simp [arrChainAlias, addU1VirtLit, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def addU1CanonLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r9"] "LOADIDX" [.arrIdx "a2" "L5_r7" 8],
      .Lopn [.reg "L5_r10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r11"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r12"] "ADCX:64" [.reg "r5", .reg "L5_r10", .reg "L5_r11"],
      .Lopn [.reg "L5_r13"] "ADCXHI:64" [.reg "r5", .reg "L5_r10", .reg "L5_r11"],
      .Lopn [.reg "L5_r14"] "ADCX:64" [.reg "L5_r8", .reg "L5_r9", .reg "L5_r13"],
      .Lopn [.reg "L5_r15"] "ADCXHI:64" [.reg "L5_r8", .reg "L5_r9", .reg "L5_r13"],
      .Lopn [.reg "L5_r16"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r17"] "ADCX:64" [.reg "L5_r16", .reg "L5_r16", .reg "L5_r15"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r14"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r17"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem addU1Canon_eq : canonicalizeMemrefThread addU1VirtLit = addU1CanonLit := by
  unfold canonicalizeMemrefThread
  rw [addU1Chain_eq]
  simp [Std.HashMap.isEmpty_insert, addU1VirtLit, addU1CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def addU1PhysLit : Lcmd := ([
      .Lopn [.reg "qsave.RDI"] "MOVQ" [.reg "RDI"],
      .Lopn [.reg "qsave.RSI"] "MOVQ" [.reg "RSI"],
      .Lopn [.reg "qsave.RBX"] "MOVQ" [.reg "RBX"],
      .Lopn [.reg "qsave.RBP"] "MOVQ" [.reg "RBP"],
      .Lopn [.reg "qsave.R12"] "MOVQ" [.reg "R12"],
      .Lopn [.reg "qsave.R13"] "MOVQ" [.reg "R13"],
      .Lopn [.reg "qsave.R14"] "MOVQ" [.reg "R14"],
      .Lopn [.reg "qsave.R15"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "RSI"],
      .Lopn [.reg "qsave.RDX"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "qsave.RCX"] "MOVQ" [.reg "RCX"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RCX"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 1],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R8"] "MUL:64" [.reg "R8", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R8"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R8"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R11"] "MOV^1" [.imm 0],
      .Lopn [.reg "R12"] "ADCX:64" [.reg "RAX", .reg "R10", .reg "R11"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "RAX", .reg "R10", .reg "R11"],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R8", .reg "R9", .reg "R12"],
      .Lopn [.reg "R11"] "ADCXHI:64" [.reg "R8", .reg "R9", .reg "R12"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R8", .reg "R8", .reg "R11"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R10"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RDI"] "ADD:64" [.reg "RDI", .imm 1],
      .Lopn [.reg "RBP"] "SUB:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RCX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RDX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RBX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem addU1ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef addU1Com mpnSeedImm) addU1CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = addU1PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `addU1PhysLit`. -/
theorem addU1PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc addU1Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = addU1PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, addU1Virt_eq, addU1Canon_eq]
  exact addU1ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the chain fusion and the `ADC` rewrite. -/
def addU1FusedLit : Lcmd := ([
      .Lopn [.reg "qsave.RDI"] "MOVQ" [.reg "RDI"],
      .Lopn [.reg "qsave.RSI"] "MOVQ" [.reg "RSI"],
      .Lopn [.reg "qsave.RBX"] "MOVQ" [.reg "RBX"],
      .Lopn [.reg "qsave.RBP"] "MOVQ" [.reg "RBP"],
      .Lopn [.reg "qsave.R12"] "MOVQ" [.reg "R12"],
      .Lopn [.reg "qsave.R13"] "MOVQ" [.reg "R13"],
      .Lopn [.reg "qsave.R14"] "MOVQ" [.reg "R14"],
      .Lopn [.reg "qsave.R15"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "RSI"],
      .Lopn [.reg "qsave.RDX"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "qsave.RCX"] "MOVQ" [.reg "RCX"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RCX"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 1],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R8"] "MUL:64" [.reg "R8", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R8"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R8"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R11"] "MOV^1" [.imm 0],
      .Lopn [.reg "R12"] "ADCX:64" [.reg "RAX", .reg "R10", .reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R9"] "ADC:64" [.reg "R9", .reg "R8"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R10"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RDI"] "ADD:64" [.reg "RDI", .imm 1],
      .Lopn [.reg "RBP"] "SUB:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RCX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RDX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RBX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem addU1Fused_eq :
    (AdxChainFuse.fuseAdxChainBody addU1PhysLit).flatMap adcOfFusedI = addU1FusedLit := by
  kernel_rfl

theorem addU1FusedLit_encodable : encodableLcmd addU1FusedLit = true := by kernel_rfl

theorem addU1FusedLit_bytes : encodeLfundefBytes addU1FusedLit = MpnAddU1Shipped.addU1Text := by
  kernel_rfl

/-- **The object bytes of the one-limb add program are the literal object.** -/
theorem addU1ObjBytes_eq : addUObj 1 = some MpnAddU1Shipped.addU1Obj := by
  have hl : addULprog 1 = some (adcOfFused (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc addU1Com (addUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))) := by
    rw [addULprog, exportU, addUProg_one]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc addU1Com (addUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))).lp_funcs
      = [(addUName 1, { (ComL.toLfundefPhysAbiScalarAcc addU1Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := addU1FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil, addU1PhysAbi_eq, addU1Fused_eq]
  rw [addUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, addU1FusedLit_encodable])]
  rw [MpnAddU1Shipped.addU1Obj_eq, ← addU1FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1ExportTerm
