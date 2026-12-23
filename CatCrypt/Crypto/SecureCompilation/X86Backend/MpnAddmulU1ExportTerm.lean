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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the one-limb `addmul_1` kernel, without compiled evaluation

`MpnAddmulUnrollFront.addmulUObj 1` is the object bytes of the `addmul_1` loop of one limb per
trip: the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `FuseMulHi.fuseMulHiLprog`, `AdxChainFuse.fuseAdxChain`,
`adcOfFused` and the gated encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed add, and proves them equal to the literal object
`MpnAddmulU1Shipped.amU1Obj`.

## The route

* The front's `Option` is split at the carry-selected body `amU1Update` (`addmulUProg_one`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`amU1Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`amU1ScalarAccOfCanon_eq`).
* The `mulx` fusion, the chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`amU1Fused_eq`, `amU1FusedLit_encodable`,
  `amU1FusedLit_bytes`).

## Main results

* `amU1ObjBytes_eq`: `MpnAddmulUnrollFront.addmulUObj 1 = some MpnAddmulU1Shipped.amU1Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1ExportTerm

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront (adcOfFused adcOfFusedI)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm
  (scalarAccOfCanon toLfundefPhysAbiScalarAcc_eq_ofCanon stripWidthTag_loadidx
   stripWidthTag_storeidx)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectRolledLoop (frontLoopBodyJC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The front -/

/-- The carry-selecting front accepts the `addmul_1` trip of one limb. -/
theorem amU1FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 1)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the `addmul_1` trip of one limb. -/
def amU1Update : Com jasminDialect (CryptoToJasminCom.mapCtx Gam)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 1)).get amU1FrontOk

theorem amU1Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 1) = some amU1Update :=
  (Option.some_get amU1FrontOk).symm

/-- The runtime-trip loop node over `amU1Update`. -/
noncomputable def amU1Com : ComL Γam (mapTy (.sword 64)) :=
  ComL.forLoopNRt amU1Update (.there (.there .here)) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `amU1Com`.** -/
theorem addmulUProg_one : addmulUProg 1 = some amU1Com := by
  unfold addmulUProg amProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = amU1Update := Option.some.inj (hu.symm.trans amU1Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans amU1Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `amU1Com` at the zero seed. -/
def amU1VirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r9"] "LOADIDX" [.arrIdx "a0" "L5_r7" 8],
      .Lopn [.reg "L5_r10"] "MUL:64" [.reg "L5_r8", .reg "a3"],
      .Lopn [.reg "L5_r11"] "SHL:0:64" [.reg "L5_r10"],
      .Lopn [.reg "L5_r12"] "MULXHI:64" [.reg "L5_r8", .reg "a3"],
      .Lopn [.reg "L5_r13"] "SHL:0:64" [.reg "L5_r12"],
      .Lopn [.reg "L5_r14"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r15"] "ADCX:64" [.reg "L5_r11", .reg "r5", .reg "L5_r14"],
      .Lopn [.reg "L5_r16"] "ADCXHI:64" [.reg "L5_r11", .reg "r5", .reg "L5_r14"],
      .Lopn [.reg "L5_r17"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r18"] "ADCX:64" [.reg "L5_r17", .reg "L5_r17", .reg "L5_r16"],
      .Lopn [.reg "L5_r19"] "ADD:64" [.reg "L5_r13", .reg "L5_r18"],
      .Lopn [.reg "L5_r20"] "SHL:0:64" [.reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r22"] "ADCX:64" [.reg "L5_r9", .reg "L5_r15", .reg "L5_r21"],
      .Lopn [.reg "L5_r23"] "ADCXHI:64" [.reg "L5_r9", .reg "L5_r15", .reg "L5_r21"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r25"] "ADCX:64" [.reg "L5_r24", .reg "L5_r24", .reg "L5_r23"],
      .Lopn [.reg "L5_r26"] "ADD:64" [.reg "L5_r20", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "SHL:0:64" [.reg "L5_r26"],
      .Lopn [.reg "L5_r28"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r22"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r27"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU1Virt_eq : (ComL.toLfundef amU1Com mpnSeedImm).lfd_body = amU1VirtLit := by
  kernel_rfl

/-- The alias map of the store thread: the store result resolves to `a0`. -/
theorem amU1Chain_eq :
    arrChainAlias amU1VirtLit
      = (({} : Std.HashMap String String).insert "L5_r28" "a0") := by
  simp [arrChainAlias, amU1VirtLit, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def amU1CanonLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r9"] "LOADIDX" [.arrIdx "a0" "L5_r7" 8],
      .Lopn [.reg "L5_r10"] "MUL:64" [.reg "L5_r8", .reg "a3"],
      .Lopn [.reg "L5_r11"] "SHL:0:64" [.reg "L5_r10"],
      .Lopn [.reg "L5_r12"] "MULXHI:64" [.reg "L5_r8", .reg "a3"],
      .Lopn [.reg "L5_r13"] "SHL:0:64" [.reg "L5_r12"],
      .Lopn [.reg "L5_r14"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r15"] "ADCX:64" [.reg "L5_r11", .reg "r5", .reg "L5_r14"],
      .Lopn [.reg "L5_r16"] "ADCXHI:64" [.reg "L5_r11", .reg "r5", .reg "L5_r14"],
      .Lopn [.reg "L5_r17"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r18"] "ADCX:64" [.reg "L5_r17", .reg "L5_r17", .reg "L5_r16"],
      .Lopn [.reg "L5_r19"] "ADD:64" [.reg "L5_r13", .reg "L5_r18"],
      .Lopn [.reg "L5_r20"] "SHL:0:64" [.reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r22"] "ADCX:64" [.reg "L5_r9", .reg "L5_r15", .reg "L5_r21"],
      .Lopn [.reg "L5_r23"] "ADCXHI:64" [.reg "L5_r9", .reg "L5_r15", .reg "L5_r21"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r25"] "ADCX:64" [.reg "L5_r24", .reg "L5_r24", .reg "L5_r23"],
      .Lopn [.reg "L5_r26"] "ADD:64" [.reg "L5_r20", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "SHL:0:64" [.reg "L5_r26"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r22"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r27"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU1Canon_eq : canonicalizeMemrefThread amU1VirtLit = amU1CanonLit := by
  unfold canonicalizeMemrefThread
  rw [amU1Chain_eq]
  simp [Std.HashMap.isEmpty_insert, amU1VirtLit, amU1CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def amU1PhysLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "k.0"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "RDI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R9"] "MUL:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11"] "MUL:64" [.reg "R11", .reg "RDI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MULXHI:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MOV^1" [.imm 0],
      .Lopn [.reg "R13"] "ADCX:64" [.reg "R12", .reg "RAX", .reg "R11"],
      .Lopn [.reg "RCX"] "ADCXHI:64" [.reg "R12", .reg "RAX", .reg "R11"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 0],
      .Lopn [.reg "R12"] "ADCX:64" [.reg "R11", .reg "R11", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R12"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "R10", .reg "R13", .reg "RCX"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "R10", .reg "R13", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "R12"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R11"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RBP"] "ADD:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RBX"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU1ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef amU1Com mpnSeedImm) amU1CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = amU1PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `amU1PhysLit`. -/
theorem amU1PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc amU1Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = amU1PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, amU1Virt_eq, amU1Canon_eq]
  exact amU1ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the `mulx` fusion, the chain fusion and the `ADC` rewrite. -/
def amU1FusedLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "k.0"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "RDI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R9"] "MUL:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11"] "MUL:64" [.reg "R11", .reg "RDI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11", .reg "R11"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MOV^1" [.imm 0],
      .Lopn [.reg "R13"] "ADCX:64" [.reg "R12", .reg "RAX", .reg "R11"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 0],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R12"] "ADC:64" [.reg "R12", .reg "R11"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R12"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "R10", .reg "R13", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R11"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RBP"] "ADD:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RBX"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU1Fused_eq :
    (AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody amU1PhysLit true)).flatMap adcOfFusedI
      = amU1FusedLit := by
  kernel_rfl

theorem amU1FusedLit_encodable : encodableLcmd amU1FusedLit = true := by kernel_rfl

theorem amU1FusedLit_bytes : encodeLfundefBytes amU1FusedLit = MpnAddmulU1Shipped.amU1Text := by
  kernel_rfl

/-- **The object bytes of the one-limb `addmul_1` program are the literal object.** -/
theorem amU1ObjBytes_eq : addmulUObj 1 = some MpnAddmulU1Shipped.amU1Obj := by
  have hl : addmulULprog 1 = some (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU1Com (addmulUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))) := by
    rw [addmulULprog, exportAm, addmulUProg_one]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU1Com (addmulUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))).lp_funcs
      = [(addmulUName 1, { (ComL.toLfundefPhysAbiScalarAcc amU1Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := amU1FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      amU1PhysAbi_eq, amU1Fused_eq]
  rw [addmulUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, amU1FusedLit_encodable])]
  rw [MpnAddmulU1Shipped.amU1Obj_eq, ← amU1FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1ExportTerm
