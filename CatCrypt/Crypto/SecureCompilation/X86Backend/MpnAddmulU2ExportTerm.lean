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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the two-limb `addmul_1` kernel, without compiled evaluation

`MpnAddmulUnrollFront.addmulUObj 2` is the object bytes of the `addmul_1` loop of two limbs per
trip: the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `FuseMulHi.fuseMulHiLprog`, `AdxChainFuse.fuseAdxChain`,
`adcOfFused` and the gated encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed add, and proves them equal to the literal object
`MpnAddmulU2Shipped.amU2Obj`.

## The route

* The front's `Option` is split at the carry-selected body `amU2Update` (`addmulUProg_two`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`amU2Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`amU2ScalarAccOfCanon_eq`).
* The `mulx` fusion, the chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`amU2Fused_eq`, `amU2FusedLit_encodable`,
  `amU2FusedLit_bytes`).

## Main results

* `amU2ObjBytes_eq`: `MpnAddmulUnrollFront.addmulUObj 2 = some MpnAddmulU2Shipped.amU2Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2ExportTerm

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

/-- The carry-selecting front accepts the `addmul_1` trip of two limbs. -/
theorem amU2FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 2)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the `addmul_1` trip of two limbs. -/
def amU2Update : Com jasminDialect (CryptoToJasminCom.mapCtx Gam)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 2)).get amU2FrontOk

theorem amU2Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 2) = some amU2Update :=
  (Option.some_get amU2FrontOk).symm

/-- The runtime-trip loop node over `amU2Update`. -/
noncomputable def amU2Com : ComL Γam (mapTy (.sword 64)) :=
  ComL.forLoopNRt amU2Update (.there (.there .here)) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `amU2Com`.** -/
theorem addmulUProg_two : addmulUProg 2 = some amU2Com := by
  unfold addmulUProg amProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = amU2Update := Option.some.inj (hu.symm.trans amU2Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans amU2Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `amU2Com` at the zero seed. -/
def amU2VirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 2],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r9"] "ADD:64" [.reg "L5_r7", .reg "L5_r8"],
      .Lopn [.reg "L5_r10"] "SHL:0:64" [.reg "L5_r9"],
      .Lopn [.reg "L5_r11"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r12"] "LOADIDX" [.arrIdx "a0" "L5_r7" 8],
      .Lopn [.reg "L5_r13"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r14"] "LOADIDX" [.arrIdx "a0" "L5_r10" 8],
      .Lopn [.reg "L5_r15"] "MUL:64" [.reg "L5_r11", .reg "a3"],
      .Lopn [.reg "L5_r16"] "SHL:0:64" [.reg "L5_r15"],
      .Lopn [.reg "L5_r17"] "MULXHI:64" [.reg "L5_r11", .reg "a3"],
      .Lopn [.reg "L5_r18"] "SHL:0:64" [.reg "L5_r17"],
      .Lopn [.reg "L5_r19"] "MUL:64" [.reg "L5_r13", .reg "a3"],
      .Lopn [.reg "L5_r20"] "SHL:0:64" [.reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "MULXHI:64" [.reg "L5_r13", .reg "a3"],
      .Lopn [.reg "L5_r22"] "SHL:0:64" [.reg "L5_r21"],
      .Lopn [.reg "L5_r23"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r24"] "ADCX:64" [.reg "L5_r16", .reg "r5", .reg "L5_r23"],
      .Lopn [.reg "L5_r25"] "ADCXHI:64" [.reg "L5_r16", .reg "r5", .reg "L5_r23"],
      .Lopn [.reg "L5_r26"] "ADCX:64" [.reg "L5_r20", .reg "L5_r18", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "ADCXHI:64" [.reg "L5_r20", .reg "L5_r18", .reg "L5_r25"],
      .Lopn [.reg "L5_r28"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r29"] "ADCX:64" [.reg "L5_r28", .reg "L5_r28", .reg "L5_r27"],
      .Lopn [.reg "L5_r30"] "ADD:64" [.reg "L5_r22", .reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "SHL:0:64" [.reg "L5_r30"],
      .Lopn [.reg "L5_r32"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r33"] "ADCX:64" [.reg "L5_r12", .reg "L5_r24", .reg "L5_r32"],
      .Lopn [.reg "L5_r34"] "ADCXHI:64" [.reg "L5_r12", .reg "L5_r24", .reg "L5_r32"],
      .Lopn [.reg "L5_r35"] "ADCX:64" [.reg "L5_r14", .reg "L5_r26", .reg "L5_r34"],
      .Lopn [.reg "L5_r36"] "ADCXHI:64" [.reg "L5_r14", .reg "L5_r26", .reg "L5_r34"],
      .Lopn [.reg "L5_r37"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r38"] "ADCX:64" [.reg "L5_r37", .reg "L5_r37", .reg "L5_r36"],
      .Lopn [.reg "L5_r39"] "ADD:64" [.reg "L5_r31", .reg "L5_r38"],
      .Lopn [.reg "L5_r40"] "SHL:0:64" [.reg "L5_r39"],
      .Lopn [.reg "L5_r41"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r33"],
      .Lopn [.reg "L5_r42"] "STOREIDX" [.arrIdx "L5_r41" "L5_r10" 8, .reg "L5_r35"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r40"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU2Virt_eq : (ComL.toLfundef amU2Com mpnSeedImm).lfd_body = amU2VirtLit := by
  kernel_rfl

/-- The alias map of the store thread: the two store results resolve to `a0`. -/
theorem amU2Chain_eq :
    arrChainAlias amU2VirtLit
      = ((({} : Std.HashMap String String).insert "L5_r41" "a0").insert "L5_r42" "a0") := by
  simp [arrChainAlias, amU2VirtLit, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def amU2CanonLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 2],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r9"] "ADD:64" [.reg "L5_r7", .reg "L5_r8"],
      .Lopn [.reg "L5_r10"] "SHL:0:64" [.reg "L5_r9"],
      .Lopn [.reg "L5_r11"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r12"] "LOADIDX" [.arrIdx "a0" "L5_r7" 8],
      .Lopn [.reg "L5_r13"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r14"] "LOADIDX" [.arrIdx "a0" "L5_r10" 8],
      .Lopn [.reg "L5_r15"] "MUL:64" [.reg "L5_r11", .reg "a3"],
      .Lopn [.reg "L5_r16"] "SHL:0:64" [.reg "L5_r15"],
      .Lopn [.reg "L5_r17"] "MULXHI:64" [.reg "L5_r11", .reg "a3"],
      .Lopn [.reg "L5_r18"] "SHL:0:64" [.reg "L5_r17"],
      .Lopn [.reg "L5_r19"] "MUL:64" [.reg "L5_r13", .reg "a3"],
      .Lopn [.reg "L5_r20"] "SHL:0:64" [.reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "MULXHI:64" [.reg "L5_r13", .reg "a3"],
      .Lopn [.reg "L5_r22"] "SHL:0:64" [.reg "L5_r21"],
      .Lopn [.reg "L5_r23"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r24"] "ADCX:64" [.reg "L5_r16", .reg "r5", .reg "L5_r23"],
      .Lopn [.reg "L5_r25"] "ADCXHI:64" [.reg "L5_r16", .reg "r5", .reg "L5_r23"],
      .Lopn [.reg "L5_r26"] "ADCX:64" [.reg "L5_r20", .reg "L5_r18", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "ADCXHI:64" [.reg "L5_r20", .reg "L5_r18", .reg "L5_r25"],
      .Lopn [.reg "L5_r28"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r29"] "ADCX:64" [.reg "L5_r28", .reg "L5_r28", .reg "L5_r27"],
      .Lopn [.reg "L5_r30"] "ADD:64" [.reg "L5_r22", .reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "SHL:0:64" [.reg "L5_r30"],
      .Lopn [.reg "L5_r32"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r33"] "ADCX:64" [.reg "L5_r12", .reg "L5_r24", .reg "L5_r32"],
      .Lopn [.reg "L5_r34"] "ADCXHI:64" [.reg "L5_r12", .reg "L5_r24", .reg "L5_r32"],
      .Lopn [.reg "L5_r35"] "ADCX:64" [.reg "L5_r14", .reg "L5_r26", .reg "L5_r34"],
      .Lopn [.reg "L5_r36"] "ADCXHI:64" [.reg "L5_r14", .reg "L5_r26", .reg "L5_r34"],
      .Lopn [.reg "L5_r37"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r38"] "ADCX:64" [.reg "L5_r37", .reg "L5_r37", .reg "L5_r36"],
      .Lopn [.reg "L5_r39"] "ADD:64" [.reg "L5_r31", .reg "L5_r38"],
      .Lopn [.reg "L5_r40"] "SHL:0:64" [.reg "L5_r39"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r33"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r10" 8, .reg "L5_r35"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r40"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU2Canon_eq : canonicalizeMemrefThread amU2VirtLit = amU2CanonLit := by
  unfold canonicalizeMemrefThread
  rw [amU2Chain_eq]
  simp [Std.HashMap.isEmpty_insert, amU2VirtLit, amU2CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def amU2PhysLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.4"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "k.2"] "MOV:64" [.imm 0],
      .Lopn [.reg "k.1"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 2],
      .Lopn [.reg "R9"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R9"] "MUL:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "R13"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "R15"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MULXHI:64" [.reg "R10", .reg "k.4"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "R15"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MULXHI:64" [.reg "R12", .reg "k.4"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "RDI"] "ADCXHI:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RAX", .reg "R10", .reg "RDI"],
      .Lopn [.reg "RBP"] "ADCXHI:64" [.reg "RAX", .reg "R10", .reg "RDI"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "RBP"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RDI"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "R11", .reg "R9", .reg "RAX"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "R11", .reg "R9", .reg "RAX"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "R13", .reg "RCX", .reg "R10"],
      .Lopn [.reg "R9"] "ADCXHI:64" [.reg "R13", .reg "RCX", .reg "R10"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "R9"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.4"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RBX"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RAX"] "MOVQ" [.reg "k.2"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU2ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef amU2Com mpnSeedImm) amU2CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = amU2PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `amU2PhysLit`. -/
theorem amU2PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc amU2Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = amU2PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, amU2Virt_eq, amU2Canon_eq]
  exact amU2ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the `mulx` fusion, the chain fusion and the `ADC` rewrite. -/
def amU2FusedLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.4"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "k.2"] "MOV:64" [.imm 0],
      .Lopn [.reg "k.1"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 2],
      .Lopn [.reg "R9"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R9"] "MUL:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "R13"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "R15"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX", .reg "RCX"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "R15"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX", .reg "RCX"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RCX"] "ADC:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RDI"] "ADC:64" [.reg "RDI", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RDI"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "R11", .reg "R9", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R13"],
      .Lopn [.reg "RAX"] "ADC:64" [.reg "RAX", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.4"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RBX"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RAX"] "MOVQ" [.reg "k.2"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU2Fused_eq :
    (AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody amU2PhysLit true)).flatMap adcOfFusedI
      = amU2FusedLit := by
  kernel_rfl

theorem amU2FusedLit_encodable : encodableLcmd amU2FusedLit = true := by kernel_rfl

theorem amU2FusedLit_bytes : encodeLfundefBytes amU2FusedLit = MpnAddmulU2Shipped.amU2Text := by
  kernel_rfl

/-- **The object bytes of the two-limb `addmul_1` program are the literal object.** -/
theorem amU2ObjBytes_eq : addmulUObj 2 = some MpnAddmulU2Shipped.amU2Obj := by
  have hl : addmulULprog 2 = some (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU2Com (addmulUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))) := by
    rw [addmulULprog, exportAm, addmulUProg_two]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU2Com (addmulUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))).lp_funcs
      = [(addmulUName 2, { (ComL.toLfundefPhysAbiScalarAcc amU2Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := amU2FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      amU2PhysAbi_eq, amU2Fused_eq]
  rw [addmulUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, amU2FusedLit_encodable])]
  rw [MpnAddmulU2Shipped.amU2Obj_eq, ← amU2FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2ExportTerm
