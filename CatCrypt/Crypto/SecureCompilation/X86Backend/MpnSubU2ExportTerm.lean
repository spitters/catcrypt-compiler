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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the two-limb sub kernel, without compiled evaluation

`MpnAddSubUnrollFront.subUObj 2` is the object bytes of the sub loop of two limbs per trip:
the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `AdxChainFuse.fuseAdxChain`, `adcOfFused` and the gated
encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed sub, and proves them equal to the literal object
`MpnSubU2Shipped.subU2Obj`.

## The route

* The front's `Option` is split at the carry-selected body `subU2Update` (`subUProg_two`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`subU2Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`subU2ScalarAccOfCanon_eq`).
* The chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`subU2Fused_eq`, `subU2FusedLit_encodable`,
  `subU2FusedLit_bytes`).

## Main results

* `subU2ObjBytes_eq`: `MpnAddSubUnrollFront.subUObj 2 = some MpnSubU2Shipped.subU2Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2ExportTerm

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

/-- The carry-selecting front accepts the sub trip of two limbs. -/
theorem subU2FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 2)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the sub trip of two limbs. -/
def subU2Update : Com jasminDialect (CryptoToJasminCom.mapCtx MpnAddCarryFrontPrototype.Γbody)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 2)).get subU2FrontOk

theorem subU2Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 2) = some subU2Update :=
  (Option.some_get subU2FrontOk).symm

/-- The runtime-trip loop node over `subU2Update`. -/
noncomputable def subU2Com : ComL ΓouterCarry (mapTy (.sword 64)) :=
  ComL.forLoopNRt subU2Update (.there .here) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there (.there .here))
        (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `subU2Com`.** -/
theorem subUProg_two : subUProg 2 = some subU2Com := by
  unfold subUProg MpnAddNAdxRolledFrontEmit.adxRollProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = subU2Update := Option.some.inj (hu.symm.trans subU2Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans subU2Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `subU2Com` at the zero seed. -/
def subU2VirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a3"],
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
      .Lopn [.reg "L5_r12"] "LOADIDX" [.arrIdx "a2" "L5_r7" 8],
      .Lopn [.reg "L5_r13"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r14"] "LOADIDX" [.arrIdx "a2" "L5_r10" 8],
      .Lopn [.reg "L5_r15"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r16"] "XOR:64" [.reg "L5_r12", .reg "L5_r15"],
      .Lopn [.reg "L5_r17"] "SHL:0:64" [.reg "L5_r16"],
      .Lopn [.reg "L5_r18"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r19"] "XOR:64" [.reg "L5_r14", .reg "L5_r18"],
      .Lopn [.reg "L5_r20"] "SHL:0:64" [.reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r22"] "SUB:64" [.reg "L5_r21", .reg "r5"],
      .Lopn [.reg "L5_r23"] "SHL:0:64" [.reg "L5_r22"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r25"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r26"] "ADCX:64" [.reg "L5_r23", .reg "L5_r24", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "ADCXHI:64" [.reg "L5_r23", .reg "L5_r24", .reg "L5_r25"],
      .Lopn [.reg "L5_r28"] "ADCX:64" [.reg "L5_r11", .reg "L5_r17", .reg "L5_r27"],
      .Lopn [.reg "L5_r29"] "ADCXHI:64" [.reg "L5_r11", .reg "L5_r17", .reg "L5_r27"],
      .Lopn [.reg "L5_r30"] "ADCX:64" [.reg "L5_r13", .reg "L5_r20", .reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "ADCXHI:64" [.reg "L5_r13", .reg "L5_r20", .reg "L5_r29"],
      .Lopn [.reg "L5_r32"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r33"] "ADCX:64" [.reg "L5_r32", .reg "L5_r32", .reg "L5_r31"],
      .Lopn [.reg "L5_r34"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r35"] "SUB:64" [.reg "L5_r34", .reg "L5_r33"],
      .Lopn [.reg "L5_r36"] "SHL:0:64" [.reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r28"],
      .Lopn [.reg "L5_r38"] "STOREIDX" [.arrIdx "L5_r37" "L5_r10" 8, .reg "L5_r30"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r36"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU2Virt_eq : (ComL.toLfundef subU2Com mpnSeedImm).lfd_body = subU2VirtLit := by
  kernel_rfl

/-- The alias map of the store thread: the two store results resolve to `a0`. -/
theorem subU2Chain_eq :
    arrChainAlias subU2VirtLit
      = ((({} : Std.HashMap String String).insert "L5_r37" "a0").insert "L5_r38" "a0") := by
  simp [arrChainAlias, subU2VirtLit, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def subU2CanonLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a3"],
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
      .Lopn [.reg "L5_r12"] "LOADIDX" [.arrIdx "a2" "L5_r7" 8],
      .Lopn [.reg "L5_r13"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r14"] "LOADIDX" [.arrIdx "a2" "L5_r10" 8],
      .Lopn [.reg "L5_r15"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r16"] "XOR:64" [.reg "L5_r12", .reg "L5_r15"],
      .Lopn [.reg "L5_r17"] "SHL:0:64" [.reg "L5_r16"],
      .Lopn [.reg "L5_r18"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r19"] "XOR:64" [.reg "L5_r14", .reg "L5_r18"],
      .Lopn [.reg "L5_r20"] "SHL:0:64" [.reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r22"] "SUB:64" [.reg "L5_r21", .reg "r5"],
      .Lopn [.reg "L5_r23"] "SHL:0:64" [.reg "L5_r22"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r25"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r26"] "ADCX:64" [.reg "L5_r23", .reg "L5_r24", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "ADCXHI:64" [.reg "L5_r23", .reg "L5_r24", .reg "L5_r25"],
      .Lopn [.reg "L5_r28"] "ADCX:64" [.reg "L5_r11", .reg "L5_r17", .reg "L5_r27"],
      .Lopn [.reg "L5_r29"] "ADCXHI:64" [.reg "L5_r11", .reg "L5_r17", .reg "L5_r27"],
      .Lopn [.reg "L5_r30"] "ADCX:64" [.reg "L5_r13", .reg "L5_r20", .reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "ADCXHI:64" [.reg "L5_r13", .reg "L5_r20", .reg "L5_r29"],
      .Lopn [.reg "L5_r32"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r33"] "ADCX:64" [.reg "L5_r32", .reg "L5_r32", .reg "L5_r31"],
      .Lopn [.reg "L5_r34"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r35"] "SUB:64" [.reg "L5_r34", .reg "L5_r33"],
      .Lopn [.reg "L5_r36"] "SHL:0:64" [.reg "L5_r35"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r28"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r10" 8, .reg "L5_r30"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r36"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU2Canon_eq : canonicalizeMemrefThread subU2VirtLit = subU2CanonLit := by
  unfold canonicalizeMemrefThread
  rw [subU2Chain_eq]
  simp [Std.HashMap.isEmpty_insert, subU2VirtLit, subU2CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def subU2PhysLit : Lcmd := ([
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
      .Lopn [.reg "k.2"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "k.1"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.0"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 2],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R8"] "MUL:64" [.reg "R8", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R8"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "R8"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "R8" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "R8" 8],
      .Lopn [.reg "R13"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "RAX"] "XOR:64" [.reg "RAX", .reg "R13"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R13"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R13"] "XOR:64" [.reg "R13", .reg "RAX"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R13"],
      .Lopn [.reg "R12"] "MOV:64" [.imm 1],
      .Lopn [.reg "R13"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R13"] "SUB:64" [.reg "R13", .reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R13"],
      .Lopn [.reg "R13"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RDX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R12", .reg "R13", .reg "RDX"],
      .Lopn [.reg "RCX"] "ADCXHI:64" [.reg "R12", .reg "R13", .reg "RDX"],
      .Lopn [.reg "RDX"] "ADCX:64" [.reg "R9", .reg "R10", .reg "RCX"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "R9", .reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R11", .reg "RAX", .reg "R12"],
      .Lopn [.reg "R9"] "ADCXHI:64" [.reg "R11", .reg "RAX", .reg "R12"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "R9"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R9"] "SUB:64" [.reg "R9", .reg "R10"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RDX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R8" 8, .reg "RCX"],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RDI"] "ADD:64" [.reg "RDI", .imm 1],
      .Lopn [.reg "RBP"] "SUB:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.2"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.1"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RBX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RAX"] "MOVQ" [.reg "k.0"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU2ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef subU2Com mpnSeedImm) subU2CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = subU2PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `subU2PhysLit`. -/
theorem subU2PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc subU2Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = subU2PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, subU2Virt_eq, subU2Canon_eq]
  exact subU2ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the chain fusion and the `ADC` rewrite. -/
def subU2FusedLit : Lcmd := ([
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
      .Lopn [.reg "k.2"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "k.1"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.0"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 2],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R8"] "MUL:64" [.reg "R8", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R8"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "R8"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "R8" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "R8" 8],
      .Lopn [.reg "R13"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "RAX"] "XOR:64" [.reg "RAX", .reg "R13"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R13"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R13"] "XOR:64" [.reg "R13", .reg "RAX"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R13"],
      .Lopn [.reg "R12"] "MOV:64" [.imm 1],
      .Lopn [.reg "R13"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R13"] "SUB:64" [.reg "R13", .reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R13"],
      .Lopn [.reg "R13"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RDX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R12", .reg "R13", .reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RDX"] "ADC:64" [.reg "RDX", .reg "R10"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "RCX"] "ADC:64" [.reg "RCX", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R9"] "SUB:64" [.reg "R9", .reg "R10"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RDX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R8" 8, .reg "RCX"],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RDI"] "ADD:64" [.reg "RDI", .imm 1],
      .Lopn [.reg "RBP"] "SUB:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.2"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.1"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "RBX"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RAX"] "MOVQ" [.reg "k.0"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU2Fused_eq :
    (AdxChainFuse.fuseAdxChainBody subU2PhysLit).flatMap adcOfFusedI = subU2FusedLit := by
  kernel_rfl

theorem subU2FusedLit_encodable : encodableLcmd subU2FusedLit = true := by kernel_rfl

theorem subU2FusedLit_bytes : encodeLfundefBytes subU2FusedLit = MpnSubU2Shipped.subU2Text := by
  kernel_rfl

/-- **The object bytes of the two-limb sub program are the literal object.** -/
theorem subU2ObjBytes_eq : subUObj 2 = some MpnSubU2Shipped.subU2Obj := by
  have hl : subULprog 2 = some (adcOfFused (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU2Com (subUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))) := by
    rw [subULprog, exportU, subUProg_two]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU2Com (subUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))).lp_funcs
      = [(subUName 2, { (ComL.toLfundefPhysAbiScalarAcc subU2Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := subU2FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil, subU2PhysAbi_eq, subU2Fused_eq]
  rw [subUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, subU2FusedLit_encodable])]
  rw [MpnSubU2Shipped.subU2Obj_eq, ← subU2FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2ExportTerm
