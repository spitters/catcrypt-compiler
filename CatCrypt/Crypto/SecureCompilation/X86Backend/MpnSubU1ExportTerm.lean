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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the one-limb sub kernel, without compiled evaluation

`MpnAddSubUnrollFront.subUObj 1` is the object bytes of the sub loop of one limb per trip:
the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `AdxChainFuse.fuseAdxChain`, `adcOfFused` and the gated
encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed sub, and proves them equal to the literal object
`MpnSubU1Shipped.subU1Obj`.

## The route

* The front's `Option` is split at the carry-selected body `subU1Update` (`subUProg_one`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`subU1Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`subU1ScalarAccOfCanon_eq`).
* The chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`subU1Fused_eq`, `subU1FusedLit_encodable`,
  `subU1FusedLit_bytes`).

## Main results

* `subU1ObjBytes_eq`: `MpnAddSubUnrollFront.subUObj 1 = some MpnSubU1Shipped.subU1Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1ExportTerm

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

/-- The carry-selecting front accepts the sub trip of one limb. -/
theorem subU1FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 1)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the sub trip of one limb. -/
def subU1Update : Com jasminDialect (CryptoToJasminCom.mapCtx MpnAddCarryFrontPrototype.Γbody)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 1)).get subU1FrontOk

theorem subU1Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 1) = some subU1Update :=
  (Option.some_get subU1FrontOk).symm

/-- The runtime-trip loop node over `subU1Update`. -/
noncomputable def subU1Com : ComL ΓouterCarry (mapTy (.sword 64)) :=
  ComL.forLoopNRt subU1Update (.there .here) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there (.there .here))
        (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `subU1Com`.** -/
theorem subUProg_one : subUProg 1 = some subU1Com := by
  unfold subUProg MpnAddNAdxRolledFrontEmit.adxRollProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = subU1Update := Option.some.inj (hu.symm.trans subU1Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans subU1Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `subU1Com` at the zero seed. -/
def subU1VirtLit : Lcmd := ([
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
      .Lopn [.reg "L5_r11"] "XOR:64" [.reg "L5_r9", .reg "L5_r10"],
      .Lopn [.reg "L5_r12"] "SHL:0:64" [.reg "L5_r11"],
      .Lopn [.reg "L5_r13"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r14"] "SUB:64" [.reg "L5_r13", .reg "r5"],
      .Lopn [.reg "L5_r15"] "SHL:0:64" [.reg "L5_r14"],
      .Lopn [.reg "L5_r16"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r17"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r18"] "ADCX:64" [.reg "L5_r15", .reg "L5_r16", .reg "L5_r17"],
      .Lopn [.reg "L5_r19"] "ADCXHI:64" [.reg "L5_r15", .reg "L5_r16", .reg "L5_r17"],
      .Lopn [.reg "L5_r20"] "ADCX:64" [.reg "L5_r8", .reg "L5_r12", .reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "ADCXHI:64" [.reg "L5_r8", .reg "L5_r12", .reg "L5_r19"],
      .Lopn [.reg "L5_r22"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r23"] "ADCX:64" [.reg "L5_r22", .reg "L5_r22", .reg "L5_r21"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r25"] "SUB:64" [.reg "L5_r24", .reg "L5_r23"],
      .Lopn [.reg "L5_r26"] "SHL:0:64" [.reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r20"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r26"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU1Virt_eq : (ComL.toLfundef subU1Com mpnSeedImm).lfd_body = subU1VirtLit := by
  kernel_rfl

/-- The alias map of the store thread: the store result resolves to `a0`. -/
theorem subU1Chain_eq :
    arrChainAlias subU1VirtLit
      = (({} : Std.HashMap String String).insert "L5_r27" "a0") := by
  simp [arrChainAlias, subU1VirtLit, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def subU1CanonLit : Lcmd := ([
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
      .Lopn [.reg "L5_r11"] "XOR:64" [.reg "L5_r9", .reg "L5_r10"],
      .Lopn [.reg "L5_r12"] "SHL:0:64" [.reg "L5_r11"],
      .Lopn [.reg "L5_r13"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r14"] "SUB:64" [.reg "L5_r13", .reg "r5"],
      .Lopn [.reg "L5_r15"] "SHL:0:64" [.reg "L5_r14"],
      .Lopn [.reg "L5_r16"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r17"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r18"] "ADCX:64" [.reg "L5_r15", .reg "L5_r16", .reg "L5_r17"],
      .Lopn [.reg "L5_r19"] "ADCXHI:64" [.reg "L5_r15", .reg "L5_r16", .reg "L5_r17"],
      .Lopn [.reg "L5_r20"] "ADCX:64" [.reg "L5_r8", .reg "L5_r12", .reg "L5_r19"],
      .Lopn [.reg "L5_r21"] "ADCXHI:64" [.reg "L5_r8", .reg "L5_r12", .reg "L5_r19"],
      .Lopn [.reg "L5_r22"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r23"] "ADCX:64" [.reg "L5_r22", .reg "L5_r22", .reg "L5_r21"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r25"] "SUB:64" [.reg "L5_r24", .reg "L5_r23"],
      .Lopn [.reg "L5_r26"] "SHL:0:64" [.reg "L5_r25"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r20"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r26"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU1Canon_eq : canonicalizeMemrefThread subU1VirtLit = subU1CanonLit := by
  unfold canonicalizeMemrefThread
  rw [subU1Chain_eq]
  simp [Std.HashMap.isEmpty_insert, subU1VirtLit, subU1CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def subU1PhysLit : Lcmd := ([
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
      .Lopn [.reg "R11"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11"] "XOR:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "RAX"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV^1" [.imm 0],
      .Lopn [.reg "R13"] "ADCX:64" [.reg "R10", .reg "R11", .reg "R12"],
      .Lopn [.reg "R13"] "ADCXHI:64" [.reg "R10", .reg "R11", .reg "R12"],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R8", .reg "R9", .reg "R13"],
      .Lopn [.reg "R11"] "ADCXHI:64" [.reg "R8", .reg "R9", .reg "R13"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R8", .reg "R8", .reg "R11"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "R9"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R10"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R8"],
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

theorem subU1ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef subU1Com mpnSeedImm) subU1CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = subU1PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `subU1PhysLit`. -/
theorem subU1PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc subU1Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = subU1PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, subU1Virt_eq, subU1Canon_eq]
  exact subU1ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the chain fusion and the `ADC` rewrite. -/
def subU1FusedLit : Lcmd := ([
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
      .Lopn [.reg "R11"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11"] "XOR:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "RAX"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV^1" [.imm 0],
      .Lopn [.reg "R13"] "ADCX:64" [.reg "R10", .reg "R11", .reg "R12"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R9"] "ADC:64" [.reg "R9", .reg "R8"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "R9"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R10"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R8"],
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

theorem subU1Fused_eq :
    (AdxChainFuse.fuseAdxChainBody subU1PhysLit).flatMap adcOfFusedI = subU1FusedLit := by
  kernel_rfl

theorem subU1FusedLit_encodable : encodableLcmd subU1FusedLit = true := by kernel_rfl

theorem subU1FusedLit_bytes : encodeLfundefBytes subU1FusedLit = MpnSubU1Shipped.subU1Text := by
  kernel_rfl

/-- **The object bytes of the one-limb sub program are the literal object.** -/
theorem subU1ObjBytes_eq : subUObj 1 = some MpnSubU1Shipped.subU1Obj := by
  have hl : subULprog 1 = some (adcOfFused (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU1Com (subUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))) := by
    rw [subULprog, exportU, subUProg_one]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU1Com (subUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]))).lp_funcs
      = [(subUName 1, { (ComL.toLfundefPhysAbiScalarAcc subU1Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := subU1FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil, subU1PhysAbi_eq, subU1Fused_eq]
  rw [subUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, subU1FusedLit_encodable])]
  rw [MpnSubU1Shipped.subU1Obj_eq, ← subU1FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1ExportTerm
