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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the one-limb `submul_1` kernel, without compiled evaluation

`MpnAddmulUnrollFront.submulUObj 1` is the object bytes of the `submul_1` loop of one limb per
trip: the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `FuseMulHi.fuseMulHiLprog`, `AdxChainFuse.fuseAdxChain`,
`adcOfFused` and the gated encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed add, and proves them equal to the literal object
`MpnSubmulU1Shipped.smU1Obj`.

## The route

* The front's `Option` is split at the carry-selected body `smU1Update` (`submulUProg_one`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`smU1Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`smU1ScalarAccOfCanon_eq`).
* The `mulx` fusion, the chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`smU1Fused_eq`, `smU1FusedLit_encodable`,
  `smU1FusedLit_bytes`).

## Main results

* `smU1ObjBytes_eq`: `MpnAddmulUnrollFront.submulUObj 1 = some MpnSubmulU1Shipped.smU1Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1ExportTerm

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

/-- The carry-selecting front accepts the `submul_1` trip of one limb. -/
theorem smU1FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 1)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the `submul_1` trip of one limb. -/
def smU1Update : Com jasminDialect (CryptoToJasminCom.mapCtx Gam)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 1)).get smU1FrontOk

theorem smU1Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 1) = some smU1Update :=
  (Option.some_get smU1FrontOk).symm

/-- The runtime-trip loop node over `smU1Update`. -/
noncomputable def smU1Com : ComL Γam (mapTy (.sword 64)) :=
  ComL.forLoopNRt smU1Update (.there (.there .here)) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `smU1Com`.** -/
theorem submulUProg_one : submulUProg 1 = some smU1Com := by
  unfold submulUProg amProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = smU1Update := Option.some.inj (hu.symm.trans smU1Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans smU1Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `smU1Com` at the zero seed. -/
def smU1VirtLit : Lcmd := ([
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
      .Lopn [.reg "L5_r21"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r22"] "XOR:64" [.reg "L5_r15", .reg "L5_r21"],
      .Lopn [.reg "L5_r23"] "SHL:0:64" [.reg "L5_r22"] ] ++ [
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r25"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r26"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r27"] "ADCX:64" [.reg "L5_r24", .reg "L5_r25", .reg "L5_r26"],
      .Lopn [.reg "L5_r28"] "ADCXHI:64" [.reg "L5_r24", .reg "L5_r25", .reg "L5_r26"],
      .Lopn [.reg "L5_r29"] "ADCX:64" [.reg "L5_r9", .reg "L5_r23", .reg "L5_r28"],
      .Lopn [.reg "L5_r30"] "ADCXHI:64" [.reg "L5_r9", .reg "L5_r23", .reg "L5_r28"],
      .Lopn [.reg "L5_r31"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r32"] "ADCX:64" [.reg "L5_r31", .reg "L5_r31", .reg "L5_r30"],
      .Lopn [.reg "L5_r33"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r34"] "SUB:64" [.reg "L5_r33", .reg "L5_r32"],
      .Lopn [.reg "L5_r35"] "SHL:0:64" [.reg "L5_r34"],
      .Lopn [.reg "L5_r36"] "ADD:64" [.reg "L5_r20", .reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "SHL:0:64" [.reg "L5_r36"],
      .Lopn [.reg "L5_r38"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r29"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r37"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem smU1Virt_eq : (ComL.toLfundef smU1Com mpnSeedImm).lfd_body = smU1VirtLit := by
  kernel_rfl

/-- One step of the store-thread alias map: a memory store `dst ← (base, …)` binds `dst` to
    the resolution of `base`. -/
def aliasStepM (m : Std.HashMap String String) (i : Linstr) : Std.HashMap String String :=
  match i.li_i with
  | .Lopn [.reg dst] opn (.arrIdx base _ _ :: _) =>
      if isMemStore opn then m.insert dst (m.getD base base) else m
  | _ => m

/-- The store-thread alias map is the left fold of `aliasStepM`. -/
theorem arrChainAlias_eq_foldl (x : Lcmd) : arrChainAlias x = x.foldl aliasStepM ∅ := by
  unfold arrChainAlias
  simp only [Id.run]
  generalize (∅ : Std.HashMap String String) = m
  induction x generalizing m with
  | nil => rfl
  | cons a x ih =>
    rw [List.forIn_cons, List.foldl_cons]
    split
    next dst opn base _ _ _ heq =>
      simp only [aliasStepM, heq]
      by_cases hc : isMemStore opn = true <;> simp only [hc, ↓reduceIte, pure_bind] <;> exact ih _
    next heq =>
      simp only [pure_bind]
      rw [aliasStepM]
      split
      next heq2 => exact absurd heq2 (heq _ _ _ _ _ _)
      exact ih _

/-- The alias map of the store thread: the store result resolves to `a0`. -/
theorem smU1Chain_eq :
    arrChainAlias smU1VirtLit
      = (({} : Std.HashMap String String).insert "L5_r38" "a0") := by
  rw [arrChainAlias_eq_foldl, smU1VirtLit, List.map_append, List.foldl_append]
  simp [aliasStepM, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def smU1CanonLit : Lcmd := ([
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
      .Lopn [.reg "L5_r21"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r22"] "XOR:64" [.reg "L5_r15", .reg "L5_r21"],
      .Lopn [.reg "L5_r23"] "SHL:0:64" [.reg "L5_r22"],
      .Lopn [.reg "L5_r24"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r25"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r26"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r27"] "ADCX:64" [.reg "L5_r24", .reg "L5_r25", .reg "L5_r26"],
      .Lopn [.reg "L5_r28"] "ADCXHI:64" [.reg "L5_r24", .reg "L5_r25", .reg "L5_r26"],
      .Lopn [.reg "L5_r29"] "ADCX:64" [.reg "L5_r9", .reg "L5_r23", .reg "L5_r28"],
      .Lopn [.reg "L5_r30"] "ADCXHI:64" [.reg "L5_r9", .reg "L5_r23", .reg "L5_r28"],
      .Lopn [.reg "L5_r31"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r32"] "ADCX:64" [.reg "L5_r31", .reg "L5_r31", .reg "L5_r30"],
      .Lopn [.reg "L5_r33"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r34"] "SUB:64" [.reg "L5_r33", .reg "L5_r32"],
      .Lopn [.reg "L5_r35"] "SHL:0:64" [.reg "L5_r34"],
      .Lopn [.reg "L5_r36"] "ADD:64" [.reg "L5_r20", .reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "SHL:0:64" [.reg "L5_r36"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r29"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r37"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem smU1Canon_eq : canonicalizeMemrefThread smU1VirtLit = smU1CanonLit := by
  unfold canonicalizeMemrefThread
  rw [smU1Chain_eq]
  simp [Std.HashMap.isEmpty_insert, smU1VirtLit, smU1CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def smU1PhysLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R13"],
      .Lopn [.reg "R11"] "XOR:64" [.reg "R11", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 1],
      .Lopn [.reg "R12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R13"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R11", .reg "R12", .reg "R13"],
      .Lopn [.reg "R9"] "ADCXHI:64" [.reg "R11", .reg "R12", .reg "R13"],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "R10", .reg "RCX", .reg "R9"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "R10", .reg "RCX", .reg "R9"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "R12"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "SUB:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R11"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "RCX"],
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

theorem smU1ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef smU1Com mpnSeedImm) smU1CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = smU1PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `smU1PhysLit`. -/
theorem smU1PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc smU1Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = smU1PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, smU1Virt_eq, smU1Canon_eq]
  exact smU1ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the `mulx` fusion, the chain fusion and the `ADC` rewrite. -/
def smU1FusedLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R13"],
      .Lopn [.reg "R11"] "XOR:64" [.reg "R11", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 1],
      .Lopn [.reg "R12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R13"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R11", .reg "R12", .reg "R13"],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R11"] "ADC:64" [.reg "R11", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R9"] "ADC:64" [.reg "R9", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "SUB:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R11"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "RCX"],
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

theorem smU1Fused_eq :
    (AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody smU1PhysLit true)).flatMap adcOfFusedI
      = smU1FusedLit := by
  kernel_rfl

theorem smU1FusedLit_encodable : encodableLcmd smU1FusedLit = true := by kernel_rfl

theorem smU1FusedLit_bytes : encodeLfundefBytes smU1FusedLit = MpnSubmulU1Shipped.smU1Text := by
  kernel_rfl

/-- **The object bytes of the one-limb `submul_1` program are the literal object.** -/
theorem smU1ObjBytes_eq : submulUObj 1 = some MpnSubmulU1Shipped.smU1Obj := by
  have hl : submulULprog 1 = some (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc smU1Com (submulUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))) := by
    rw [submulULprog, exportAm, submulUProg_one]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc smU1Com (submulUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))).lp_funcs
      = [(submulUName 1, { (ComL.toLfundefPhysAbiScalarAcc smU1Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := smU1FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      smU1PhysAbi_eq, smU1Fused_eq]
  rw [submulUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, smU1FusedLit_encodable])]
  rw [MpnSubmulU1Shipped.smU1Obj_eq, ← smU1FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1ExportTerm
