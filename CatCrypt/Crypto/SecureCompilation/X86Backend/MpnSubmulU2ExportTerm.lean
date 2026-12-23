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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of the two-limb `submul_1` kernel, without compiled evaluation

`MpnAddmulUnrollFront.submulUObj 2` is the object bytes of the `submul_1` loop of two limbs per
trip: the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `FuseMulHi.fuseMulHiLprog`, `AdxChainFuse.fuseAdxChain`,
`adcOfFused` and the gated encoder. This module computes them with the kernel and rewriting only, as
`MpnAddSubExportTerm` does for the deployed add, and proves them equal to the literal object
`MpnSubmulU2Shipped.smU2Obj`.

## The route

* The front's `Option` is split at the carry-selected body `smU2Update` (`submulUProg_two`).
* `canonicalizeMemrefThread` (a `Std.HashMap String`) is computed by rewriting
  (`smU2Canon_eq`); the rest of the exporter, `MpnAddSubExportTerm.scalarAccOfCanon` with the
  canonicalised body as an input, is evaluated by the kernel (`smU2ScalarAccOfCanon_eq`).
* The `mulx` fusion, the chain fusion and the `ADC` rewrite of the physical body, its encodability and its bytes
  are evaluated by the kernel (`smU2Fused_eq`, `smU2FusedLit_encodable`,
  `smU2FusedLit_bytes`).

## Main results

* `smU2ObjBytes_eq`: `MpnAddmulUnrollFront.submulUObj 2 = some MpnSubmulU2Shipped.smU2Obj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2ExportTerm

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

/-- The carry-selecting front accepts the `submul_1` trip of two limbs. -/
theorem smU2FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 2)).isSome := by
  rfl

/-- The jasmin loop body the carry-selecting front emits for the `submul_1` trip of two limbs. -/
def smU2Update : Com jasminDialect (CryptoToJasminCom.mapCtx Gam)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 2)).get smU2FrontOk

theorem smU2Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 2) = some smU2Update :=
  (Option.some_get smU2FrontOk).symm

/-- The runtime-trip loop node over `smU2Update`. -/
noncomputable def smU2Com : ComL Γam (mapTy (.sword 64)) :=
  ComL.forLoopNRt smU2Update (.there (.there .here)) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `smU2Com`.** -/
theorem submulUProg_two : submulUProg 2 = some smU2Com := by
  unfold submulUProg amProgOf
  simp only [Dialects.FrontRoutePlan.compileLoop,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC]
  split
  next u hu =>
    have : u = smU2Update := Option.some.inj (hu.symm.trans smU2Update_eq)
    subst this; rfl
  next hu => exact absurd (hu.symm.trans smU2Update_eq) (by simp)

/-! ## 2. The exporter -/

/-- The virtual body of `smU2Com` at the zero seed. -/
def smU2VirtLit : Lcmd := ([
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
      .Lopn [.reg "L5_r32"] "MOV:64" [.imm 18446744073709551615] ] ++ [
      .Lopn [.reg "L5_r33"] "XOR:64" [.reg "L5_r24", .reg "L5_r32"],
      .Lopn [.reg "L5_r34"] "SHL:0:64" [.reg "L5_r33"],
      .Lopn [.reg "L5_r35"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r36"] "XOR:64" [.reg "L5_r26", .reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "SHL:0:64" [.reg "L5_r36"],
      .Lopn [.reg "L5_r38"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r39"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r40"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r41"] "ADCX:64" [.reg "L5_r38", .reg "L5_r39", .reg "L5_r40"],
      .Lopn [.reg "L5_r42"] "ADCXHI:64" [.reg "L5_r38", .reg "L5_r39", .reg "L5_r40"],
      .Lopn [.reg "L5_r43"] "ADCX:64" [.reg "L5_r12", .reg "L5_r34", .reg "L5_r42"],
      .Lopn [.reg "L5_r44"] "ADCXHI:64" [.reg "L5_r12", .reg "L5_r34", .reg "L5_r42"],
      .Lopn [.reg "L5_r45"] "ADCX:64" [.reg "L5_r14", .reg "L5_r37", .reg "L5_r44"],
      .Lopn [.reg "L5_r46"] "ADCXHI:64" [.reg "L5_r14", .reg "L5_r37", .reg "L5_r44"],
      .Lopn [.reg "L5_r47"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r48"] "ADCX:64" [.reg "L5_r47", .reg "L5_r47", .reg "L5_r46"],
      .Lopn [.reg "L5_r49"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r50"] "SUB:64" [.reg "L5_r49", .reg "L5_r48"],
      .Lopn [.reg "L5_r51"] "SHL:0:64" [.reg "L5_r50"],
      .Lopn [.reg "L5_r52"] "ADD:64" [.reg "L5_r31", .reg "L5_r51"],
      .Lopn [.reg "L5_r53"] "SHL:0:64" [.reg "L5_r52"],
      .Lopn [.reg "L5_r54"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r43"],
      .Lopn [.reg "L5_r55"] "STOREIDX" [.arrIdx "L5_r54" "L5_r10" 8, .reg "L5_r45"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r53"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem smU2Virt_eq : (ComL.toLfundef smU2Com mpnSeedImm).lfd_body = smU2VirtLit := by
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

/-- The alias map of the store thread: the two store results resolve to `a0`. -/
theorem smU2Chain_eq :
    arrChainAlias smU2VirtLit
      = ((({} : Std.HashMap String String).insert "L5_r54" "a0").insert "L5_r55" "a0") := by
  rw [arrChainAlias_eq_foldl, smU2VirtLit, List.map_append, List.foldl_append]
  simp [aliasStepM, isMemStore, stripWidthTag_loadidx, stripWidthTag_storeidx]

/-- The canonicalised body. -/
def smU2CanonLit : Lcmd := ([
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
      .Lopn [.reg "L5_r32"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r33"] "XOR:64" [.reg "L5_r24", .reg "L5_r32"],
      .Lopn [.reg "L5_r34"] "SHL:0:64" [.reg "L5_r33"],
      .Lopn [.reg "L5_r35"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r36"] "XOR:64" [.reg "L5_r26", .reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "SHL:0:64" [.reg "L5_r36"],
      .Lopn [.reg "L5_r38"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r39"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r40"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r41"] "ADCX:64" [.reg "L5_r38", .reg "L5_r39", .reg "L5_r40"],
      .Lopn [.reg "L5_r42"] "ADCXHI:64" [.reg "L5_r38", .reg "L5_r39", .reg "L5_r40"],
      .Lopn [.reg "L5_r43"] "ADCX:64" [.reg "L5_r12", .reg "L5_r34", .reg "L5_r42"],
      .Lopn [.reg "L5_r44"] "ADCXHI:64" [.reg "L5_r12", .reg "L5_r34", .reg "L5_r42"],
      .Lopn [.reg "L5_r45"] "ADCX:64" [.reg "L5_r14", .reg "L5_r37", .reg "L5_r44"],
      .Lopn [.reg "L5_r46"] "ADCXHI:64" [.reg "L5_r14", .reg "L5_r37", .reg "L5_r44"],
      .Lopn [.reg "L5_r47"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r48"] "ADCX:64" [.reg "L5_r47", .reg "L5_r47", .reg "L5_r46"],
      .Lopn [.reg "L5_r49"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r50"] "SUB:64" [.reg "L5_r49", .reg "L5_r48"],
      .Lopn [.reg "L5_r51"] "SHL:0:64" [.reg "L5_r50"],
      .Lopn [.reg "L5_r52"] "ADD:64" [.reg "L5_r31", .reg "L5_r51"],
      .Lopn [.reg "L5_r53"] "SHL:0:64" [.reg "L5_r52"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r43"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r10" 8, .reg "L5_r45"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r53"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem smU2Canon_eq : canonicalizeMemrefThread smU2VirtLit = smU2CanonLit := by
  unfold canonicalizeMemrefThread
  rw [smU2Chain_eq]
  simp [Std.HashMap.isEmpty_insert, smU2VirtLit, smU2CanonLit, canonMemrefOperand,
    canonMemrefName, Std.HashMap.getD_insert]

/-- The physical body of the export. -/
def smU2PhysLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.4"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "RDI"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MULXHI:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "RDI"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MULXHI:64" [.reg "R12", .reg "RDI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "R13"] "ADCXHI:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RAX", .reg "R10", .reg "R13"],
      .Lopn [.reg "RBP"] "ADCXHI:64" [.reg "RAX", .reg "R10", .reg "R13"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "RBP"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "R10"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "RAX"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV^1" [.imm 0],
      .Lopn [.reg "R13"] "ADCX:64" [.reg "R9", .reg "R10", .reg "R12"],
      .Lopn [.reg "R13"] "ADCXHI:64" [.reg "R9", .reg "R10", .reg "R12"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R11", .reg "RAX", .reg "R13"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "R11", .reg "RAX", .reg "R13"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.4", .reg "RCX", .reg "R10"],
      .Lopn [.reg "R11"] "ADCXHI:64" [.reg "k.4", .reg "RCX", .reg "R10"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "R11"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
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

theorem smU2ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef smU2Com mpnSeedImm) smU2CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = smU2PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `smU2PhysLit`. -/
theorem smU2PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc smU2Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = smU2PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, smU2Virt_eq, smU2Canon_eq]
  exact smU2ScalarAccOfCanon_eq

/-! ## 3. The fused chain and the bytes -/

/-- The body after the `mulx` fusion, the chain fusion and the `ADC` rewrite. -/
def smU2FusedLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.4"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "RDI"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "RCX", .reg "RCX"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "RDI"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RCX", .reg "RCX"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RCX"] "ADC:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "R10"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "RAX"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV^1" [.imm 0],
      .Lopn [.reg "R13"] "ADCX:64" [.reg "R9", .reg "R10", .reg "R12"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R9"] "ADC:64" [.reg "R9", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RAX"] "ADC:64" [.reg "RAX", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "ADC:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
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

theorem smU2Fused_eq :
    (AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody smU2PhysLit true)).flatMap adcOfFusedI
      = smU2FusedLit := by
  kernel_rfl

theorem smU2FusedLit_encodable : encodableLcmd smU2FusedLit = true := by kernel_rfl

theorem smU2FusedLit_bytes : encodeLfundefBytes smU2FusedLit = MpnSubmulU2Shipped.smU2Text := by
  kernel_rfl

/-- **The object bytes of the two-limb `submul_1` program are the literal object.** -/
theorem smU2ObjBytes_eq : submulUObj 2 = some MpnSubmulU2Shipped.smU2Obj := by
  have hl : submulULprog 2 = some (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc smU2Com (submulUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))) := by
    rw [submulULprog, exportAm, submulUProg_two]; rfl
  have hb : (adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc smU2Com (submulUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true)))).lp_funcs
      = [(submulUName 2, { (ComL.toLfundefPhysAbiScalarAcc smU2Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := smU2FusedLit })] := by
    simp only [adcOfFused, AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      smU2PhysAbi_eq, smU2Fused_eq]
  rw [submulUObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, smU2FusedLit_encodable])]
  rw [MpnSubmulU2Shipped.smU2Obj_eq, ← smU2FusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2ExportTerm
