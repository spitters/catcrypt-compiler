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
public import CatCrypt.Crypto.SecureCompilation.Dialects.FrontRoutePlanCarryRt
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `addmul_1` without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.addmulUFObj 4` is the object bytes of the `addmul_1` loop of four limbs per
trip: the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `FuseMulHi.fuseMulHiLprog`, `AdxChainFuse.fuseAdxChain` and the
gated encoder, without `adcOfFused`. This module computes them with the kernel and rewriting only,
as `MpnAddmulU2ExportTerm` does for two limbs, and proves them equal to the literal object
`MpnAddmulU4FShipped.amU4FObj`. With `MpnAddmulU4FBytesValue.am4_halts` and a numeric layout of
`rp`, `up` and the `304` frame bytes this gives the linked theorem.

## Main results

* `amU4FObjBytes_eq`: `MpnFusedUnrollFront.addmulUFObj 4 = some amU4FObj`.
* `amSep4_of_layout`: the word-level separation from an address layout.
* `mpn_addmul_1_u4F_linked_correct`: the linked theorem, for every block count `k`.

Elaborating this module takes about 34 s: the kernel evaluates the front, the exporter, the two
fusions and the encoder on the trip of four limbs (`kernel_rfl`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm
  (scalarAccOfCanon toLfundefPhysAbiScalarAcc_eq_ofCanon stripWidthTag_storeidx aliasStep
   arrChainAlias_eq_foldl)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm (keepB foldl_aliasStep_keep)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectRolledLoop (frontLoopBodyJC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (toNat_slot)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect (inFr_of_slot128)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue

/-! ## 1. The front -/

/-- The carry-selecting front accepts the `addmul_1` trip of four limbs. -/
theorem amU4FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 4)).isSome := by
  kernel_rfl

/-- The jasmin loop body the carry-selecting front emits for the `addmul_1` trip of four limbs. -/
def amU4Update : Com jasminDialect (CryptoToJasminCom.mapCtx Gam)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 4)).get amU4FrontOk

theorem amU4Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (addmulUBody 4) = some amU4Update :=
  (Option.some_get amU4FrontOk).symm

/-- The runtime-trip loop node over `amU4Update`. -/
noncomputable def amU4Com : ComL Γam (mapTy (.sword 64)) :=
  ComL.forLoopNRt amU4Update (.there (.there .here)) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `amU4Com`.** -/
theorem addmulUProg_four : addmulUProg 4 = some amU4Com := by
  unfold addmulUProg amProgOf
  refine Eq.trans
    (Dialects.FrontRoutePlan.compileLoop_carrySelect_runtime_of_front _ _ _ _ _ _ amU4Update_eq) ?_
  rw [amU4Com]

/-! ## 2. The exporter -/

/-- The virtual body of `amU4Com` at the zero seed. -/
def amU4VirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 4],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r9"] "ADD:64" [.reg "L5_r7", .reg "L5_r8"],
      .Lopn [.reg "L5_r10"] "SHL:0:64" [.reg "L5_r9"],
      .Lopn [.reg "L5_r11"] "MOV:64" [.imm 2],
      .Lopn [.reg "L5_r12"] "ADD:64" [.reg "L5_r7", .reg "L5_r11"],
      .Lopn [.reg "L5_r13"] "SHL:0:64" [.reg "L5_r12"],
      .Lopn [.reg "L5_r14"] "MOV:64" [.imm 3],
      .Lopn [.reg "L5_r15"] "ADD:64" [.reg "L5_r7", .reg "L5_r14"],
      .Lopn [.reg "L5_r16"] "SHL:0:64" [.reg "L5_r15"],
      .Lopn [.reg "L5_r17"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r18"] "LOADIDX" [.arrIdx "a0" "L5_r7" 8],
      .Lopn [.reg "L5_r19"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r20"] "LOADIDX" [.arrIdx "a0" "L5_r10" 8],
      .Lopn [.reg "L5_r21"] "LOADIDX" [.arrIdx "a1" "L5_r13" 8],
      .Lopn [.reg "L5_r22"] "LOADIDX" [.arrIdx "a0" "L5_r13" 8],
      .Lopn [.reg "L5_r23"] "LOADIDX" [.arrIdx "a1" "L5_r16" 8],
      .Lopn [.reg "L5_r24"] "LOADIDX" [.arrIdx "a0" "L5_r16" 8],
      .Lopn [.reg "L5_r25"] "MUL:64" [.reg "L5_r17", .reg "a3"],
      .Lopn [.reg "L5_r26"] "SHL:0:64" [.reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "MULXHI:64" [.reg "L5_r17", .reg "a3"],
      .Lopn [.reg "L5_r28"] "SHL:0:64" [.reg "L5_r27"],
      .Lopn [.reg "L5_r29"] "MUL:64" [.reg "L5_r19", .reg "a3"],
      .Lopn [.reg "L5_r30"] "SHL:0:64" [.reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "MULXHI:64" [.reg "L5_r19", .reg "a3"],
      .Lopn [.reg "L5_r32"] "SHL:0:64" [.reg "L5_r31"],
      .Lopn [.reg "L5_r33"] "MUL:64" [.reg "L5_r21", .reg "a3"],
      .Lopn [.reg "L5_r34"] "SHL:0:64" [.reg "L5_r33"],
      .Lopn [.reg "L5_r35"] "MULXHI:64" [.reg "L5_r21", .reg "a3"],
      .Lopn [.reg "L5_r36"] "SHL:0:64" [.reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "MUL:64" [.reg "L5_r23", .reg "a3"],
      .Lopn [.reg "L5_r38"] "SHL:0:64" [.reg "L5_r37"],
      .Lopn [.reg "L5_r39"] "MULXHI:64" [.reg "L5_r23", .reg "a3"],
      .Lopn [.reg "L5_r40"] "SHL:0:64" [.reg "L5_r39"],
      .Lopn [.reg "L5_r41"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r42"] "ADCX:64" [.reg "L5_r26", .reg "r5", .reg "L5_r41"],
      .Lopn [.reg "L5_r43"] "ADCXHI:64" [.reg "L5_r26", .reg "r5", .reg "L5_r41"],
      .Lopn [.reg "L5_r44"] "ADCX:64" [.reg "L5_r30", .reg "L5_r28", .reg "L5_r43"],
      .Lopn [.reg "L5_r45"] "ADCXHI:64" [.reg "L5_r30", .reg "L5_r28", .reg "L5_r43"],
      .Lopn [.reg "L5_r46"] "ADCX:64" [.reg "L5_r34", .reg "L5_r32", .reg "L5_r45"],
      .Lopn [.reg "L5_r47"] "ADCXHI:64" [.reg "L5_r34", .reg "L5_r32", .reg "L5_r45"],
      .Lopn [.reg "L5_r48"] "ADCX:64" [.reg "L5_r38", .reg "L5_r36", .reg "L5_r47"],
      .Lopn [.reg "L5_r49"] "ADCXHI:64" [.reg "L5_r38", .reg "L5_r36", .reg "L5_r47"],
      .Lopn [.reg "L5_r50"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r51"] "ADCX:64" [.reg "L5_r50", .reg "L5_r50", .reg "L5_r49"],
      .Lopn [.reg "L5_r52"] "ADD:64" [.reg "L5_r40", .reg "L5_r51"],
      .Lopn [.reg "L5_r53"] "SHL:0:64" [.reg "L5_r52"],
      .Lopn [.reg "L5_r54"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r55"] "ADCX:64" [.reg "L5_r18", .reg "L5_r42", .reg "L5_r54"],
      .Lopn [.reg "L5_r56"] "ADCXHI:64" [.reg "L5_r18", .reg "L5_r42", .reg "L5_r54"],
      .Lopn [.reg "L5_r57"] "ADCX:64" [.reg "L5_r20", .reg "L5_r44", .reg "L5_r56"],
      .Lopn [.reg "L5_r58"] "ADCXHI:64" [.reg "L5_r20", .reg "L5_r44", .reg "L5_r56"],
      .Lopn [.reg "L5_r59"] "ADCX:64" [.reg "L5_r22", .reg "L5_r46", .reg "L5_r58"],
      .Lopn [.reg "L5_r60"] "ADCXHI:64" [.reg "L5_r22", .reg "L5_r46", .reg "L5_r58"],
      .Lopn [.reg "L5_r61"] "ADCX:64" [.reg "L5_r24", .reg "L5_r48", .reg "L5_r60"],
      .Lopn [.reg "L5_r62"] "ADCXHI:64" [.reg "L5_r24", .reg "L5_r48", .reg "L5_r60"],
      .Lopn [.reg "L5_r63"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r64"] "ADCX:64" [.reg "L5_r63", .reg "L5_r63", .reg "L5_r62"],
      .Lopn [.reg "L5_r65"] "ADD:64" [.reg "L5_r53", .reg "L5_r64"],
      .Lopn [.reg "L5_r66"] "SHL:0:64" [.reg "L5_r65"],
      .Lopn [.reg "L5_r67"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r55"],
      .Lopn [.reg "L5_r68"] "STOREIDX" [.arrIdx "L5_r67" "L5_r10" 8, .reg "L5_r57"],
      .Lopn [.reg "L5_r69"] "STOREIDX" [.arrIdx "L5_r68" "L5_r13" 8, .reg "L5_r59"],
      .Lopn [.reg "L5_r70"] "STOREIDX" [.arrIdx "L5_r69" "L5_r16" 8, .reg "L5_r61"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r66"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU4Virt_eq : (ComL.toLfundef amU4Com mpnSeedImm).lfd_body = amU4VirtLit := by
  kernel_rfl

/-- The four stores of the trip. -/
def amU4Stores : Lcmd :=
  [⟨0, .Lopn [.reg "L5_r67"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r55"]⟩,
   ⟨0, .Lopn [.reg "L5_r68"] "STOREIDX" [.arrIdx "L5_r67" "L5_r10" 8, .reg "L5_r57"]⟩,
   ⟨0, .Lopn [.reg "L5_r69"] "STOREIDX" [.arrIdx "L5_r68" "L5_r13" 8, .reg "L5_r59"]⟩,
   ⟨0, .Lopn [.reg "L5_r70"] "STOREIDX" [.arrIdx "L5_r69" "L5_r16" 8, .reg "L5_r61"]⟩]

theorem amU4Virt_split :
    amU4VirtLit = amU4VirtLit.take 68 ++ amU4Stores ++ amU4VirtLit.drop 72 := by
  kernel_rfl

theorem amU4Virt_take_keep : (amU4VirtLit.take 68).all keepB = true := by kernel_rfl

theorem amU4Virt_drop_keep : (amU4VirtLit.drop 72).all keepB = true := by kernel_rfl

/-- The alias map of the store thread: the four store results resolve to `a0`. -/
theorem amU4Chain_eq :
    arrChainAlias amU4VirtLit
      = (((({} : Std.HashMap String String).insert "L5_r67" "a0").insert "L5_r68" "a0").insert
          "L5_r69" "a0").insert "L5_r70" "a0" := by
  rw [arrChainAlias_eq_foldl, amU4Virt_split, List.foldl_append, List.foldl_append,
    foldl_aliasStep_keep _ amU4Virt_take_keep, foldl_aliasStep_keep _ amU4Virt_drop_keep]
  simp [amU4Stores, aliasStep, isMemStore, stripWidthTag_storeidx]

/-- The renaming of the alias map, without the map. -/
def canonG4 (n : String) : String :=
  if n = "L5_r70" then "a0" else if n = "L5_r69" then "a0" else if n = "L5_r68" then "a0"
    else if n = "L5_r67" then "a0" else n

/-- The operand renaming of the alias map, without the map. -/
def canonOpG4 : LOperand → LOperand
  | .reg n => .reg (canonG4 n)
  | .arrIdx base idx scale => .arrIdx (canonG4 base) (canonG4 idx) scale
  | o => o

theorem canonName4_eq (n : String) :
    canonMemrefName ((((({} : Std.HashMap String String).insert "L5_r67" "a0").insert "L5_r68"
      "a0").insert "L5_r69" "a0").insert "L5_r70" "a0") n = canonG4 n := by
  unfold canonMemrefName canonG4
  by_cases h1 : n = "L5_r70"
  · subst h1; simp
  · by_cases h2 : n = "L5_r69"
    · subst h2; simp [Std.HashMap.getD_insert]
    · by_cases h3 : n = "L5_r68"
      · subst h3; simp [Std.HashMap.getD_insert]
      · by_cases h4 : n = "L5_r67"
        · subst h4; simp [Std.HashMap.getD_insert]
        · simp [Std.HashMap.getD_insert, h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3,
            Ne.symm h4]

theorem canonOp4_eq :
    canonMemrefOperand ((((({} : Std.HashMap String String).insert "L5_r67" "a0").insert "L5_r68"
      "a0").insert "L5_r69" "a0").insert "L5_r70" "a0") = canonOpG4 := by
  funext o
  cases o <;> simp [canonMemrefOperand, canonOpG4, canonName4_eq]

/-- The canonicalised body. -/
def amU4CanonLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 4],
      .Lopn [.reg "L5_r6"] "MUL:64" [.reg "Lidx5", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "L5_r8"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r9"] "ADD:64" [.reg "L5_r7", .reg "L5_r8"],
      .Lopn [.reg "L5_r10"] "SHL:0:64" [.reg "L5_r9"],
      .Lopn [.reg "L5_r11"] "MOV:64" [.imm 2],
      .Lopn [.reg "L5_r12"] "ADD:64" [.reg "L5_r7", .reg "L5_r11"],
      .Lopn [.reg "L5_r13"] "SHL:0:64" [.reg "L5_r12"],
      .Lopn [.reg "L5_r14"] "MOV:64" [.imm 3],
      .Lopn [.reg "L5_r15"] "ADD:64" [.reg "L5_r7", .reg "L5_r14"],
      .Lopn [.reg "L5_r16"] "SHL:0:64" [.reg "L5_r15"],
      .Lopn [.reg "L5_r17"] "LOADIDX" [.arrIdx "a1" "L5_r7" 8],
      .Lopn [.reg "L5_r18"] "LOADIDX" [.arrIdx "a0" "L5_r7" 8],
      .Lopn [.reg "L5_r19"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r20"] "LOADIDX" [.arrIdx "a0" "L5_r10" 8],
      .Lopn [.reg "L5_r21"] "LOADIDX" [.arrIdx "a1" "L5_r13" 8],
      .Lopn [.reg "L5_r22"] "LOADIDX" [.arrIdx "a0" "L5_r13" 8],
      .Lopn [.reg "L5_r23"] "LOADIDX" [.arrIdx "a1" "L5_r16" 8],
      .Lopn [.reg "L5_r24"] "LOADIDX" [.arrIdx "a0" "L5_r16" 8],
      .Lopn [.reg "L5_r25"] "MUL:64" [.reg "L5_r17", .reg "a3"],
      .Lopn [.reg "L5_r26"] "SHL:0:64" [.reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "MULXHI:64" [.reg "L5_r17", .reg "a3"],
      .Lopn [.reg "L5_r28"] "SHL:0:64" [.reg "L5_r27"],
      .Lopn [.reg "L5_r29"] "MUL:64" [.reg "L5_r19", .reg "a3"],
      .Lopn [.reg "L5_r30"] "SHL:0:64" [.reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "MULXHI:64" [.reg "L5_r19", .reg "a3"],
      .Lopn [.reg "L5_r32"] "SHL:0:64" [.reg "L5_r31"],
      .Lopn [.reg "L5_r33"] "MUL:64" [.reg "L5_r21", .reg "a3"],
      .Lopn [.reg "L5_r34"] "SHL:0:64" [.reg "L5_r33"],
      .Lopn [.reg "L5_r35"] "MULXHI:64" [.reg "L5_r21", .reg "a3"],
      .Lopn [.reg "L5_r36"] "SHL:0:64" [.reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "MUL:64" [.reg "L5_r23", .reg "a3"],
      .Lopn [.reg "L5_r38"] "SHL:0:64" [.reg "L5_r37"],
      .Lopn [.reg "L5_r39"] "MULXHI:64" [.reg "L5_r23", .reg "a3"],
      .Lopn [.reg "L5_r40"] "SHL:0:64" [.reg "L5_r39"],
      .Lopn [.reg "L5_r41"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r42"] "ADCX:64" [.reg "L5_r26", .reg "r5", .reg "L5_r41"],
      .Lopn [.reg "L5_r43"] "ADCXHI:64" [.reg "L5_r26", .reg "r5", .reg "L5_r41"],
      .Lopn [.reg "L5_r44"] "ADCX:64" [.reg "L5_r30", .reg "L5_r28", .reg "L5_r43"],
      .Lopn [.reg "L5_r45"] "ADCXHI:64" [.reg "L5_r30", .reg "L5_r28", .reg "L5_r43"],
      .Lopn [.reg "L5_r46"] "ADCX:64" [.reg "L5_r34", .reg "L5_r32", .reg "L5_r45"],
      .Lopn [.reg "L5_r47"] "ADCXHI:64" [.reg "L5_r34", .reg "L5_r32", .reg "L5_r45"],
      .Lopn [.reg "L5_r48"] "ADCX:64" [.reg "L5_r38", .reg "L5_r36", .reg "L5_r47"],
      .Lopn [.reg "L5_r49"] "ADCXHI:64" [.reg "L5_r38", .reg "L5_r36", .reg "L5_r47"],
      .Lopn [.reg "L5_r50"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r51"] "ADCX:64" [.reg "L5_r50", .reg "L5_r50", .reg "L5_r49"],
      .Lopn [.reg "L5_r52"] "ADD:64" [.reg "L5_r40", .reg "L5_r51"],
      .Lopn [.reg "L5_r53"] "SHL:0:64" [.reg "L5_r52"],
      .Lopn [.reg "L5_r54"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r55"] "ADCX:64" [.reg "L5_r18", .reg "L5_r42", .reg "L5_r54"],
      .Lopn [.reg "L5_r56"] "ADCXHI:64" [.reg "L5_r18", .reg "L5_r42", .reg "L5_r54"],
      .Lopn [.reg "L5_r57"] "ADCX:64" [.reg "L5_r20", .reg "L5_r44", .reg "L5_r56"],
      .Lopn [.reg "L5_r58"] "ADCXHI:64" [.reg "L5_r20", .reg "L5_r44", .reg "L5_r56"],
      .Lopn [.reg "L5_r59"] "ADCX:64" [.reg "L5_r22", .reg "L5_r46", .reg "L5_r58"],
      .Lopn [.reg "L5_r60"] "ADCXHI:64" [.reg "L5_r22", .reg "L5_r46", .reg "L5_r58"],
      .Lopn [.reg "L5_r61"] "ADCX:64" [.reg "L5_r24", .reg "L5_r48", .reg "L5_r60"],
      .Lopn [.reg "L5_r62"] "ADCXHI:64" [.reg "L5_r24", .reg "L5_r48", .reg "L5_r60"],
      .Lopn [.reg "L5_r63"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r64"] "ADCX:64" [.reg "L5_r63", .reg "L5_r63", .reg "L5_r62"],
      .Lopn [.reg "L5_r65"] "ADD:64" [.reg "L5_r53", .reg "L5_r64"],
      .Lopn [.reg "L5_r66"] "SHL:0:64" [.reg "L5_r65"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r55"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r10" 8, .reg "L5_r57"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r13" 8, .reg "L5_r59"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r16" 8, .reg "L5_r61"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r66"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU4CanonG_eq : amU4VirtLit.map (fun i =>
    match i.li_i with
    | .Lopn dsts opn srcs => ⟨i.li_ii, .Lopn (dsts.map canonOpG4) opn (srcs.map canonOpG4)⟩
    | _ => i) = amU4CanonLit := by
  kernel_rfl

theorem amU4Canon_eq : canonicalizeMemrefThread amU4VirtLit = amU4CanonLit := by
  unfold canonicalizeMemrefThread
  rw [amU4Chain_eq]
  dsimp only
  rw [canonOp4_eq]
  simp only [Std.HashMap.isEmpty_insert, Bool.false_eq_true, ↓reduceIte]
  exact amU4CanonG_eq

/-- The physical body of the export. -/
def amU4PhysLit : Lcmd := ([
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
      .Lopn [.reg "k.9"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "RDI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.1"] "MOV:64" [.imm 0],
      .Lopn [.reg "k.0"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 4],
      .Lopn [.reg "R9"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R9"] "MUL:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.10"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.7"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 2],
      .Lopn [.reg "R11"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R11"] "ADD:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.6"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 3],
      .Lopn [.reg "R12"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R12"] "ADD:64" [.reg "R12", .reg "R11"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.4"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.8"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.7"],
      .Lopn [.reg "RBP"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.7"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "RAX"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.5"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "R12", .reg "RDI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "R13"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "RBP", .reg "RDI"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "RAX", .reg "RDI"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "R11", .reg "RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.11"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV^1" [.imm 0],
      .Lopn [.reg "k.12"] "ADCX:64" [.reg "R9", .reg "k.1", .reg "R10"],
      .Lopn [.reg "R11"] "ADCXHI:64" [.reg "R9", .reg "k.1", .reg "R10"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R13", .reg "R12", .reg "R11"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "R13", .reg "R12", .reg "R11"],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "RCX", .reg "RBP", .reg "R10"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "RCX", .reg "RBP", .reg "R10"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RSI", .reg "RAX", .reg "R12"],
      .Lopn [.reg "RBP"] "ADCXHI:64" [.reg "RSI", .reg "RAX", .reg "R12"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RSI"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "RBP"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "k.11"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "k.8", .reg "k.12", .reg "RAX"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "k.8", .reg "k.12", .reg "RAX"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.2", .reg "R9", .reg "R10"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "k.2", .reg "R9", .reg "R10"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "k.3", .reg "R11", .reg "R12"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "k.3", .reg "R11", .reg "R12"],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "k.5", .reg "RCX", .reg "R10"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "k.5", .reg "RCX", .reg "R10"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "R12"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.7"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "R11"],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.9"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RBX"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RAX"] "MOVQ" [.reg "k.1"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU4ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef amU4Com mpnSeedImm) amU4CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = amU4PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `amU4PhysLit`. -/
theorem amU4PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc amU4Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = amU4PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, amU4Virt_eq, amU4Canon_eq]
  exact amU4ScalarAccOfCanon_eq

/-! ## 3. The fused chains and the bytes -/

/-- The physical body after the `mulx` fusion and the chain fusion. -/
def amU4FFusedLit : Lcmd := ([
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
      .Lopn [.reg "k.9"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "RDI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.1"] "MOV:64" [.imm 0],
      .Lopn [.reg "k.0"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 4],
      .Lopn [.reg "R9"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R9"] "MUL:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.10"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.7"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 2],
      .Lopn [.reg "R11"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R11"] "ADD:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.6"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R11"] "MOV:64" [.imm 3],
      .Lopn [.reg "R12"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R12"] "ADD:64" [.reg "R12", .reg "R11"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.4"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.8"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.7"],
      .Lopn [.reg "RBP"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.7"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "RAX"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.5"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "R13"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "RDI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "RDI"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.11"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV^1" [.imm 0],
      .Lopn [.reg "k.12"] "ADCX:64" [.reg "R9", .reg "k.1", .reg "R10"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R13", .reg "R12", .reg "__cfflag"],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "RCX", .reg "RBP", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RSI", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RSI"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "k.11"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "k.8", .reg "k.12", .reg "RAX"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.2", .reg "R9", .reg "__cfflag"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "k.3", .reg "R11", .reg "__cfflag"],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "k.5", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.7"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "R11"],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.9"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RBX"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lopn [.reg "RAX"] "MOVQ" [.reg "k.1"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RBX"],
      .Lopn [.reg "RBP"] "MOVQ" [.reg "qsave.RBP"],
      .Lopn [.reg "R12"] "MOVQ" [.reg "qsave.R12"],
      .Lopn [.reg "R13"] "MOVQ" [.reg "qsave.R13"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.R14"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R15"],
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amU4FFused_eq :
    AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody amU4PhysLit true) = amU4FFusedLit := by
  kernel_rfl

theorem amU4FFusedLit_encodable : encodableLcmd amU4FFusedLit = true := by kernel_rfl

theorem amU4FFusedLit_bytes : encodeLfundefBytes amU4FFusedLit = amU4FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem amU4FObjBytes_eq : MpnFusedUnrollFront.addmulUFObj 4 = some amU4FObj := by
  have hl : MpnFusedUnrollFront.addmulULprogF 4 = some (AdxChainFuse.fuseAdxChain
      (FuseMulHi.fuseMulHiLprog (ComL.toLprogPhysAbiScalarAcc amU4Com (addmulUName 4)
        (fun _ => none) mpnSeedImm gmpAbiArgs [64, 64, 64, 64]) (saveRdx := true))) := by
    rw [MpnFusedUnrollFront.addmulULprogF, MpnFusedUnrollFront.exportAmF, addmulUProg_four]; rfl
  have hb : (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU4Com (addmulUName 4) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true))).lp_funcs
      = [(addmulUName 4, { (ComL.toLfundefPhysAbiScalarAcc amU4Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := amU4FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      amU4PhysAbi_eq, amU4FFused_eq]
  rw [MpnFusedUnrollFront.addmulUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, amU4FFusedLit_encodable])]
  rw [amU4FObj_eq, ← amU4FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 4. Layout and the linked theorem -/

/-- **A layout of the arguments.** With the entry stack pointer `E`: the `n` words of `rp` and
    `up` and the `304` bytes below `E` lie in the address space without wrapping; the words of
    `rp` and `up` are disjoint from each other and from the frame. -/
structure AMLayout4 (E RP UP : BitVec 64) (n : Nat) : Prop where
  rpFit : RP.toNat + 8 * n < 2 ^ 64
  upFit : UP.toNat + 8 * n < 2 ^ 64
  frFit : 304 ≤ E.toNat
  rpUp : RP.toNat + 8 * n ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat
  rpFr : RP.toNat + 8 * n ≤ E.toNat - 304 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * n ≤ E.toNat - 304 ∨ E.toNat ≤ UP.toNat

theorem amOffs4_range : ∀ o ∈ amOffs4, -128 ≤ o ∧ o ≤ 168 := by decide

/-- **`AMSep4` from a layout** (frame base `E - 176`, `304` frame bytes). -/
theorem amSep4_of_layout {E RP UP : BitVec 64} {n : Nat} (h : AMLayout4 E RP UP n) :
    AMSep4 (at' E (-176)) RP UP n := by
  have hr := h.rpFit
  have hu := h.upFit
  have hf := h.frFit
  have hE := E.isLt
  have hru := h.rpUp
  have hrf := h.rpFr
  have huf := h.upFr
  have hsl : ∀ o ∈ amOffs4,
      ((at' (at' E (-176)) o).toNat : Int) = E.toNat - 176 + o ∧ -128 ≤ o ∧ o ≤ 168 := by
    intro o ho
    have := amOffs4_range o ho
    exact ⟨toNat_slot E 176 304 hf o (by omega) (by omega), this⟩
  refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i j hi hj hij
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix RP j (by omega)] <;> omega
  · intro i hi o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix RP i (by omega)]) <;> omega
  · intro i j hi hj
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix UP j (by omega)] <;> omega
  · intro j hj o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix UP j (by omega)]) <;> omega
  · intro o ho x hx
    have := amOffs4_range o ho
    exact inFr_of_slot128 _ x o 304 (by omega) (by decide) hx

/-- **The four-limb `addmul_1` without the `ADC` rewrite, from the object list**, in the form of
    `MpnAddmulU2LinkedCorrect.mpn_addmul_1_u2_linked_correct`, about the object of
    `MpnFusedUnrollFront.addmulULprogF 4`: the object is the ELF wrapping of `amU4FText`, whose
    bytes decode to `amU4FDec`; from every entry state with `rp`, `up`, the block count `k` and
    `v` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and a layout of the `4k` words and the `304` frame
    bytes, the machine halts with `value(rp'[0..4k)) + %rax · 2^(64·4k) = value(rp[0..4k)) +
    value(up[0..4k)) · v`, `%rsp` and the callee-saved registers restored, and every byte outside
    the frame and the `4k` words of `rp` kept. -/
theorem mpn_addmul_1_u4F_linked_correct :
    MpnFusedUnrollFront.addmulUFObj 4 = some amU4FObj
    ∧ amU4FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u4_loop_owned", text := amU4FText }]
    ∧ decodeLprog amU4FText = some amU4FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout4 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (4 * k) →
      ∃ s', Halts aMachine amU4FDec 0 s0 s'
        ∧ bignumVal ((List.range (4 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (4 * k)
          = bignumVal ((List.range (4 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (4 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (4 * k) s0.mem s'.mem := by
  refine ⟨amU4FObjBytes_eq, amU4FObj_eq, amU4FText_decode, ?_⟩
  intro s0 k hrdx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := am4_halts s0 k hrdx (amSep4_of_layout hL)
  obtain ⟨-, hv⟩ := am4Fold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 k
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ (4 * k) hw, hax, hv]
  simp

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FLinkedCorrect
