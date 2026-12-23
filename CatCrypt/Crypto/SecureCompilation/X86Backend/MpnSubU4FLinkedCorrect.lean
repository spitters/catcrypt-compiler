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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `sub_n` without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.subUFObj 4` is the object bytes of the `sub_n` loop of four limbs per trip:
the carry-selecting front, the scalar-accumulator export (`ComL.toLprogPhysAbiScalarAcc`),
`AdxChainFuse.fuseAdxChain` and the gated encoder, without `adcOfFused`. This module computes
them with the kernel and rewriting only, as `MpnAddU4FLinkedCorrect` does for `add_n`, and
proves them equal to the literal object `MpnSubU4FShipped.subU4FObj`. With
`MpnSubU4FBytesValue.sb4_halts` and run 1's layout `MpnAddSubBytesCorrect.ArgLayout` (`160`
frame bytes) this gives the linked theorem.

## Main results

* `subU4FObjBytes_eq`: `MpnFusedUnrollFront.subUFObj 4 = some subU4FObj`.
* `subSep4_of_layout`: the word-level separation from an address layout.
* `mpn_sub_n_u4F_linked_correct`: the linked theorem, for every block count `k`.

Elaborating this module takes about 24 s: the kernel evaluates the front, the exporter, the
fusion and the encoder on the trip of four limbs (`kernel_rfl`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (ΓouterCarry mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddCarryFrontPrototype (vmBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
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
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect
  (ArgLayout toNat_slot inFr_of_slot)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FBytesValue

/-! ## 1. The front -/

/-- The carry-selecting front accepts the `sub_n` trip of four limbs. -/
theorem subU4FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 4)).isSome := by
  kernel_rfl

/-- The jasmin loop body the carry-selecting front emits for the `sub_n` trip of four limbs. -/
def subU4Update : Com jasminDialect (CryptoToJasminCom.mapCtx MpnAddCarryFrontPrototype.Γbody)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 4)).get subU4FrontOk

theorem subU4Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmBody "cy" (subUBody 4) = some subU4Update :=
  (Option.some_get subU4FrontOk).symm

/-- The runtime-trip loop node over `subU4Update`. -/
noncomputable def subU4Com : ComL ΓouterCarry (mapTy (.sword 64)) :=
  ComL.forLoopNRt subU4Update (.there .here) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there (.there .here))
        (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `subU4Com`.** -/
theorem subUProg_four : subUProg 4 = some subU4Com := by
  unfold subUProg MpnAddNAdxRolledFrontEmit.adxRollProgOf
  refine Eq.trans
    (Dialects.FrontRoutePlan.compileLoop_carrySelect_runtime_of_front _ _ _ _ _ _ subU4Update_eq) ?_
  rw [subU4Com]

/-! ## 2. The exporter -/

/-- The virtual body of `subU4Com` at the zero seed. -/
def subU4VirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a3"],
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
      .Lopn [.reg "L5_r18"] "LOADIDX" [.arrIdx "a2" "L5_r7" 8],
      .Lopn [.reg "L5_r19"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r20"] "LOADIDX" [.arrIdx "a2" "L5_r10" 8],
      .Lopn [.reg "L5_r21"] "LOADIDX" [.arrIdx "a1" "L5_r13" 8],
      .Lopn [.reg "L5_r22"] "LOADIDX" [.arrIdx "a2" "L5_r13" 8],
      .Lopn [.reg "L5_r23"] "LOADIDX" [.arrIdx "a1" "L5_r16" 8],
      .Lopn [.reg "L5_r24"] "LOADIDX" [.arrIdx "a2" "L5_r16" 8],
      .Lopn [.reg "L5_r25"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r26"] "XOR:64" [.reg "L5_r18", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "SHL:0:64" [.reg "L5_r26"],
      .Lopn [.reg "L5_r28"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r29"] "XOR:64" [.reg "L5_r20", .reg "L5_r28"],
      .Lopn [.reg "L5_r30"] "SHL:0:64" [.reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r32"] "XOR:64" [.reg "L5_r22", .reg "L5_r31"],
      .Lopn [.reg "L5_r33"] "SHL:0:64" [.reg "L5_r32"],
      .Lopn [.reg "L5_r34"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r35"] "XOR:64" [.reg "L5_r24", .reg "L5_r34"],
      .Lopn [.reg "L5_r36"] "SHL:0:64" [.reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r38"] "SUB:64" [.reg "L5_r37", .reg "r5"],
      .Lopn [.reg "L5_r39"] "SHL:0:64" [.reg "L5_r38"],
      .Lopn [.reg "L5_r40"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r41"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r42"] "ADCX:64" [.reg "L5_r39", .reg "L5_r40", .reg "L5_r41"],
      .Lopn [.reg "L5_r43"] "ADCXHI:64" [.reg "L5_r39", .reg "L5_r40", .reg "L5_r41"],
      .Lopn [.reg "L5_r44"] "ADCX:64" [.reg "L5_r17", .reg "L5_r27", .reg "L5_r43"],
      .Lopn [.reg "L5_r45"] "ADCXHI:64" [.reg "L5_r17", .reg "L5_r27", .reg "L5_r43"],
      .Lopn [.reg "L5_r46"] "ADCX:64" [.reg "L5_r19", .reg "L5_r30", .reg "L5_r45"],
      .Lopn [.reg "L5_r47"] "ADCXHI:64" [.reg "L5_r19", .reg "L5_r30", .reg "L5_r45"],
      .Lopn [.reg "L5_r48"] "ADCX:64" [.reg "L5_r21", .reg "L5_r33", .reg "L5_r47"],
      .Lopn [.reg "L5_r49"] "ADCXHI:64" [.reg "L5_r21", .reg "L5_r33", .reg "L5_r47"],
      .Lopn [.reg "L5_r50"] "ADCX:64" [.reg "L5_r23", .reg "L5_r36", .reg "L5_r49"],
      .Lopn [.reg "L5_r51"] "ADCXHI:64" [.reg "L5_r23", .reg "L5_r36", .reg "L5_r49"],
      .Lopn [.reg "L5_r52"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r53"] "ADCX:64" [.reg "L5_r52", .reg "L5_r52", .reg "L5_r51"],
      .Lopn [.reg "L5_r54"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r55"] "SUB:64" [.reg "L5_r54", .reg "L5_r53"],
      .Lopn [.reg "L5_r56"] "SHL:0:64" [.reg "L5_r55"],
      .Lopn [.reg "L5_r57"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r44"],
      .Lopn [.reg "L5_r58"] "STOREIDX" [.arrIdx "L5_r57" "L5_r10" 8, .reg "L5_r46"],
      .Lopn [.reg "L5_r59"] "STOREIDX" [.arrIdx "L5_r58" "L5_r13" 8, .reg "L5_r48"],
      .Lopn [.reg "L5_r60"] "STOREIDX" [.arrIdx "L5_r59" "L5_r16" 8, .reg "L5_r50"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r56"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU4Virt_eq : (ComL.toLfundef subU4Com mpnSeedImm).lfd_body = subU4VirtLit := by
  kernel_rfl

/-- The four stores of the trip. -/
def subU4Stores : Lcmd :=
  [⟨0, .Lopn [.reg "L5_r57"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r44"]⟩,
   ⟨0, .Lopn [.reg "L5_r58"] "STOREIDX" [.arrIdx "L5_r57" "L5_r10" 8, .reg "L5_r46"]⟩,
   ⟨0, .Lopn [.reg "L5_r59"] "STOREIDX" [.arrIdx "L5_r58" "L5_r13" 8, .reg "L5_r48"]⟩,
   ⟨0, .Lopn [.reg "L5_r60"] "STOREIDX" [.arrIdx "L5_r59" "L5_r16" 8, .reg "L5_r50"]⟩]

theorem subU4Virt_split :
    subU4VirtLit = subU4VirtLit.take 58 ++ subU4Stores ++ subU4VirtLit.drop 62 := by
  kernel_rfl

theorem subU4Virt_take_keep : (subU4VirtLit.take 58).all keepB = true := by kernel_rfl

theorem subU4Virt_drop_keep : (subU4VirtLit.drop 62).all keepB = true := by kernel_rfl

/-- The alias map of the store thread: the four store results resolve to `a0`. -/
theorem subU4Chain_eq :
    arrChainAlias subU4VirtLit
      = (((({} : Std.HashMap String String).insert "L5_r57" "a0").insert "L5_r58" "a0").insert
          "L5_r59" "a0").insert "L5_r60" "a0" := by
  rw [arrChainAlias_eq_foldl, subU4Virt_split, List.foldl_append, List.foldl_append,
    foldl_aliasStep_keep _ subU4Virt_take_keep, foldl_aliasStep_keep _ subU4Virt_drop_keep]
  simp [subU4Stores, aliasStep, isMemStore, stripWidthTag_storeidx]

/-- The renaming of the alias map, without the map. -/
def canonG4 (n : String) : String :=
  if n = "L5_r60" then "a0" else if n = "L5_r59" then "a0" else if n = "L5_r58" then "a0"
    else if n = "L5_r57" then "a0" else n

/-- The operand renaming of the alias map, without the map. -/
def canonOpG4 : LOperand → LOperand
  | .reg n => .reg (canonG4 n)
  | .arrIdx base idx scale => .arrIdx (canonG4 base) (canonG4 idx) scale
  | o => o

theorem canonName4_eq (n : String) :
    canonMemrefName ((((({} : Std.HashMap String String).insert "L5_r57" "a0").insert "L5_r58"
      "a0").insert "L5_r59" "a0").insert "L5_r60" "a0") n = canonG4 n := by
  unfold canonMemrefName canonG4
  by_cases h1 : n = "L5_r60"
  · subst h1; simp
  · by_cases h2 : n = "L5_r59"
    · subst h2; simp [Std.HashMap.getD_insert]
    · by_cases h3 : n = "L5_r58"
      · subst h3; simp [Std.HashMap.getD_insert]
      · by_cases h4 : n = "L5_r57"
        · subst h4; simp [Std.HashMap.getD_insert]
        · simp [Std.HashMap.getD_insert, h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3,
            Ne.symm h4]

theorem canonOp4_eq :
    canonMemrefOperand ((((({} : Std.HashMap String String).insert "L5_r57" "a0").insert "L5_r58"
      "a0").insert "L5_r59" "a0").insert "L5_r60" "a0") = canonOpG4 := by
  funext o
  cases o <;> simp [canonMemrefOperand, canonOpG4, canonName4_eq]

/-- The canonicalised body. -/
def subU4CanonLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a3"],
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
      .Lopn [.reg "L5_r18"] "LOADIDX" [.arrIdx "a2" "L5_r7" 8],
      .Lopn [.reg "L5_r19"] "LOADIDX" [.arrIdx "a1" "L5_r10" 8],
      .Lopn [.reg "L5_r20"] "LOADIDX" [.arrIdx "a2" "L5_r10" 8],
      .Lopn [.reg "L5_r21"] "LOADIDX" [.arrIdx "a1" "L5_r13" 8],
      .Lopn [.reg "L5_r22"] "LOADIDX" [.arrIdx "a2" "L5_r13" 8],
      .Lopn [.reg "L5_r23"] "LOADIDX" [.arrIdx "a1" "L5_r16" 8],
      .Lopn [.reg "L5_r24"] "LOADIDX" [.arrIdx "a2" "L5_r16" 8],
      .Lopn [.reg "L5_r25"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r26"] "XOR:64" [.reg "L5_r18", .reg "L5_r25"],
      .Lopn [.reg "L5_r27"] "SHL:0:64" [.reg "L5_r26"],
      .Lopn [.reg "L5_r28"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r29"] "XOR:64" [.reg "L5_r20", .reg "L5_r28"],
      .Lopn [.reg "L5_r30"] "SHL:0:64" [.reg "L5_r29"],
      .Lopn [.reg "L5_r31"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r32"] "XOR:64" [.reg "L5_r22", .reg "L5_r31"],
      .Lopn [.reg "L5_r33"] "SHL:0:64" [.reg "L5_r32"],
      .Lopn [.reg "L5_r34"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r35"] "XOR:64" [.reg "L5_r24", .reg "L5_r34"],
      .Lopn [.reg "L5_r36"] "SHL:0:64" [.reg "L5_r35"],
      .Lopn [.reg "L5_r37"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r38"] "SUB:64" [.reg "L5_r37", .reg "r5"],
      .Lopn [.reg "L5_r39"] "SHL:0:64" [.reg "L5_r38"],
      .Lopn [.reg "L5_r40"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r41"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r42"] "ADCX:64" [.reg "L5_r39", .reg "L5_r40", .reg "L5_r41"],
      .Lopn [.reg "L5_r43"] "ADCXHI:64" [.reg "L5_r39", .reg "L5_r40", .reg "L5_r41"],
      .Lopn [.reg "L5_r44"] "ADCX:64" [.reg "L5_r17", .reg "L5_r27", .reg "L5_r43"],
      .Lopn [.reg "L5_r45"] "ADCXHI:64" [.reg "L5_r17", .reg "L5_r27", .reg "L5_r43"],
      .Lopn [.reg "L5_r46"] "ADCX:64" [.reg "L5_r19", .reg "L5_r30", .reg "L5_r45"],
      .Lopn [.reg "L5_r47"] "ADCXHI:64" [.reg "L5_r19", .reg "L5_r30", .reg "L5_r45"],
      .Lopn [.reg "L5_r48"] "ADCX:64" [.reg "L5_r21", .reg "L5_r33", .reg "L5_r47"],
      .Lopn [.reg "L5_r49"] "ADCXHI:64" [.reg "L5_r21", .reg "L5_r33", .reg "L5_r47"],
      .Lopn [.reg "L5_r50"] "ADCX:64" [.reg "L5_r23", .reg "L5_r36", .reg "L5_r49"],
      .Lopn [.reg "L5_r51"] "ADCXHI:64" [.reg "L5_r23", .reg "L5_r36", .reg "L5_r49"],
      .Lopn [.reg "L5_r52"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r53"] "ADCX:64" [.reg "L5_r52", .reg "L5_r52", .reg "L5_r51"],
      .Lopn [.reg "L5_r54"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r55"] "SUB:64" [.reg "L5_r54", .reg "L5_r53"],
      .Lopn [.reg "L5_r56"] "SHL:0:64" [.reg "L5_r55"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r44"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r10" 8, .reg "L5_r46"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r13" 8, .reg "L5_r48"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r16" 8, .reg "L5_r50"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r56"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem subU4CanonG_eq : subU4VirtLit.map (fun i =>
    match i.li_i with
    | .Lopn dsts opn srcs => ⟨i.li_ii, .Lopn (dsts.map canonOpG4) opn (srcs.map canonOpG4)⟩
    | _ => i) = subU4CanonLit := by
  kernel_rfl

theorem subU4Canon_eq : canonicalizeMemrefThread subU4VirtLit = subU4CanonLit := by
  unfold canonicalizeMemrefThread
  rw [subU4Chain_eq]
  dsimp only
  rw [canonOp4_eq]
  simp only [Std.HashMap.isEmpty_insert, Bool.false_eq_true, ↓reduceIte]
  exact subU4CanonG_eq

/-- The physical body of the export. -/
def subU4PhysLit : Lcmd := ([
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
      .Lopn [.reg "k.8"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "k.7"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.0"] "MOV:64" [.imm 0],
      .Lopn [.reg "k.1"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 4],
      .Lopn [.reg "R8"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R8"] "MUL:64" [.reg "R8", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R8"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "R8"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.5"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 2],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.4"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 3],
      .Lopn [.reg "R11"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R11"] "ADD:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "R13"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "RAX"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.6"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R8"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RDI"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RDI"] "XOR:64" [.reg "RDI", .reg "R8"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "RDI"],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "RDI"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "RDI"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 1],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R12"] "SUB:64" [.reg "R12", .reg "R15"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RDX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R10", .reg "R12", .reg "RDX"],
      .Lopn [.reg "RCX"] "ADCXHI:64" [.reg "R10", .reg "R12", .reg "RDX"],
      .Lopn [.reg "RDX"] "ADCX:64" [.reg "R11", .reg "R8", .reg "RCX"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "R11", .reg "R8", .reg "RCX"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R13", .reg "RAX", .reg "R10"],
      .Lopn [.reg "R8"] "ADCXHI:64" [.reg "R13", .reg "RAX", .reg "R10"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.6", .reg "RDI", .reg "R8"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "k.6", .reg "RDI", .reg "R8"],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "k.3", .reg "R9", .reg "R10"],
      .Lopn [.reg "R8"] "ADCXHI:64" [.reg "k.3", .reg "R9", .reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R9", .reg "R9", .reg "R8"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R9"] "SUB:64" [.reg "R9", .reg "R10"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RDX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RDI"],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "RBP"] "SUB:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.8"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.7"],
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

theorem subU4ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef subU4Com mpnSeedImm) subU4CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = subU4PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `subU4PhysLit`. -/
theorem subU4PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc subU4Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = subU4PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, subU4Virt_eq, subU4Canon_eq]
  exact subU4ScalarAccOfCanon_eq

/-! ## 3. The fused chains and the bytes -/

/-- The physical body after the chain fusion. -/
def subU4FFusedLit : Lcmd := ([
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
      .Lopn [.reg "k.8"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "k.7"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RSI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.0"] "MOV:64" [.imm 0],
      .Lopn [.reg "k.1"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "RSI"] "MOV:64" [.imm 4],
      .Lopn [.reg "R8"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R8"] "MUL:64" [.reg "R8", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R8"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "R8"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.5"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 2],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.4"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 3],
      .Lopn [.reg "R11"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R11"] "ADD:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R11"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R12"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "R13"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "RAX"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.6"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "R10"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R8"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RDI"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RDI"] "XOR:64" [.reg "RDI", .reg "R8"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "RDI"],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "RDI"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "RDI"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "RDI"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 1],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R12"] "SUB:64" [.reg "R12", .reg "R15"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RDX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R10", .reg "R12", .reg "RDX"],
      .Lopn [.reg "RDX"] "ADCX:64" [.reg "R11", .reg "R8", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R13", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.6", .reg "RDI", .reg "__cfflag"],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "k.3", .reg "R9", .reg "__cfflag"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R9", .reg "R9", .reg "__cfflag"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 1],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R9"] "SUB:64" [.reg "R9", .reg "R10"],
      .Lopn [.reg "R8"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RDX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RDI"],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "R8"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "RBP"] "SUB:64" [.reg "RBP", .imm 1],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.8"],
      .Lopn [.reg "RBP"] "CMP:64" [.reg "RBP", .reg "k.7"],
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

theorem subU4FFused_eq :
    AdxChainFuse.fuseAdxChainBody subU4PhysLit = subU4FFusedLit := by
  kernel_rfl

theorem subU4FFusedLit_encodable : encodableLcmd subU4FFusedLit = true := by kernel_rfl

theorem subU4FFusedLit_bytes : encodeLfundefBytes subU4FFusedLit = subU4FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem subU4FObjBytes_eq : MpnFusedUnrollFront.subUFObj 4 = some subU4FObj := by
  have hl : MpnFusedUnrollFront.subULprogF 4 = some (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU4Com (subUName 4) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64])) := by
    rw [MpnFusedUnrollFront.subULprogF, MpnFusedUnrollFront.exportUF, subUProg_four]; rfl
  have hb : (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU4Com (subUName 4) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64])).lp_funcs
      = [(subUName 4, { (ComL.toLfundefPhysAbiScalarAcc subU4Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := subU4FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil, subU4PhysAbi_eq, subU4FFused_eq]
  rw [MpnFusedUnrollFront.subUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, subU4FFusedLit_encodable])]
  rw [subU4FObj_eq, ← subU4FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 4. Layout and the linked theorem -/

theorem subOffs4_range : ∀ o ∈ subOffs4, -16 ≤ o ∧ o ≤ 136 := by decide

/-- **`SubSep4` from a layout** (frame base `E - 144`, `160` frame bytes). -/
theorem subSep4_of_layout {E RP AP BP : BitVec 64} {n : Nat} (h : ArgLayout 160 E RP AP BP n) :
    SubSep4 (at' E (-144)) RP AP BP n := by
  have hr := h.rpFit
  have ha := h.apFit
  have hb := h.bpFit
  have hf := h.frFit
  have hE := E.isLt
  have hra := h.rpAp
  have hrb := h.rpBp
  have hrf := h.rpFr
  have haf := h.apFr
  have hbf := h.bpFr
  have hsl : ∀ o ∈ subOffs4,
      ((at' (at' E (-144)) o).toNat : Int) = E.toNat - 144 + o ∧ -16 ≤ o ∧ o ≤ 136 := by
    intro o ho
    have := subOffs4_range o ho
    exact ⟨toNat_slot E 144 160 hf o (by omega) (by omega), this⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i j hi hj hij
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix RP j (by omega)] <;> omega
  · intro i hi o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix RP i (by omega)]) <;> omega
  · intro i j hij hj
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix AP j (by omega)] <;> omega
  · intro i j hij hj
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix BP j (by omega)] <;> omega
  · intro j hj o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix AP j (by omega)]) <;> omega
  · intro j hj o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix BP j (by omega)]) <;> omega
  · intro o ho x hx
    have := subOffs4_range o ho
    exact inFr_of_slot _ x o 160 (by omega) (by decide) hx

/-- **The four-limb `sub_n` without the `ADC` rewrite, from the object list**, in the form of
    `MpnSubU2LinkedCorrect.mpn_sub_n_u2_linked_correct`, about the object of
    `MpnFusedUnrollFront.subULprogF 4`: the object is the ELF wrapping of `subU4FText`, whose bytes
    decode to `subU4FDec`; from every entry state with `rp`, `ap`, `bp` and the block count `k` in
    `%rdi`, `%rsi`, `%rdx`, `%rcx` and a layout of the `4k` words and the `160` frame bytes, the
    machine halts with `value(rp'[0..4k)) + value(bp[0..4k)) = value(ap[0..4k)) +
    %rax · 2^(64·4k)`, `%rax ≤ 1`, `%rsp` and the callee-saved registers restored, and every byte
    outside the frame and the `4k` words of `rp` kept. -/
theorem mpn_sub_n_u4F_linked_correct :
    MpnFusedUnrollFront.subUFObj 4 = some subU4FObj
    ∧ subU4FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u4_loop_owned", text := subU4FText }]
    ∧ decodeLprog subU4FText = some subU4FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rcx" = BitVec.ofNat 64 k →
      ArgLayout 160 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") (4 * k) →
      ∃ s', Halts aMachine subU4FDec 0 s0 s'
        ∧ bignumVal ((List.range (4 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (4 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range (4 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (4 * k)
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ KeepsB (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (4 * k) s0.mem s'.mem := by
  refine ⟨subU4FObjBytes_eq, subU4FObj_eq, subU4FText_decode, ?_⟩
  intro s0 k hrcx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := sb4_halts s0 k hrcx (subSep4_of_layout hL)
  obtain ⟨-, hv, hc⟩ := sb4Fold_val (wordsOf s0.mem (s0.regs "%rsi"))
    (wordsOf s0.mem (s0.regs "%rdx")) (wordsOf s0.mem (s0.regs "%rdi")) 0#64 (by decide) k
  refine ⟨s', hh, ?_, by rw [hax]; exact hc, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ (4 * k) hw, hax]
  simpa using hv

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FLinkedCorrect
