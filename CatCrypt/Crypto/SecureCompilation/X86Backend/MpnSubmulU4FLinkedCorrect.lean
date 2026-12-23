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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FLinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `submul_1` without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.submulUFObj 4` is the object bytes of the `submul_1` loop of four limbs per
trip: the carry-selecting front (`compileLoop .carrySelect`), the scalar-accumulator export
(`ComL.toLprogPhysAbiScalarAcc`), `FuseMulHi.fuseMulHiLprog`, `AdxChainFuse.fuseAdxChain` and the
gated encoder, without `adcOfFused`. This module computes them with the kernel and rewriting only,
as `MpnAddmulU4FLinkedCorrect` does for `addmul_1`, and proves them equal to the literal object
`MpnSubmulU4FShipped.smU4FObj`. With `MpnSubmulU4FBytesValue.sm4_halts` and the layout
`MpnAddmulU4FLinkedCorrect.AMLayout4` this gives the linked theorem.

## Main results

* `smU4FObjBytes_eq`: `MpnFusedUnrollFront.submulUFObj 4 = some smU4FObj`.
* `mpn_submul_1_u4F_linked_correct`: the linked theorem, for every block count `k`.

Elaborating this module takes about 42 s: the kernel evaluates the front, the exporter, the two
fusions and the encoder on the trip of four limbs (`kernel_rfl`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FLinkedCorrect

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
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue (Keeps4)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FBytesValue (sm4_halts sm4Fold_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FLinkedCorrect (AMLayout4 amSep4_of_layout)

/-! ## 1. The front -/

/-- The carry-selecting front accepts the `submul_1` trip of four limbs. -/
theorem smU4FrontOk :
    (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 4)).isSome := by
  kernel_rfl

/-- The jasmin loop body the carry-selecting front emits for the `submul_1` trip of four limbs. -/
def smU4Update : Com jasminDialect (CryptoToJasminCom.mapCtx Gam)
    (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 4)).get smU4FrontOk

theorem smU4Update_eq :
    frontLoopBodyJC (accCTy := .sword 64) vmAm "cy" (submulUBody 4) = some smU4Update :=
  (Option.some_get smU4FrontOk).symm

/-- The runtime-trip loop node over `smU4Update`. -/
noncomputable def smU4Com : ComL Γam (mapTy (.sword 64)) :=
  ComL.forLoopNRt smU4Update (.there (.there .here)) .here
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil))) (.ret .here)

/-- **The front-compiled loop is `smU4Com`.** -/
theorem submulUProg_four : submulUProg 4 = some smU4Com := by
  unfold submulUProg amProgOf
  refine Eq.trans
    (Dialects.FrontRoutePlan.compileLoop_carrySelect_runtime_of_front _ _ _ _ _ _ smU4Update_eq) ?_
  rw [smU4Com]

/-! ## 2. The exporter -/

/-- The virtual body of `smU4Com` at the zero seed. -/
def smU4VirtLit : Lcmd := ([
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
      .Lopn [.reg "L5_r54"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r55"] "XOR:64" [.reg "L5_r42", .reg "L5_r54"],
      .Lopn [.reg "L5_r56"] "SHL:0:64" [.reg "L5_r55"],
      .Lopn [.reg "L5_r57"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r58"] "XOR:64" [.reg "L5_r44", .reg "L5_r57"],
      .Lopn [.reg "L5_r59"] "SHL:0:64" [.reg "L5_r58"],
      .Lopn [.reg "L5_r60"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r61"] "XOR:64" [.reg "L5_r46", .reg "L5_r60"],
      .Lopn [.reg "L5_r62"] "SHL:0:64" [.reg "L5_r61"],
      .Lopn [.reg "L5_r63"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r64"] "XOR:64" [.reg "L5_r48", .reg "L5_r63"],
      .Lopn [.reg "L5_r65"] "SHL:0:64" [.reg "L5_r64"],
      .Lopn [.reg "L5_r66"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r67"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r68"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r69"] "ADCX:64" [.reg "L5_r66", .reg "L5_r67", .reg "L5_r68"],
      .Lopn [.reg "L5_r70"] "ADCXHI:64" [.reg "L5_r66", .reg "L5_r67", .reg "L5_r68"],
      .Lopn [.reg "L5_r71"] "ADCX:64" [.reg "L5_r18", .reg "L5_r56", .reg "L5_r70"],
      .Lopn [.reg "L5_r72"] "ADCXHI:64" [.reg "L5_r18", .reg "L5_r56", .reg "L5_r70"],
      .Lopn [.reg "L5_r73"] "ADCX:64" [.reg "L5_r20", .reg "L5_r59", .reg "L5_r72"],
      .Lopn [.reg "L5_r74"] "ADCXHI:64" [.reg "L5_r20", .reg "L5_r59", .reg "L5_r72"],
      .Lopn [.reg "L5_r75"] "ADCX:64" [.reg "L5_r22", .reg "L5_r62", .reg "L5_r74"],
      .Lopn [.reg "L5_r76"] "ADCXHI:64" [.reg "L5_r22", .reg "L5_r62", .reg "L5_r74"],
      .Lopn [.reg "L5_r77"] "ADCX:64" [.reg "L5_r24", .reg "L5_r65", .reg "L5_r76"],
      .Lopn [.reg "L5_r78"] "ADCXHI:64" [.reg "L5_r24", .reg "L5_r65", .reg "L5_r76"],
      .Lopn [.reg "L5_r79"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r80"] "ADCX:64" [.reg "L5_r79", .reg "L5_r79", .reg "L5_r78"],
      .Lopn [.reg "L5_r81"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r82"] "SUB:64" [.reg "L5_r81", .reg "L5_r80"],
      .Lopn [.reg "L5_r83"] "SHL:0:64" [.reg "L5_r82"],
      .Lopn [.reg "L5_r84"] "ADD:64" [.reg "L5_r53", .reg "L5_r83"],
      .Lopn [.reg "L5_r85"] "SHL:0:64" [.reg "L5_r84"],
      .Lopn [.reg "L5_r86"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r71"],
      .Lopn [.reg "L5_r87"] "STOREIDX" [.arrIdx "L5_r86" "L5_r10" 8, .reg "L5_r73"],
      .Lopn [.reg "L5_r88"] "STOREIDX" [.arrIdx "L5_r87" "L5_r13" 8, .reg "L5_r75"],
      .Lopn [.reg "L5_r89"] "STOREIDX" [.arrIdx "L5_r88" "L5_r16" 8, .reg "L5_r77"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r85"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem smU4Virt_eq : (ComL.toLfundef smU4Com mpnSeedImm).lfd_body = smU4VirtLit := by
  kernel_rfl

/-- The four stores of the trip. -/
def smU4Stores : Lcmd :=
  [⟨0, .Lopn [.reg "L5_r86"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r71"]⟩,
   ⟨0, .Lopn [.reg "L5_r87"] "STOREIDX" [.arrIdx "L5_r86" "L5_r10" 8, .reg "L5_r73"]⟩,
   ⟨0, .Lopn [.reg "L5_r88"] "STOREIDX" [.arrIdx "L5_r87" "L5_r13" 8, .reg "L5_r75"]⟩,
   ⟨0, .Lopn [.reg "L5_r89"] "STOREIDX" [.arrIdx "L5_r88" "L5_r16" 8, .reg "L5_r77"]⟩]

theorem smU4Virt_split :
    smU4VirtLit = smU4VirtLit.take 87 ++ smU4Stores ++ smU4VirtLit.drop 91 := by
  kernel_rfl

theorem smU4Virt_take_keep : (smU4VirtLit.take 87).all keepB = true := by kernel_rfl

theorem smU4Virt_drop_keep : (smU4VirtLit.drop 91).all keepB = true := by kernel_rfl

/-- The alias map of the store thread: the four store results resolve to `a0`. -/
theorem smU4Chain_eq :
    arrChainAlias smU4VirtLit
      = (((({} : Std.HashMap String String).insert "L5_r86" "a0").insert "L5_r87" "a0").insert
          "L5_r88" "a0").insert "L5_r89" "a0" := by
  rw [arrChainAlias_eq_foldl, smU4Virt_split, List.foldl_append, List.foldl_append,
    foldl_aliasStep_keep _ smU4Virt_take_keep, foldl_aliasStep_keep _ smU4Virt_drop_keep]
  simp [smU4Stores, aliasStep, isMemStore, stripWidthTag_storeidx]

/-- The renaming of the alias map, without the map. -/
def canonG4 (n : String) : String :=
  if n = "L5_r89" then "a0" else if n = "L5_r88" then "a0" else if n = "L5_r87" then "a0"
    else if n = "L5_r86" then "a0" else n

/-- The operand renaming of the alias map, without the map. -/
def canonOpG4 : LOperand → LOperand
  | .reg n => .reg (canonG4 n)
  | .arrIdx base idx scale => .arrIdx (canonG4 base) (canonG4 idx) scale
  | o => o

theorem canonName4_eq (n : String) :
    canonMemrefName ((((({} : Std.HashMap String String).insert "L5_r86" "a0").insert "L5_r87"
      "a0").insert "L5_r88" "a0").insert "L5_r89" "a0") n = canonG4 n := by
  unfold canonMemrefName canonG4
  by_cases h1 : n = "L5_r89"
  · subst h1; simp
  · by_cases h2 : n = "L5_r88"
    · subst h2; simp [Std.HashMap.getD_insert]
    · by_cases h3 : n = "L5_r87"
      · subst h3; simp [Std.HashMap.getD_insert]
      · by_cases h4 : n = "L5_r86"
        · subst h4; simp [Std.HashMap.getD_insert]
        · simp [Std.HashMap.getD_insert, h1, h2, h3, h4, Ne.symm h1, Ne.symm h2, Ne.symm h3,
            Ne.symm h4]

theorem canonOp4_eq :
    canonMemrefOperand ((((({} : Std.HashMap String String).insert "L5_r86" "a0").insert "L5_r87"
      "a0").insert "L5_r88" "a0").insert "L5_r89" "a0") = canonOpG4 := by
  funext o
  cases o <;> simp [canonMemrefOperand, canonOpG4, canonName4_eq]

/-- The canonicalised body. -/
def smU4CanonLit : Lcmd := ([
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
      .Lopn [.reg "L5_r54"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r55"] "XOR:64" [.reg "L5_r42", .reg "L5_r54"],
      .Lopn [.reg "L5_r56"] "SHL:0:64" [.reg "L5_r55"],
      .Lopn [.reg "L5_r57"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r58"] "XOR:64" [.reg "L5_r44", .reg "L5_r57"],
      .Lopn [.reg "L5_r59"] "SHL:0:64" [.reg "L5_r58"],
      .Lopn [.reg "L5_r60"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r61"] "XOR:64" [.reg "L5_r46", .reg "L5_r60"],
      .Lopn [.reg "L5_r62"] "SHL:0:64" [.reg "L5_r61"],
      .Lopn [.reg "L5_r63"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r64"] "XOR:64" [.reg "L5_r48", .reg "L5_r63"],
      .Lopn [.reg "L5_r65"] "SHL:0:64" [.reg "L5_r64"],
      .Lopn [.reg "L5_r66"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r67"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L5_r68"] "MOV^1" [.imm 0],
      .Lopn [.reg "L5_r69"] "ADCX:64" [.reg "L5_r66", .reg "L5_r67", .reg "L5_r68"],
      .Lopn [.reg "L5_r70"] "ADCXHI:64" [.reg "L5_r66", .reg "L5_r67", .reg "L5_r68"],
      .Lopn [.reg "L5_r71"] "ADCX:64" [.reg "L5_r18", .reg "L5_r56", .reg "L5_r70"],
      .Lopn [.reg "L5_r72"] "ADCXHI:64" [.reg "L5_r18", .reg "L5_r56", .reg "L5_r70"],
      .Lopn [.reg "L5_r73"] "ADCX:64" [.reg "L5_r20", .reg "L5_r59", .reg "L5_r72"],
      .Lopn [.reg "L5_r74"] "ADCXHI:64" [.reg "L5_r20", .reg "L5_r59", .reg "L5_r72"],
      .Lopn [.reg "L5_r75"] "ADCX:64" [.reg "L5_r22", .reg "L5_r62", .reg "L5_r74"],
      .Lopn [.reg "L5_r76"] "ADCXHI:64" [.reg "L5_r22", .reg "L5_r62", .reg "L5_r74"],
      .Lopn [.reg "L5_r77"] "ADCX:64" [.reg "L5_r24", .reg "L5_r65", .reg "L5_r76"],
      .Lopn [.reg "L5_r78"] "ADCXHI:64" [.reg "L5_r24", .reg "L5_r65", .reg "L5_r76"],
      .Lopn [.reg "L5_r79"] "MOV:64" [.imm 0],
      .Lopn [.reg "L5_r80"] "ADCX:64" [.reg "L5_r79", .reg "L5_r79", .reg "L5_r78"],
      .Lopn [.reg "L5_r81"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r82"] "SUB:64" [.reg "L5_r81", .reg "L5_r80"],
      .Lopn [.reg "L5_r83"] "SHL:0:64" [.reg "L5_r82"],
      .Lopn [.reg "L5_r84"] "ADD:64" [.reg "L5_r53", .reg "L5_r83"],
      .Lopn [.reg "L5_r85"] "SHL:0:64" [.reg "L5_r84"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r7" 8, .reg "L5_r71"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r10" 8, .reg "L5_r73"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r13" 8, .reg "L5_r75"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L5_r16" 8, .reg "L5_r77"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L5_r85"],
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a0"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem smU4CanonG_eq : smU4VirtLit.map (fun i =>
    match i.li_i with
    | .Lopn dsts opn srcs => ⟨i.li_ii, .Lopn (dsts.map canonOpG4) opn (srcs.map canonOpG4)⟩
    | _ => i) = smU4CanonLit := by
  kernel_rfl

theorem smU4Canon_eq : canonicalizeMemrefThread smU4VirtLit = smU4CanonLit := by
  unfold canonicalizeMemrefThread
  rw [smU4Chain_eq]
  dsimp only
  rw [canonOp4_eq]
  simp only [Std.HashMap.isEmpty_insert, Bool.false_eq_true, ↓reduceIte]
  exact smU4CanonG_eq

/-- The physical body of the export. -/
def smU4PhysLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.12"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "k.2"] "MOV:64" [.imm 0],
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
      .Lopn [.reg "k.8"] "MOV:64" [.reg "R15"],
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
      .Lopn [.reg "k.7"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.8"],
      .Lopn [.reg "RBP"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.8"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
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
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "R13"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "R12", .reg "k.12"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "RBP", .reg "k.12"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "RAX", .reg "k.12"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MULXHI:64" [.reg "R11", .reg "k.12"],
      .Lopn [.reg "R11"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV^1" [.imm 0],
      .Lopn [.reg "k.11"] "ADCX:64" [.reg "R13", .reg "k.2", .reg "R10"],
      .Lopn [.reg "RDI"] "ADCXHI:64" [.reg "R13", .reg "k.2", .reg "R10"],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R9", .reg "R12", .reg "RDI"],
      .Lopn [.reg "R13"] "ADCXHI:64" [.reg "R9", .reg "R12", .reg "RDI"],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "RCX", .reg "RBP", .reg "R13"],
      .Lopn [.reg "R9"] "ADCXHI:64" [.reg "RCX", .reg "RBP", .reg "R13"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RSI", .reg "RAX", .reg "R9"],
      .Lopn [.reg "RBP"] "ADCXHI:64" [.reg "RSI", .reg "RAX", .reg "R9"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RSI"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "RBP"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "k.11"],
      .Lopn [.reg "RBP"] "XOR:64" [.reg "RBP", .reg "RAX"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RBP"],
      .Lopn [.reg "RBP"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "RBP"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R11"] "MOV^1" [.imm 0],
      .Lopn [.reg "R12"] "ADCX:64" [.reg "R9", .reg "R10", .reg "R11"],
      .Lopn [.reg "R12"] "ADCXHI:64" [.reg "R9", .reg "R10", .reg "R11"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "k.7", .reg "RAX", .reg "R12"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "k.7", .reg "RAX", .reg "R12"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.1", .reg "RBP", .reg "R10"],
      .Lopn [.reg "R11"] "ADCXHI:64" [.reg "k.1", .reg "RBP", .reg "R10"],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "k.3", .reg "RDI", .reg "R11"],
      .Lopn [.reg "R10"] "ADCXHI:64" [.reg "k.3", .reg "RDI", .reg "R11"],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "k.5", .reg "RCX", .reg "R10"],
      .Lopn [.reg "R11"] "ADCXHI:64" [.reg "k.5", .reg "RCX", .reg "R10"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "R11"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.8"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RDI"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.9"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.12"],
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

theorem smU4ScalarAccOfCanon_eq :
    (scalarAccOfCanon (ComL.toLfundef smU4Com mpnSeedImm) smU4CanonLit (fun _ => none)
      gmpAbiArgs [64, 64, 64, 64]).lfd_body = smU4PhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `smU4PhysLit`. -/
theorem smU4PhysAbi_eq : (ComL.toLfundefPhysAbiScalarAcc smU4Com (fun _ => none) mpnSeedImm
    gmpAbiArgs [64, 64, 64, 64]).lfd_body = smU4PhysLit := by
  rw [toLfundefPhysAbiScalarAcc_eq_ofCanon, smU4Virt_eq, smU4Canon_eq]
  exact smU4ScalarAccOfCanon_eq

/-! ## 3. The fused chains and the bytes -/

/-- The physical body after the `mulx` fusion and the chain fusion. -/
def smU4FFusedLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.12"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "k.2"] "MOV:64" [.imm 0],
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
      .Lopn [.reg "k.8"] "MOV:64" [.reg "R15"],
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
      .Lopn [.reg "k.7"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.8"],
      .Lopn [.reg "RBP"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.8"],
      .Lopn [.reg "R15"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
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
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "R13"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "RBP"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10"] "MUL:64" [.reg "R10", .reg "R15"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.12"],
      .Lopn [.reg "R10", .reg "R10"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R11"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV^1" [.imm 0],
      .Lopn [.reg "k.11"] "ADCX:64" [.reg "R13", .reg "k.2", .reg "R10"],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R9", .reg "R12", .reg "__cfflag"],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "RCX", .reg "RBP", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RSI", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RSI"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R11"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RBP"] "MOV:64" [.reg "k.11"],
      .Lopn [.reg "RBP"] "XOR:64" [.reg "RBP", .reg "RAX"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RBP"],
      .Lopn [.reg "RBP"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "RBP"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R10"] "XOR:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R11"] "MOV^1" [.imm 0],
      .Lopn [.reg "R12"] "ADCX:64" [.reg "R9", .reg "R10", .reg "R11"],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "k.7", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "k.1", .reg "RBP", .reg "__cfflag"],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "k.3", .reg "RDI", .reg "__cfflag"],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "k.5", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 1],
      .Lopn [.reg "R11"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .reg "R10"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R11"],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "RCX"],
      .Lopn [.reg "RCX"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.10"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.8"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.6"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RDI"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.0"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.0"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.9"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.12"],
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

theorem smU4FFused_eq :
    AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody smU4PhysLit true) = smU4FFusedLit := by
  kernel_rfl

theorem smU4FFusedLit_encodable : encodableLcmd smU4FFusedLit = true := by kernel_rfl

theorem smU4FFusedLit_bytes : encodeLfundefBytes smU4FFusedLit = smU4FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem smU4FObjBytes_eq : MpnFusedUnrollFront.submulUFObj 4 = some smU4FObj := by
  have hl : MpnFusedUnrollFront.submulULprogF 4 = some (AdxChainFuse.fuseAdxChain
      (FuseMulHi.fuseMulHiLprog (ComL.toLprogPhysAbiScalarAcc smU4Com (submulUName 4)
        (fun _ => none) mpnSeedImm gmpAbiArgs [64, 64, 64, 64]) (saveRdx := true))) := by
    rw [MpnFusedUnrollFront.submulULprogF, MpnFusedUnrollFront.exportAmF, submulUProg_four]; rfl
  have hb : (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc smU4Com (submulUName 4) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true))).lp_funcs
      = [(submulUName 4, { (ComL.toLfundefPhysAbiScalarAcc smU4Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := smU4FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      smU4PhysAbi_eq, smU4FFused_eq]
  rw [MpnFusedUnrollFront.submulUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, smU4FFusedLit_encodable])]
  rw [smU4FObj_eq, ← smU4FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 4. The linked theorem -/

/-- **The four-limb `submul_1` without the `ADC` rewrite, from the object list**, in the form of
    `MpnSubmulU2LinkedCorrect.mpn_submul_1_u2_linked_correct`, about the object of
    `MpnFusedUnrollFront.submulULprogF 4`: the object is the ELF wrapping of `smU4FText`, whose
    bytes decode to `smU4FDec`; from every entry state with `rp`, `up`, the block count `k` and
    `v` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and a layout of the `4k` words and the `304` frame
    bytes, the machine halts with `value(rp'[0..4k)) + value(up[0..4k)) · v = value(rp[0..4k)) +
    %rax · 2^(64·4k)`, `%rsp` and the callee-saved registers restored, and every byte outside the
    frame and the `4k` words of `rp` kept. -/
theorem mpn_submul_1_u4F_linked_correct :
    MpnFusedUnrollFront.submulUFObj 4 = some smU4FObj
    ∧ smU4FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_submul_1_u4_loop_owned", text := smU4FText }]
    ∧ decodeLprog smU4FText = some smU4FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout4 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (4 * k) →
      ∃ s', Halts aMachine smU4FDec 0 s0 s'
        ∧ bignumVal ((List.range (4 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (4 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
          = bignumVal ((List.range (4 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (4 * k)
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (4 * k) s0.mem s'.mem := by
  refine ⟨smU4FObjBytes_eq, smU4FObj_eq, smU4FText_decode, ?_⟩
  intro s0 k hrdx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := sm4_halts s0 k hrdx (amSep4_of_layout hL)
  obtain ⟨-, hv⟩ := sm4Fold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 k
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ (4 * k) hw, hax]
  simpa using hv

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FLinkedCorrect
