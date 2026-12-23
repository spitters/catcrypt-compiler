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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm

@[expose] public section

set_option autoImplicit false

/-!
# The exporter term of `mpn_mul_basecase_am`, without compiled evaluation

`MpnMulAmFront.amRowsObj` is the object bytes of the basecase product over the one-limb
`addmul_1` position: the carry-selecting nested front (`compileNested .carrySelect`), the
physical-ABI export (`ComL.toLprogPhysAbi`), `FuseMulHi.fuseMulHiLprog`,
`AdxChainFuse.fuseAdxChain` and the gated encoder. This module computes them with the kernel
and rewriting only, as run 1's `*ExportTerm` modules do for the single loops, and proves them
equal to the literal object `MpnMulAmShipped.amObj`.

## The route

* The front's `Option` is split at the two carry-selected bodies `amCnt`, `amUpd`
  (`bcProgC_eq`).
* The exporter's only stage the kernel does not evaluate is `canonicalizeMemrefThread` (a
  `Std.HashMap String`); it is computed by rewriting (`amCanon_eq`). The rest of
  `lfundefPhysAbiOfVirt`, copied as `physAbiOfCanon` with the canonicalised body as an input
  (`toLfundefPhysAbi_eq_ofCanon`, by `rfl`), is evaluated by the kernel.
* The `mulx` fusion and the chain fusion of the physical body, its encodability and its bytes
  are evaluated by the kernel (`amFused_eq`, `amFusedLit_encodable`, `amFusedLit_bytes`).

The module takes about 18 s to build: the kernel evaluates the two front bodies, the virtual
export, the register allocation of the physical export, the fusions and the encoder.

## Main results

* `amRowsObj_eq`: `MpnMulAmFront.amRowsObj = some MpnMulAmShipped.amObj`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubExportTerm
  (stripWidthTag_loadidx stripWidthTag_storeidx aliasStep arrChainAlias_eq_foldl)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectRolledLoop (frontLoopBodyJC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The front -/

/-- The carry-selecting front accepts the inner-count body. -/
theorem amCntOk :
    (frontLoopBodyJC (accCTy := .sword 64) (Γbody := .sword 64 :: Ginv)
      vmCount "cnt" cntBodyLowCT).isSome := by
  kernel_rfl

/-- The carry-selecting front accepts the row body (one `addmul_1` position). -/
theorem amUpdOk :
    (frontLoopBodyJC (accCTy := .memref NR) (Γbody := .memref NR :: .sword 64 :: .sword 64 :: Ginv)
      vmBody "rp" rowBodyLowCT).isSome := by
  kernel_rfl

/-- The jasmin inner-count body. -/
def amCnt : Com jasminDialect (mapCtx (.sword 64 :: Ginv)) (mapTy (CryptoSSA.CryptoTy.sword 64)) :=
  (frontLoopBodyJC (accCTy := .sword 64) (Γbody := .sword 64 :: Ginv)
    vmCount "cnt" cntBodyLowCT).get amCntOk

/-- The jasmin row body. -/
def amUpd : Com jasminDialect (mapCtx (.memref NR :: .sword 64 :: .sword 64 :: Ginv))
    (mapTy (CryptoSSA.CryptoTy.memref NR)) :=
  (frontLoopBodyJC (accCTy := .memref NR) (Γbody := .memref NR :: .sword 64 :: .sword 64 :: Ginv)
    vmBody "rp" rowBodyLowCT).get amUpdOk

theorem amCnt_eq :
    frontLoopBodyJC (accCTy := .sword 64) (Γbody := .sword 64 :: Ginv)
      vmCount "cnt" cntBodyLowCT = some amCnt :=
  (Option.some_get amCntOk).symm

theorem amUpd_eq :
    frontLoopBodyJC (accCTy := .memref NR) (Γbody := .memref NR :: .sword 64 :: .sword 64 :: Ginv)
      vmBody "rp" rowBodyLowCT = some amUpd :=
  (Option.some_get amUpdOk).symm

/-- The nested runtime-trip loop node over `amCnt` and `amUpd`. -/
noncomputable def amCom : ComL Gouter AR :=
  ComL.forLoopNRtNested amCnt amUpd bcOuterCount bcInit bcInvs (.ret .here)

/-- **The front-compiled nested loop is `amCom`.** -/
theorem bcProgC_eq : MpnMulBasecaseCSFront.bcProgC = some amCom := by
  unfold MpnMulBasecaseCSFront.bcProgC
  simp only [Dialects.FrontRoutePlan.compileNested,
    Dialects.TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtNestedC, amCnt_eq, amUpd_eq]
  rfl

/-! ## 2. The exporter -/

/-- `lfundefPhysAbiOfVirt` (at the x86 ABI, the pairing by role, no frame arrays, no split)
    with the canonicalised body `canon` as an input in place of
    `canonicalizeMemrefThread` of the aliased virtual body; every other stage is the exporter's
    text. -/
def physAbiOfCanon (virt0 : Lfundef) (outArg' : String) (inArgs' : List String) (canon : Lcmd)
    (shiftImm : ShiftImmOracle) (abiArgs : List String) (abiTyin : List Nat) : Lfundef :=
  let abi := LprogAsmPrinter.x86Abi
  let posBind := false
  let frameArrs : List (String × Nat × Nat) := []
  let splitCfg : Lcmd → Option SplitCfg := fun _ => none
  let livePin : Lcmd :=
    if abiArgs.length ≥ 4 then
      [⟨0, .Lopn [.reg "%livepin"] "LIVEPIN"
            ((List.range abiArgs.length).map (fun j => (.reg (argName j) : LOperand)))⟩]
    else []
  let body1 := livePin ++ canon
  let virt := { virt0 with lfd_body := body1 }
  let tbl := physTableOut virt.lfd_body [] (abi := abi) (split := splitCfg virt.lfd_body)
  let prologue := buildPrologue virt tbl (fun _ => none) ++ extraInputSaves abiArgs
  let argMat := buildArgPtrMaterialize virt tbl abiArgs (fun _ => none) abi
  let movTbl : Array (Option Nat) := movImmTable virt.lfd_body
  let shiftImm' : ShiftImmOracle := sibIdxOracle (fun nm =>
    match shiftImm nm with
    | some v => some v
    | none => movImmLookup movTbl nm) virt.lfd_body
  let argAbi : List (String × String) := argBasePairs posBind outArg' inArgs' abiArgs
  let reloadPairs : List (String × String) :=
    faReloadPairs (fun A => physNameForBody virt.lfd_body tbl A abi) frameArrs ++
    argAbi.filterMap (fun (argNm, abiReg) =>
      match abiSlotOfExt abiReg with
      | some saveName =>
          some (physNameForBody virt.lfd_body tbl argNm abi, saveName)
      | none => none)
  let memrefBaseReload : String → Option String :=
    fun base => (reloadPairs.find? (fun p => p.1 == base)).map Prod.snd
  let callArgBaseReload : List (String × String) :=
    (abiArgs.zipIdx).filterMap (fun (abiReg, j) =>
      match abiSaveOfExt abiReg with
      | some saveName =>
          let phys := physNameForBody virt.lfd_body tbl (argName j) abi
          if isCallerSavedAllocGPR phys then some (phys, saveName) else none
      | none => none)
  let bodyWithReload := reloadArrImmBody memrefBaseReload
    ((match splitCfg virt.lfd_body with
      | some cfg => physBodySplit shiftImm' virt.lfd_body cfg memrefBaseReload abi
      | none => physBodyWithStores shiftImm' virt.lfd_body
          (fun _ => none) reloadScratch2 [] reloadScratch2 0 memrefBaseReload
          callArgBaseReload (abi := abi)).filter
      (fun i => match i.li_i with | .Lopn _ opn _ => opn != "LIVEPIN" | _ => true))
  let bodyWithRestore := insertEpilogue bodyWithReload calleeSaveRestoreEpilogue
  { virt with
    lfd_body := prologue ++ argMat ++ bodyWithRestore
    lfd_arg := abiArgs
    lfd_tyin := abiTyin
    lfd_res := []
    lfd_tyout := [] }

/-- `lfundefPhysAbiOfVirt` is `physAbiOfCanon` at the canonicalised aliased virtual body. -/
theorem lfundefPhysAbiOfVirt_eq_ofCanon (virt0 : Lfundef) (outArg' : String)
    (inArgs' accRegs : List String) (shiftImm : ShiftImmOracle) (abiArgs : List String)
    (abiTyin : List Nat) :
    lfundefPhysAbiOfVirt virt0 outArg' inArgs' accRegs shiftImm abiArgs abiTyin
      = physAbiOfCanon virt0 outArg' inArgs'
        (canonicalizeMemrefThread (accRegs.foldl (fun b r => aliasRegBody r outArg' b)
          virt0.lfd_body))
        shiftImm abiArgs abiTyin :=
  rfl

/-- The virtual body of `amCom`. -/
def amVirtLit : Lcmd := ([
      .Lopn [.reg "r5"] "MOV:64" [.reg "a0"],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a4"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "ADD:64" [.reg "a3", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "Lidx6"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr6"] "MOV:64" [.reg "L5_r7"],
      .Lopn [.reg "Lctr6"] "CMP:64" [.reg "Lctr6", .imm 0],
      .Lcond (.reg "Z") 1073741830,
      .Llabel (.internal) 6,
      .Lopn [.reg "L6_r7"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L6_r8"] "XOR:64" [.reg "Lidx6", .reg "L6_r7"],
      .Lopn [.reg "L6_r9"] "AND:64" [.reg "L6_r8", .reg "a3"],
      .Lopn [.reg "L6_r10"] "SHL:0:64" [.reg "L6_r9"],
      .Lopn [.reg "L6_r11"] "XOR:64" [.reg "Lidx6", .reg "a3"],
      .Lopn [.reg "L6_r12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L6_r13"] "XOR:64" [.reg "L6_r11", .reg "L6_r12"],
      .Lopn [.reg "L6_r14"] "SUB:64" [.reg "Lidx6", .reg "a3"],
      .Lopn [.reg "L6_r15"] "AND:64" [.reg "L6_r13", .reg "L6_r14"],
      .Lopn [.reg "L6_r16"] "SHL:0:64" [.reg "L6_r15"],
      .Lopn [.reg "L6_r17"] "XOR:64" [.reg "L6_r10", .reg "L6_r16"],
      .Lopn [.reg "L6_r18"] "AND:64" [.reg "L6_r10", .reg "L6_r16"],
      .Lopn [.reg "L6_r19"] "XOR:64" [.reg "L6_r17", .reg "L6_r18"],
      .Lopn [.reg "L6_r20"] "MOV:64" [.imm 63],
      .Lopn [.reg "L6_r21"] "SHR:63:64" [.reg "L6_r19"],
      .Lopn [.reg "L6_r22"] "SHL:0:64" [.reg "L6_r21"],
      .Lopn [.reg "L6_r23"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r24"] "SUB:64" [.reg "L6_r23", .reg "L6_r22"],
      .Lopn [.reg "L6_r25"] "SHL:0:64" [.reg "L6_r24"],
      .Lopn [.reg "L6_r26"] "AND:64" [.reg "Lidx6", .reg "L6_r25"],
      .Lopn [.reg "L6_r27"] "SHL:0:64" [.reg "L6_r26"],
      .Lopn [.reg "L6_r28"] "LOADIDX" [.arrIdx "a1" "L6_r27" 8],
      .Lopn [.reg "L6_r29"] "AND:64" [.reg "L6_r28", .reg "L6_r25"],
      .Lopn [.reg "L6_r30"] "SHL:0:64" [.reg "L6_r29"],
      .Lopn [.reg "L6_r31"] "LOADIDX" [.arrIdx "a2" "Lidx5" 8],
      .Lopn [.reg "L6_r32"] "MUL:64" [.reg "L6_r30", .reg "L6_r31"],
      .Lopn [.reg "L6_r33"] "SHL:0:64" [.reg "L6_r32"],
      .Lopn [.reg "L6_r34"] "MULXHI:64" [.reg "L6_r30", .reg "L6_r31"],
      .Lopn [.reg "L6_r35"] "SHL:0:64" [.reg "L6_r34"],
      .Lopn [.reg "L6_r36"] "ADD:64" [.reg "a3", .reg "a4"],
      .Lopn [.reg "L6_r37"] "SHL:0:64" [.reg "L6_r36"],
      .Lopn [.reg "L6_r38"] "LOADIDX" [.arrIdx "r5" "L6_r37" 8],
      .Lopn [.reg "L6_r39"] "MOV^1" [.imm 0],
      .Lopn [.reg "L6_r40"] "ADCX:64" [.reg "L6_r33", .reg "L6_r38", .reg "L6_r39"],
      .Lopn [.reg "L6_r41"] "ADCXHI:64" [.reg "L6_r33", .reg "L6_r38", .reg "L6_r39"],
      .Lopn [.reg "L6_r42"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r43"] "ADCX:64" [.reg "L6_r42", .reg "L6_r42", .reg "L6_r41"],
      .Lopn [.reg "L6_r44"] "ADD:64" [.reg "Lidx5", .reg "Lidx6"],
      .Lopn [.reg "L6_r45"] "SHL:0:64" [.reg "L6_r44"],
      .Lopn [.reg "L6_r46"] "LOADIDX" [.arrIdx "r5" "L6_r45" 8],
      .Lopn [.reg "L6_r47"] "MOV^1" [.imm 0],
      .Lopn [.reg "L6_r48"] "ADCX:64" [.reg "L6_r40", .reg "L6_r46", .reg "L6_r47"],
      .Lopn [.reg "L6_r49"] "ADCXHI:64" [.reg "L6_r40", .reg "L6_r46", .reg "L6_r47"],
      .Lopn [.reg "L6_r50"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r51"] "ADCX:64" [.reg "L6_r50", .reg "L6_r50", .reg "L6_r49"],
      .Lopn [.reg "L6_r52"] "ADD:64" [.reg "L6_r35", .reg "L6_r43"],
      .Lopn [.reg "L6_r53"] "ADD:64" [.reg "L6_r52", .reg "L6_r51"],
      .Lopn [.reg "L6_r54"] "SHL:0:64" [.reg "L6_r53"],
      .Lopn [.reg "L6_r55"] "STOREIDX" [.arrIdx "r5" "L6_r45" 8, .reg "L6_r48"],
      .Lopn [.reg "L6_r56"] "STOREIDX" [.arrIdx "L6_r55" "L6_r37" 8, .reg "L6_r54"],
      .Lopn [.reg "r5"] "MOV:64" [.reg "L6_r56"],
      .Lopn [.reg "Lidx6"] "ADD:64" [.reg "Lidx6", .imm 1],
      .Lopn [.reg "Lctr6"] "SUB:64" [.reg "Lctr6", .imm 1],
      .Lopn [.reg "Lctr6"] "CMP:64" [.reg "Lctr6", .imm 0],
      .Lcond (.reg "NZ") 6,
      .Llabel (.internal) 1073741830,
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a4"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amVirt_eq : (ComL.toLfundef amCom (fun _ => none)).lfd_body = amVirtLit := by
  kernel_rfl

/-- The base names the exporter derives from the loop node. -/
theorem amNames_eq :
    ComL.loopArgBaseNames 5 (fun _ => none) amCom 5 = some ("a0", ["a1", "a2"]) := by
  kernel_rfl

/-- The loop accumulator registers. -/
theorem amAcc_eq : (ComL.loopAccRegs amCom 5).map regName = ["r5"] := by
  kernel_rfl

/-- The virtual body with the accumulator `r5` aliased onto `a0`. -/
def amAliasedLit : Lcmd := ([
      .Lopn [.reg "a0"] "MOV:64" [.reg "a0"],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a4"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "ADD:64" [.reg "a3", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "Lidx6"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr6"] "MOV:64" [.reg "L5_r7"],
      .Lopn [.reg "Lctr6"] "CMP:64" [.reg "Lctr6", .imm 0],
      .Lcond (.reg "Z") 1073741830,
      .Llabel (.internal) 6,
      .Lopn [.reg "L6_r7"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L6_r8"] "XOR:64" [.reg "Lidx6", .reg "L6_r7"],
      .Lopn [.reg "L6_r9"] "AND:64" [.reg "L6_r8", .reg "a3"],
      .Lopn [.reg "L6_r10"] "SHL:0:64" [.reg "L6_r9"],
      .Lopn [.reg "L6_r11"] "XOR:64" [.reg "Lidx6", .reg "a3"],
      .Lopn [.reg "L6_r12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L6_r13"] "XOR:64" [.reg "L6_r11", .reg "L6_r12"],
      .Lopn [.reg "L6_r14"] "SUB:64" [.reg "Lidx6", .reg "a3"],
      .Lopn [.reg "L6_r15"] "AND:64" [.reg "L6_r13", .reg "L6_r14"],
      .Lopn [.reg "L6_r16"] "SHL:0:64" [.reg "L6_r15"],
      .Lopn [.reg "L6_r17"] "XOR:64" [.reg "L6_r10", .reg "L6_r16"],
      .Lopn [.reg "L6_r18"] "AND:64" [.reg "L6_r10", .reg "L6_r16"],
      .Lopn [.reg "L6_r19"] "XOR:64" [.reg "L6_r17", .reg "L6_r18"],
      .Lopn [.reg "L6_r20"] "MOV:64" [.imm 63],
      .Lopn [.reg "L6_r21"] "SHR:63:64" [.reg "L6_r19"],
      .Lopn [.reg "L6_r22"] "SHL:0:64" [.reg "L6_r21"],
      .Lopn [.reg "L6_r23"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r24"] "SUB:64" [.reg "L6_r23", .reg "L6_r22"],
      .Lopn [.reg "L6_r25"] "SHL:0:64" [.reg "L6_r24"],
      .Lopn [.reg "L6_r26"] "AND:64" [.reg "Lidx6", .reg "L6_r25"],
      .Lopn [.reg "L6_r27"] "SHL:0:64" [.reg "L6_r26"],
      .Lopn [.reg "L6_r28"] "LOADIDX" [.arrIdx "a1" "L6_r27" 8],
      .Lopn [.reg "L6_r29"] "AND:64" [.reg "L6_r28", .reg "L6_r25"],
      .Lopn [.reg "L6_r30"] "SHL:0:64" [.reg "L6_r29"],
      .Lopn [.reg "L6_r31"] "LOADIDX" [.arrIdx "a2" "Lidx5" 8],
      .Lopn [.reg "L6_r32"] "MUL:64" [.reg "L6_r30", .reg "L6_r31"],
      .Lopn [.reg "L6_r33"] "SHL:0:64" [.reg "L6_r32"],
      .Lopn [.reg "L6_r34"] "MULXHI:64" [.reg "L6_r30", .reg "L6_r31"],
      .Lopn [.reg "L6_r35"] "SHL:0:64" [.reg "L6_r34"],
      .Lopn [.reg "L6_r36"] "ADD:64" [.reg "a3", .reg "a4"],
      .Lopn [.reg "L6_r37"] "SHL:0:64" [.reg "L6_r36"],
      .Lopn [.reg "L6_r38"] "LOADIDX" [.arrIdx "a0" "L6_r37" 8],
      .Lopn [.reg "L6_r39"] "MOV^1" [.imm 0],
      .Lopn [.reg "L6_r40"] "ADCX:64" [.reg "L6_r33", .reg "L6_r38", .reg "L6_r39"],
      .Lopn [.reg "L6_r41"] "ADCXHI:64" [.reg "L6_r33", .reg "L6_r38", .reg "L6_r39"],
      .Lopn [.reg "L6_r42"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r43"] "ADCX:64" [.reg "L6_r42", .reg "L6_r42", .reg "L6_r41"],
      .Lopn [.reg "L6_r44"] "ADD:64" [.reg "Lidx5", .reg "Lidx6"],
      .Lopn [.reg "L6_r45"] "SHL:0:64" [.reg "L6_r44"],
      .Lopn [.reg "L6_r46"] "LOADIDX" [.arrIdx "a0" "L6_r45" 8],
      .Lopn [.reg "L6_r47"] "MOV^1" [.imm 0],
      .Lopn [.reg "L6_r48"] "ADCX:64" [.reg "L6_r40", .reg "L6_r46", .reg "L6_r47"],
      .Lopn [.reg "L6_r49"] "ADCXHI:64" [.reg "L6_r40", .reg "L6_r46", .reg "L6_r47"],
      .Lopn [.reg "L6_r50"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r51"] "ADCX:64" [.reg "L6_r50", .reg "L6_r50", .reg "L6_r49"],
      .Lopn [.reg "L6_r52"] "ADD:64" [.reg "L6_r35", .reg "L6_r43"],
      .Lopn [.reg "L6_r53"] "ADD:64" [.reg "L6_r52", .reg "L6_r51"],
      .Lopn [.reg "L6_r54"] "SHL:0:64" [.reg "L6_r53"],
      .Lopn [.reg "L6_r55"] "STOREIDX" [.arrIdx "a0" "L6_r45" 8, .reg "L6_r48"],
      .Lopn [.reg "L6_r56"] "STOREIDX" [.arrIdx "L6_r55" "L6_r37" 8, .reg "L6_r54"],
      .Lopn [.reg "a0"] "MOV:64" [.reg "L6_r56"],
      .Lopn [.reg "Lidx6"] "ADD:64" [.reg "Lidx6", .imm 1],
      .Lopn [.reg "Lctr6"] "SUB:64" [.reg "Lctr6", .imm 1],
      .Lopn [.reg "Lctr6"] "CMP:64" [.reg "Lctr6", .imm 0],
      .Lcond (.reg "NZ") 6,
      .Llabel (.internal) 1073741830,
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a4"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amAliased_eq :
    (["r5"].foldl (fun b r => aliasRegBody r "a0" b) amVirtLit) = amAliasedLit := by
  kernel_rfl

/-- An instruction that is not a memref store with a register destination. -/
def keepB (i : Linstr) : Bool :=
  match i.li_i with
  | .Lopn [.reg _] opn (.arrIdx _ _ _ :: _) => !isMemStore opn
  | _ => true

/-- `aliasStep` leaves the map unchanged over instructions that are not memref stores. -/
theorem foldl_aliasStep_keep (l : Lcmd) (h : l.all keepB = true)
    (m : Std.HashMap String String) : l.foldl aliasStep m = m := by
  induction l generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hi : aliasStep m i = m := by
      have h1 := h.1
      unfold keepB at h1
      unfold aliasStep
      split
      next dst opn base _ _ _ heq =>
        rw [heq] at h1
        simp only [Bool.not_eq_true'] at h1
        simp [h1]
      next => rfl
    rw [List.foldl_cons, hi, ih h.2]

/-- The two stores of the row body. -/
def amStores : Lcmd :=
  [⟨0, .Lopn [.reg "L6_r55"] "STOREIDX" [.arrIdx "a0" "L6_r45" 8, .reg "L6_r48"]⟩,
   ⟨0, .Lopn [.reg "L6_r56"] "STOREIDX" [.arrIdx "L6_r55" "L6_r37" 8, .reg "L6_r54"]⟩]

theorem amAliased_split :
    amAliasedLit = amAliasedLit.take 62 ++ amStores ++ amAliasedLit.drop 64 := by
  kernel_rfl

theorem amAliased_take_keep : (amAliasedLit.take 62).all keepB = true := by kernel_rfl

theorem amAliased_drop_keep : (amAliasedLit.drop 64).all keepB = true := by kernel_rfl

/-- The alias map of the store thread: both store results resolve to `a0`. -/
theorem amChain_eq :
    arrChainAlias amAliasedLit
      = ((({} : Std.HashMap String String).insert "L6_r55" "a0").insert "L6_r56" "a0") := by
  rw [arrChainAlias_eq_foldl, amAliased_split, List.foldl_append, List.foldl_append,
    foldl_aliasStep_keep _ amAliased_take_keep, foldl_aliasStep_keep _ amAliased_drop_keep]
  simp [amStores, aliasStep, isMemStore, stripWidthTag_storeidx]

/-- The renaming of the alias map, without the map. -/
def canonG (n : String) : String :=
  if n = "L6_r56" then "a0" else if n = "L6_r55" then "a0" else n

/-- The operand renaming of the alias map, without the map. -/
def canonOpG : LOperand → LOperand
  | .reg n => .reg (canonG n)
  | .arrIdx base idx scale => .arrIdx (canonG base) (canonG idx) scale
  | o => o

theorem canonName_eq (n : String) :
    canonMemrefName ((({} : Std.HashMap String String).insert "L6_r55" "a0").insert "L6_r56" "a0") n
      = canonG n := by
  unfold canonMemrefName canonG
  by_cases h1 : n = "L6_r56"
  · subst h1; simp
  · by_cases h2 : n = "L6_r55"
    · subst h2; simp [Std.HashMap.getD_insert]
    · simp [Std.HashMap.getD_insert, h1, h2, Ne.symm h1, Ne.symm h2]

theorem canonOp_eq :
    canonMemrefOperand ((({} : Std.HashMap String String).insert "L6_r55" "a0").insert "L6_r56" "a0")
      = canonOpG := by
  funext o
  cases o <;> simp [canonMemrefOperand, canonOpG, canonName_eq]

/-- The canonicalised body. -/
def amCanonLit : Lcmd := ([
      .Lopn [.reg "a0"] "MOV:64" [.reg "a0"],
      .Lopn [.reg "Lidx5"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr5"] "MOV:64" [.reg "a4"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "L5_r5"] "MOV:64" [.imm 1],
      .Lopn [.reg "L5_r6"] "ADD:64" [.reg "a3", .reg "L5_r5"],
      .Lopn [.reg "L5_r7"] "SHL:0:64" [.reg "L5_r6"],
      .Lopn [.reg "Lidx6"] "MOV:64" [.imm 0],
      .Lopn [.reg "Lctr6"] "MOV:64" [.reg "L5_r7"],
      .Lopn [.reg "Lctr6"] "CMP:64" [.reg "Lctr6", .imm 0],
      .Lcond (.reg "Z") 1073741830,
      .Llabel (.internal) 6,
      .Lopn [.reg "L6_r7"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L6_r8"] "XOR:64" [.reg "Lidx6", .reg "L6_r7"],
      .Lopn [.reg "L6_r9"] "AND:64" [.reg "L6_r8", .reg "a3"],
      .Lopn [.reg "L6_r10"] "SHL:0:64" [.reg "L6_r9"],
      .Lopn [.reg "L6_r11"] "XOR:64" [.reg "Lidx6", .reg "a3"],
      .Lopn [.reg "L6_r12"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "L6_r13"] "XOR:64" [.reg "L6_r11", .reg "L6_r12"],
      .Lopn [.reg "L6_r14"] "SUB:64" [.reg "Lidx6", .reg "a3"],
      .Lopn [.reg "L6_r15"] "AND:64" [.reg "L6_r13", .reg "L6_r14"],
      .Lopn [.reg "L6_r16"] "SHL:0:64" [.reg "L6_r15"],
      .Lopn [.reg "L6_r17"] "XOR:64" [.reg "L6_r10", .reg "L6_r16"],
      .Lopn [.reg "L6_r18"] "AND:64" [.reg "L6_r10", .reg "L6_r16"],
      .Lopn [.reg "L6_r19"] "XOR:64" [.reg "L6_r17", .reg "L6_r18"],
      .Lopn [.reg "L6_r20"] "MOV:64" [.imm 63],
      .Lopn [.reg "L6_r21"] "SHR:63:64" [.reg "L6_r19"],
      .Lopn [.reg "L6_r22"] "SHL:0:64" [.reg "L6_r21"],
      .Lopn [.reg "L6_r23"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r24"] "SUB:64" [.reg "L6_r23", .reg "L6_r22"],
      .Lopn [.reg "L6_r25"] "SHL:0:64" [.reg "L6_r24"],
      .Lopn [.reg "L6_r26"] "AND:64" [.reg "Lidx6", .reg "L6_r25"],
      .Lopn [.reg "L6_r27"] "SHL:0:64" [.reg "L6_r26"],
      .Lopn [.reg "L6_r28"] "LOADIDX" [.arrIdx "a1" "L6_r27" 8],
      .Lopn [.reg "L6_r29"] "AND:64" [.reg "L6_r28", .reg "L6_r25"],
      .Lopn [.reg "L6_r30"] "SHL:0:64" [.reg "L6_r29"],
      .Lopn [.reg "L6_r31"] "LOADIDX" [.arrIdx "a2" "Lidx5" 8],
      .Lopn [.reg "L6_r32"] "MUL:64" [.reg "L6_r30", .reg "L6_r31"],
      .Lopn [.reg "L6_r33"] "SHL:0:64" [.reg "L6_r32"],
      .Lopn [.reg "L6_r34"] "MULXHI:64" [.reg "L6_r30", .reg "L6_r31"],
      .Lopn [.reg "L6_r35"] "SHL:0:64" [.reg "L6_r34"],
      .Lopn [.reg "L6_r36"] "ADD:64" [.reg "a3", .reg "a4"],
      .Lopn [.reg "L6_r37"] "SHL:0:64" [.reg "L6_r36"],
      .Lopn [.reg "L6_r38"] "LOADIDX" [.arrIdx "a0" "L6_r37" 8],
      .Lopn [.reg "L6_r39"] "MOV^1" [.imm 0],
      .Lopn [.reg "L6_r40"] "ADCX:64" [.reg "L6_r33", .reg "L6_r38", .reg "L6_r39"],
      .Lopn [.reg "L6_r41"] "ADCXHI:64" [.reg "L6_r33", .reg "L6_r38", .reg "L6_r39"],
      .Lopn [.reg "L6_r42"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r43"] "ADCX:64" [.reg "L6_r42", .reg "L6_r42", .reg "L6_r41"],
      .Lopn [.reg "L6_r44"] "ADD:64" [.reg "Lidx5", .reg "Lidx6"],
      .Lopn [.reg "L6_r45"] "SHL:0:64" [.reg "L6_r44"],
      .Lopn [.reg "L6_r46"] "LOADIDX" [.arrIdx "a0" "L6_r45" 8],
      .Lopn [.reg "L6_r47"] "MOV^1" [.imm 0],
      .Lopn [.reg "L6_r48"] "ADCX:64" [.reg "L6_r40", .reg "L6_r46", .reg "L6_r47"],
      .Lopn [.reg "L6_r49"] "ADCXHI:64" [.reg "L6_r40", .reg "L6_r46", .reg "L6_r47"],
      .Lopn [.reg "L6_r50"] "MOV:64" [.imm 0],
      .Lopn [.reg "L6_r51"] "ADCX:64" [.reg "L6_r50", .reg "L6_r50", .reg "L6_r49"],
      .Lopn [.reg "L6_r52"] "ADD:64" [.reg "L6_r35", .reg "L6_r43"],
      .Lopn [.reg "L6_r53"] "ADD:64" [.reg "L6_r52", .reg "L6_r51"],
      .Lopn [.reg "L6_r54"] "SHL:0:64" [.reg "L6_r53"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L6_r45" 8, .reg "L6_r48"],
      .Lopn [.reg "a0"] "STOREIDX" [.arrIdx "a0" "L6_r37" 8, .reg "L6_r54"],
      .Lopn [.reg "a0"] "MOV:64" [.reg "a0"],
      .Lopn [.reg "Lidx6"] "ADD:64" [.reg "Lidx6", .imm 1],
      .Lopn [.reg "Lctr6"] "SUB:64" [.reg "Lctr6", .imm 1],
      .Lopn [.reg "Lctr6"] "CMP:64" [.reg "Lctr6", .imm 0],
      .Lcond (.reg "NZ") 6,
      .Llabel (.internal) 1073741830,
      .Lopn [.reg "Lidx5"] "ADD:64" [.reg "Lidx5", .imm 1],
      .Lopn [.reg "Lctr5"] "SUB:64" [.reg "Lctr5", .imm 1],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a1"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a2"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a3"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .reg "a4"],
      .Lopn [.reg "Lctr5"] "CMP:64" [.reg "Lctr5", .imm 0],
      .Lcond (.reg "NZ") 5,
      .Llabel (.internal) 1073741829,
      .Lret ] : List LinstrR).map (fun i => ⟨0, i⟩)

theorem amCanonG_eq : amAliasedLit.map (fun i =>
    match i.li_i with
    | .Lopn dsts opn srcs => ⟨i.li_ii, .Lopn (dsts.map canonOpG) opn (srcs.map canonOpG)⟩
    | _ => i) = amCanonLit := by
  kernel_rfl

theorem amCanon_eq : canonicalizeMemrefThread amAliasedLit = amCanonLit := by
  unfold canonicalizeMemrefThread
  rw [amChain_eq]
  dsimp only
  rw [canonOp_eq]
  simp only [Std.HashMap.isEmpty_insert, Bool.false_eq_true, ↓reduceIte]
  exact amCanonG_eq

/-- The physical body of the export. -/
def amPhysLit : Lcmd := ([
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
      .Lopn [.reg "qsave.R8"] "MOVQ" [.reg "R8"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "k.1"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "k.0"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RDI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R8"],
      .Lopn [.reg "k.2"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RBX"] "MOV:64" [.reg "RBX"],
      .Lopn [.reg "k.5"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 0],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11"] "CMP:64" [.reg "R11", .imm 0],
      .Lcond (.reg "Z") 1073741830,
      .Llabel (.internal) 6,
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R9"] "AND:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R13"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RSI"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RSI"] "XOR:64" [.reg "RSI", .reg "R13"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "SUB:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R13"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R13"] "AND:64" [.reg "R13", .reg "R9"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R13"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "R13"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R13"] "AND:64" [.reg "R13", .reg "RSI"],
      .Lopn [.reg "RSI"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RSI"] "XOR:64" [.reg "RSI", .reg "R13"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 63],
      .Lopn [.reg "R9"] "SHR:63:64" [.reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 0],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R12"] "SUB:64" [.reg "R12", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "AND:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R12" 8],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R12"] "AND:64" [.reg "R12", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R12"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R12"] "MUL:64" [.reg "R12", .reg "R9"],
      .Lopn [.reg "R13"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R12"] "MULXHI:64" [.reg "RSI", .reg "R9"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R12" 8],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "R13", .reg "R9", .reg "RCX"],
      .Lopn [.reg "RSI"] "ADCXHI:64" [.reg "R13", .reg "R9", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "RSI"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RCX"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R13"] "MOV^1" [.imm 0],
      .Lopn [.reg "k.4"] "ADCX:64" [.reg "RBP", .reg "RCX", .reg "R13"],
      .Lopn [.reg "RAX"] "ADCXHI:64" [.reg "RBP", .reg "RCX", .reg "R13"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "RAX"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "R9"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "RBP"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R12" 8, .reg "RAX"],
      .Lopn [.reg "RBX"] "MOV:64" [.reg "RBX"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .imm 1],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .imm 1],
      .Lopn [.reg "R11"] "CMP:64" [.reg "R11", .imm 0],
      .Lcond (.reg "NZ") 6,
      .Llabel (.internal) 1073741830,
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.5"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.1"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.2"],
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

theorem amPhysOfCanon_eq :
    (physAbiOfCanon (ComL.toLfundef amCom (fun _ => none)) "a0" ["a1", "a2"] amCanonLit
      (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"] [64, 64, 64, 64, 64]).lfd_body
      = amPhysLit := by
  kernel_rfl

/-- **The physical body of the export** is `amPhysLit`. -/
theorem amPhysAbi_eq : (ComL.toLfundefPhysAbi amCom (argName 0) [argName 1, argName 2]
    (fun _ => none) (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"]
    [64, 64, 64, 64, 64]).lfd_body = amPhysLit := by
  rw [ComL.toLfundefPhysAbi_eq_ofVirt]
  simp only [show (Gouter).length = 5 from rfl, amNames_eq, amAcc_eq]
  rw [lfundefPhysAbiOfVirt_eq_ofCanon, amVirt_eq, amAliased_eq, amCanon_eq]
  exact amPhysOfCanon_eq

/-! ## 3. The fused chains and the bytes -/

/-- The physical body after the `mulx` fusion and the chain fusion. -/
def amFusedLit : Lcmd := ([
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
      .Lopn [.reg "qsave.R8"] "MOVQ" [.reg "R8"],
      .Lopn [.reg "RBX"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "k.1"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "k.0"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RDI"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.R8"],
      .Lopn [.reg "k.2"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "RBX"] "MOV:64" [.reg "RBX"],
      .Lopn [.reg "k.5"] "MOV:64" [.imm 0],
      .Lopn [.reg "R8"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .imm 0],
      .Lcond (.reg "Z") 1073741829,
      .Llabel (.internal) 5,
      .Lopn [.reg "R9"] "MOV:64" [.imm 1],
      .Lopn [.reg "R10"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .reg "R9"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "R10"],
      .Lopn [.reg "R10"] "MOV:64" [.imm 0],
      .Lopn [.reg "R11"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R11"] "CMP:64" [.reg "R11", .imm 0],
      .Lcond (.reg "Z") 1073741830,
      .Llabel (.internal) 6,
      .Lopn [.reg "R9"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R12"] "XOR:64" [.reg "R12", .reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R9"] "AND:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R13"] "MOV:64" [.imm 18446744073709551615],
      .Lopn [.reg "RSI"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RSI"] "XOR:64" [.reg "RSI", .reg "R13"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "SUB:64" [.reg "R9", .reg "RDI"],
      .Lopn [.reg "R13"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R13"] "AND:64" [.reg "R13", .reg "R9"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R13"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R9"] "XOR:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "R13"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R13"] "AND:64" [.reg "R13", .reg "RSI"],
      .Lopn [.reg "RSI"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RSI"] "XOR:64" [.reg "RSI", .reg "R13"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 63],
      .Lopn [.reg "R9"] "SHR:63:64" [.reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R9"] "MOV:64" [.imm 0],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R12"] "SUB:64" [.reg "R12", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R9"] "AND:64" [.reg "R9", .reg "RSI"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RSI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R12" 8],
      .Lopn [.reg "R12"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "R12"] "AND:64" [.reg "R12", .reg "RSI"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDX"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "R12"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R12"] "MUL:64" [.reg "R12", .reg "R9"],
      .Lopn [.reg "R13"] "SHL:0:64" [.reg "R12"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "RSI"],
      .Lopn [.reg "R12", .reg "R12"] "MULX" [.reg "R9"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "SHL:0:64" [.reg "R15"],
      .Lopn [.reg "k.3"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R9"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.2"],
      .Lopn [.reg "R9"] "ADD:64" [.reg "R9", .reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "R9"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R9"] "LOADIDX" [.arrIdx "R14" "R12" 8],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "R13", .reg "R9", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RSI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RCX"] "LOADIDX" [.arrIdx "R14" "RSI" 8],
      .Lopn [.reg "R13"] "MOV^1" [.imm 0],
      .Lopn [.reg "k.4"] "ADCX:64" [.reg "RBP", .reg "RCX", .reg "R13"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "R9"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RAX"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "RBP"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R15"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R12" 8, .reg "RAX"],
      .Lopn [.reg "RBX"] "MOV:64" [.reg "RBX"],
      .Lopn [.reg "R10"] "ADD:64" [.reg "R10", .imm 1],
      .Lopn [.reg "R11"] "SUB:64" [.reg "R11", .imm 1],
      .Lopn [.reg "R11"] "CMP:64" [.reg "R11", .imm 0],
      .Lcond (.reg "NZ") 6,
      .Llabel (.internal) 1073741830,
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.5"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.5"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.1"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "RDI"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.2"],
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

theorem amFused_eq :
    AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody amPhysLit true) = amFusedLit := by
  kernel_rfl

theorem amFusedLit_encodable : encodableLcmd amFusedLit = true := by kernel_rfl

theorem amFusedLit_bytes : encodeLfundefBytes amFusedLit = MpnMulAmShipped.amText := by
  kernel_rfl

/-- **The object bytes of the basecase program are the literal object.** -/
theorem amRowsObj_eq : MpnMulAmFront.amRowsObj = some MpnMulAmShipped.amObj := by
  have hl : MpnMulAmFront.amRowsLprog = some (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbi amCom MpnMulAmFront.amRowsName (argName 0) [argName 1, argName 2]
        (fun _ => none) (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"] [64, 64, 64, 64, 64])
      (saveRdx := true))) := by
    rw [MpnMulAmFront.amRowsLprog, bcProgC_eq]; rfl
  have hb : (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbi amCom MpnMulAmFront.amRowsName (argName 0) [argName 1, argName 2]
        (fun _ => none) (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"] [64, 64, 64, 64, 64])
      (saveRdx := true))).lp_funcs
      = [(MpnMulAmFront.amRowsName, { (ComL.toLfundefPhysAbi amCom (argName 0) [argName 1, argName 2]
          (fun _ => none) (fun _ => none) ["RDI", "RSI", "RDX", "RCX", "R8"]
          [64, 64, 64, 64, 64]) with lfd_body := amFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbi, List.map_cons, List.map_nil,
      amPhysAbi_eq, amFused_eq]
  rw [MpnMulAmFront.amRowsObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some, encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, amFusedLit_encodable])]
  rw [MpnMulAmShipped.amObj_eq, ← amFusedLit_bytes, encodeLprog, hb]
  rfl

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm
