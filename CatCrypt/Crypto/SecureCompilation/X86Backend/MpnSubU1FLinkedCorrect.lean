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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `sub_n` without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.subUFObj 1` exports run 1's front program without `adcOfFused`.
Up to the fusions the export is run 1's (`MpnSubU1ExportTerm.subU1PhysAbi_eq`); the fused body, its
encodability and its bytes are evaluated by the kernel, so the object is
`MpnSubU1FShipped.subU1FObj` (`subU1FObjBytes_eq`). With `MpnSubU1FBytesValue.sub1F_halts` and
run 1's layout this gives the linked theorem in the form of `MpnSubU1LinkedCorrect.mpn_sub_n_u1_linked_correct`.

## Main results

* `subU1FObjBytes_eq`: `MpnFusedUnrollFront.subUFObj 1 = some subU1FObj`.
* `mpn_sub_n_u1F_linked_correct`: the linked theorem, for every limb count.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (arr wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (cells_arr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect
  (ArgLayout addSep_of_layout cells_words)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1LinkedCorrect
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FBytesValue (sub1F_halts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront (subUName)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1ExportTerm
  (subU1Com subUProg_one subU1PhysLit subU1PhysAbi_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The fused chains and the bytes -/

/-- The physical body after the chain fusion. -/
def subU1FFusedLit : Lcmd := ([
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
      .Lopn [.reg "R10"] "ADCX:64" [.reg "R8", .reg "R9", .reg "__cfflag"],
      .Lopn [.reg "R8"] "MOV:64" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "R8", .reg "R8", .reg "__cfflag"],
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

theorem subU1FFused_eq : AdxChainFuse.fuseAdxChainBody subU1PhysLit = subU1FFusedLit := by
  kernel_rfl

theorem subU1FFusedLit_encodable : encodableLcmd subU1FFusedLit = true := by kernel_rfl

theorem subU1FFusedLit_bytes : encodeLfundefBytes subU1FFusedLit = subU1FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem subU1FObjBytes_eq : MpnFusedUnrollFront.subUFObj 1 = some subU1FObj := by
  have hl : MpnFusedUnrollFront.subULprogF 1 = some (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU1Com (subUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64])) := by
    rw [MpnFusedUnrollFront.subULprogF, MpnFusedUnrollFront.exportUF, subUProg_one]; rfl
  have hb : (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU1Com (subUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64])).lp_funcs
      = [(subUName 1, { (ComL.toLfundefPhysAbiScalarAcc subU1Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := subU1FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      subU1PhysAbi_eq, subU1FFused_eq]
  rw [MpnFusedUnrollFront.subUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, subU1FFusedLit_encodable])]
  rw [subU1FObj_eq, ← subU1FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 2. The linked theorem -/

/-- **The one-limb `sub_n` without the `ADC` rewrite, from the object list**, in the form of
    `MpnSubU1LinkedCorrect.mpn_sub_n_u1_linked_correct`, about the object of `MpnFusedUnrollFront.subULprogF 1`. -/
theorem mpn_sub_n_u1F_linked_correct :
    MpnFusedUnrollFront.subUFObj 1 = some subU1FObj
    ∧ subU1FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u1_loop_owned", text := subU1FText }]
    ∧ decodeLprog subU1FText = some subU1FDec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rcx" = BitVec.ofNat 64 n →
      ArgLayout 80 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n →
      ∃ s', Halts aMachine subU1FDec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddBytesValue.Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem
            s'.mem := by
  refine ⟨subU1FObjBytes_eq, subU1FObj_eq, subU1FText_decode, ?_⟩
  intro s0 n hrcx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := sub1F_halts s0 n hrcx (addSep_of_layout hL)
  obtain ⟨hv, hc⟩ := MpnCarryIdiomsHand.subFold_val_hand
    (arr n (wordsOf s0.mem (s0.regs "%rsi"))) (arr n (wordsOf s0.mem (s0.regs "%rdx")))
    (arr n (wordsOf s0.mem (s0.regs "%rdi"))) 0#64 (by decide) n le_rfl
  refine ⟨s', hh, ?_, by rw [hax]; exact hc, hsp, hcs, hk⟩
  rw [cells_words _ _ n _ hw, hax, ← cells_arr n n (wordsOf s0.mem (s0.regs "%rdx")) le_rfl,
    ← cells_arr n n (wordsOf s0.mem (s0.regs "%rsi")) le_rfl]
  simpa using hv

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FLinkedCorrect
