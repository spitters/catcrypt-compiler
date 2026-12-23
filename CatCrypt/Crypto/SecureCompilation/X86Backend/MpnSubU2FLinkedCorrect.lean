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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb `sub_n` without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.subUFObj 2` exports run 1's front program without `adcOfFused`.
Up to the fusions the export is run 1's (`MpnSubU2ExportTerm.subU2PhysAbi_eq`); the fused body, its
encodability and its bytes are evaluated by the kernel, so the object is
`MpnSubU2FShipped.subU2FObj` (`subU2FObjBytes_eq`). With `MpnSubU2FBytesValue.s2F_halts` and
run 1's layout this gives the linked theorem in the form of `MpnSubU2LinkedCorrect.mpn_sub_n_u2_linked_correct`.

## Main results

* `subU2FObjBytes_eq`: `MpnFusedUnrollFront.subUFObj 2 = some subU2FObj`.
* `mpn_sub_n_u2F_linked_correct`: the linked theorem, for every limb count.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (arr wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect
  (cells_arr disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect
  (ArgLayout toNat_slot inFr_of_slot cells_words)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2LinkedCorrect
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FBytesValue (s2F_halts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront (subUName)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2ExportTerm
  (subU2Com subUProg_two subU2PhysLit subU2PhysAbi_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The fused chains and the bytes -/

/-- The physical body after the chain fusion. -/
def subU2FFusedLit : Lcmd := ([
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
      .Lopn [.reg "RDX"] "ADCX:64" [.reg "R9", .reg "R10", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "R11", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "__cfflag"],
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

theorem subU2FFused_eq : AdxChainFuse.fuseAdxChainBody subU2PhysLit = subU2FFusedLit := by
  kernel_rfl

theorem subU2FFusedLit_encodable : encodableLcmd subU2FFusedLit = true := by kernel_rfl

theorem subU2FFusedLit_bytes : encodeLfundefBytes subU2FFusedLit = subU2FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem subU2FObjBytes_eq : MpnFusedUnrollFront.subUFObj 2 = some subU2FObj := by
  have hl : MpnFusedUnrollFront.subULprogF 2 = some (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU2Com (subUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64])) := by
    rw [MpnFusedUnrollFront.subULprogF, MpnFusedUnrollFront.exportUF, subUProg_two]; rfl
  have hb : (AdxChainFuse.fuseAdxChain
      (ComL.toLprogPhysAbiScalarAcc subU2Com (subUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64])).lp_funcs
      = [(subUName 2, { (ComL.toLfundefPhysAbiScalarAcc subU2Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := subU2FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      subU2PhysAbi_eq, subU2FFused_eq]
  rw [MpnFusedUnrollFront.subUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, subU2FFusedLit_encodable])]
  rw [subU2FObj_eq, ← subU2FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 2. The linked theorem -/

/-- **The two-limb `sub_n` without the `ADC` rewrite, from the object list**, in the form of
    `MpnSubU2LinkedCorrect.mpn_sub_n_u2_linked_correct`, about the object of `MpnFusedUnrollFront.subULprogF 2`. -/
theorem mpn_sub_n_u2F_linked_correct :
    MpnFusedUnrollFront.subUFObj 2 = some subU2FObj
    ∧ subU2FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u2_loop_owned", text := subU2FText }]
    ∧ decodeLprog subU2FText = some subU2FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rcx" = BitVec.ofNat 64 k →
      ArgLayout 112 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") (2 * k) →
      ∃ s', Halts aMachine subU2FDec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnSubU2BytesValue.Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem
            s'.mem := by
  refine ⟨subU2FObjBytes_eq, subU2FObj_eq, subU2FText_decode, ?_⟩
  intro s0 k hrcx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := s2F_halts s0 k hrcx (s2Sep_of_layout hL)
  obtain ⟨hv, hc⟩ := MpnCarryIdiomsHand.subFold_val_hand
    (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi"))) (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx")))
    (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi"))) 0#64 (by decide) (2 * k) le_rfl
  refine ⟨s', hh, ?_, by rw [hax]; exact hc, hsp, hcs, hk⟩
  rw [cells_words _ _ (2 * k) _ hw, hax,
    ← cells_arr (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rdx")) le_rfl,
    ← cells_arr (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rsi")) le_rfl]
  simpa using hv

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FLinkedCorrect
