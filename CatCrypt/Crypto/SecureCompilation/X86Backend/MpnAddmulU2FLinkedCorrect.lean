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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb `addmul_1` without the `ADC` rewrite: the front's object

`MpnFusedUnrollFront.addmulUFObj 2` exports run 1's front program without `adcOfFused`.
Up to the fusions the export is run 1's (`MpnAddmulU2ExportTerm.amU2PhysAbi_eq`); the fused body, its
encodability and its bytes are evaluated by the kernel, so the object is
`MpnAddmulU2FShipped.amU2FObj` (`amU2FObjBytes_eq`). With `MpnAddmulU2FBytesValue.amF_halts` and
run 1's layout this gives the linked theorem in the form of `MpnAddmulU2LinkedCorrect.mpn_addmul_1_u2_linked_correct`.

## Main results

* `amU2FObjBytes_eq`: `MpnFusedUnrollFront.addmulUFObj 2 = some amU2FObj`.
* `mpn_addmul_1_u2F_linked_correct`: the linked theorem, for every limb count.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (toNat_slot)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FBytesValue (amF_halts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront (addmulUName)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2ExportTerm
  (amU2Com addmulUProg_two amU2PhysLit amU2PhysAbi_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The fused chains and the bytes -/

/-- The physical body after the chain fusion. -/
def amU2FFusedLit : Lcmd := ([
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
      .Lopn [.reg "R15"] "MOVQ" [.reg "qsave.RCX"],
      .Lopn [.reg "k.4"] "MOVQ" [.reg "R15"],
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
      .Lopn [.reg "R13"] "LOADIDX" [.arrIdx "R14" "R15" 8],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "R15"],
      .Lopn [.reg "RBP"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R10"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX", .reg "RCX"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R10"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX"] "MUL:64" [.reg "RCX", .reg "R15"],
      .Lopn [.reg "RAX"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R15"] "MOVQ" [.reg "RDX"],
      .Lopn [.reg "RDX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "R14"] "MOV:64" [.reg "k.4"],
      .Lopn [.reg "RCX", .reg "RCX"] "MULX" [.reg "R14"],
      .Lopn [.reg "RDX"] "MOVQ" [.reg "R15"],
      .Lopn [.reg "R12"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R9"] "ADCX:64" [.reg "RBP", .reg "k.2", .reg "RCX"],
      .Lopn [.reg "RCX"] "ADCX:64" [.reg "RAX", .reg "R10", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.imm 0],
      .Lopn [.reg "RDI"] "ADCX:64" [.reg "RAX", .reg "RAX", .reg "__cfflag"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R12"],
      .Lopn [.reg "RAX"] "ADD:64" [.reg "RAX", .reg "RDI"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "RAX"],
      .Lopn [.reg "RAX"] "MOV^1" [.imm 0],
      .Lopn [.reg "RBP"] "ADCX:64" [.reg "R11", .reg "R9", .reg "RAX"],
      .Lopn [.reg "RAX"] "ADCX:64" [.reg "R13", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "RDI"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "RBP"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.3"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "R15" 8, .reg "RAX"],
      .Lopn [.reg "k.2"] "MOV:64" [.reg "RDI"],
      .Lopn [.reg "R15"] "MOV:64" [.reg "k.1"],
      .Lopn [.reg "R15"] "ADD:64" [.reg "R15", .imm 1],
      .Lopn [.reg "k.1"] "MOV:64" [.reg "R15"],
      .Lopn [.reg "R8"] "SUB:64" [.reg "R8", .imm 1],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.0"],
      .Lopn [.reg "R8"] "CMP:64" [.reg "R8", .reg "k.4"],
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

theorem amU2FFused_eq : AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody amU2PhysLit true) = amU2FFusedLit := by
  kernel_rfl

theorem amU2FFusedLit_encodable : encodableLcmd amU2FFusedLit = true := by kernel_rfl

theorem amU2FFusedLit_bytes : encodeLfundefBytes amU2FFusedLit = amU2FText := by
  kernel_rfl

/-- **The object bytes without the `ADC` rewrite are the literal object.** -/
theorem amU2FObjBytes_eq : MpnFusedUnrollFront.addmulUFObj 2 = some amU2FObj := by
  have hl : MpnFusedUnrollFront.addmulULprogF 2 = some (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU2Com (addmulUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true))) := by
    rw [MpnFusedUnrollFront.addmulULprogF, MpnFusedUnrollFront.exportAmF, addmulUProg_two]; rfl
  have hb : (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU2Com (addmulUName 2) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true))).lp_funcs
      = [(addmulUName 2, { (ComL.toLfundefPhysAbiScalarAcc amU2Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := amU2FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      amU2PhysAbi_eq, amU2FFused_eq]
  rw [MpnFusedUnrollFront.addmulUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, amU2FFusedLit_encodable])]
  rw [amU2FObj_eq, ← amU2FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 2. The linked theorem -/

/-- **The two-limb `addmul_1` without the `ADC` rewrite, from the object list**, in the form of
    `MpnAddmulU2LinkedCorrect.mpn_addmul_1_u2_linked_correct`, about the object of `MpnFusedUnrollFront.addmulULprogF 2`. -/
theorem mpn_addmul_1_u2F_linked_correct :
    MpnFusedUnrollFront.addmulUFObj 2 = some amU2FObj
    ∧ amU2FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u2_loop_owned", text := amU2FText }]
    ∧ decodeLprog amU2FText = some amU2FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine amU2FDec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU2BytesValue.Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k)
            s0.mem s'.mem := by
  refine ⟨amU2FObjBytes_eq, amU2FObj_eq, amU2FText_decode, ?_⟩
  intro s0 k hrdx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := amF_halts s0 k hrdx (amSep_of_layout hL)
  obtain ⟨-, hv⟩ := amFold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 k
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ (2 * k) hw, hax, hv]
  simp

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FLinkedCorrect
