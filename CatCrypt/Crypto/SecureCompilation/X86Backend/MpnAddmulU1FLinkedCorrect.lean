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
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `addmul_1` without the `ADC` rewrite: the front's object computes `rp + up · v`

`MpnFusedUnrollFront.addmulUFObj 1` exports run 1's front program `addmulUProg 1` with the `mulx`
and chain fusions and without `adcOfFused`. Up to the fusions the export is run 1's
(`MpnAddmulU1ExportTerm.amU1PhysAbi_eq`); the fused body, its encodability and its bytes are
evaluated by the kernel (`amU1FFused_eq`, `amU1FFusedLit_encodable`, `amU1FFusedLit_bytes`), so
the object is `MpnAddmulU1FShipped.amU1FObj` (`amU1FObjBytes_eq`). With
`MpnAddmulU1FBytesValue.am1F_halts` and run 1's layout this gives the linked theorem in the form
of `MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct`.

## Main results

* `amU1FObjBytes_eq`: `MpnFusedUnrollFront.addmulUFObj 1 = some amU1FObj`.
* `mpn_addmul_1_u1F_linked_correct`: the object computes `rp + up · v` over `n` limbs with the
  carry limb in `%rax`, for every limb count `n`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront (addmulUName)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1ExportTerm
  (amU1Com addmulUProg_one amU1PhysLit amU1PhysAbi_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue (am1F_halts)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue (AM1Sep am1Fold_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect (AM1Layout am1Sep_of_layout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes
  (encodeLfundefBytes encodeLprogChecked encodeLprog encodableLcmd)

/-! ## 1. The fused chains and the bytes -/

/-- The body after the `mulx` fusion and the chain fusion. -/
def amU1FFusedLit : Lcmd := ([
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
      .Lopn [.reg "R12"] "ADCX:64" [.reg "R11", .reg "R11", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R12"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "RCX"] "MOV^1" [.imm 0],
      .Lopn [.reg "R11"] "ADCX:64" [.reg "R10", .reg "R13", .reg "RCX"],
      .Lopn [.reg "RCX"] "MOV:64" [.imm 0],
      .Lopn [.reg "R10"] "ADCX:64" [.reg "RCX", .reg "RCX", .reg "__cfflag"],
      .Lopn [.reg "RCX"] "MOV:64" [.reg "R9"],
      .Lopn [.reg "RCX"] "ADD:64" [.reg "RCX", .reg "R10"],
      .Lopn [.reg "R9"] "SHL:0:64" [.reg "RCX"],
      .Lopn [.reg "R14"] "MOVQ" [.reg "qsave.RDI"],
      .Lopn [.reg "RBX"] "STOREIDX" [.arrIdx "R14" "RSI" 8, .reg "R11"],
      .Lopn [.reg "RAX"] "MOV:64" [.reg "R9"],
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

theorem amU1FFused_eq :
    AdxChainFuse.fuseAdxChainBody (FuseMulHi.fuseMulHiBody amU1PhysLit true) = amU1FFusedLit := by
  kernel_rfl

theorem amU1FFusedLit_encodable : encodableLcmd amU1FFusedLit = true := by kernel_rfl

theorem amU1FFusedLit_bytes : encodeLfundefBytes amU1FFusedLit = amU1FText := by
  kernel_rfl

/-- **The object bytes of the one-limb `addmul_1` without the `ADC` rewrite are the literal
    object.** -/
theorem amU1FObjBytes_eq : MpnFusedUnrollFront.addmulUFObj 1 = some amU1FObj := by
  have hl : MpnFusedUnrollFront.addmulULprogF 1 = some (AdxChainFuse.fuseAdxChain
      (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU1Com (addmulUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true))) := by
    rw [MpnFusedUnrollFront.addmulULprogF, MpnFusedUnrollFront.exportAmF, addmulUProg_one]; rfl
  have hb : (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
      (ComL.toLprogPhysAbiScalarAcc amU1Com (addmulUName 1) (fun _ => none) mpnSeedImm gmpAbiArgs
        [64, 64, 64, 64]) (saveRdx := true))).lp_funcs
      = [(addmulUName 1, { (ComL.toLfundefPhysAbiScalarAcc amU1Com (fun _ => none) mpnSeedImm
          gmpAbiArgs [64, 64, 64, 64]) with lfd_body := amU1FFusedLit })] := by
    simp only [AdxChainFuse.fuseAdxChain, AdxChainFuse.fuseAdxChainFundef,
      FuseMulHi.fuseMulHiLprog, ComL.toLprogPhysAbiScalarAcc, List.map_cons, List.map_nil,
      amU1PhysAbi_eq, amU1FFused_eq]
  rw [MpnFusedUnrollFront.addmulUFObj, MpnLoopBytesEmit.objBytes, hl, Option.bind_some,
    encodeLprogChecked]
  rw [ite_eq_left (by simp [hb, amU1FFusedLit_encodable])]
  rw [amU1FObj_eq, ← amU1FFusedLit_bytes, encodeLprog, hb]
  rfl

/-! ## 2. The linked theorem -/

/-- **The one-limb `addmul_1` without the `ADC` rewrite, from the object list**, in the form of
    `MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct`: the object bytes the encoder emits
    for `MpnFusedUnrollFront.addmulULprogF 1` are `amU1FObj`, the ELF wrapping of `amU1FText`,
    which decodes to `amU1FDec`; from every entry state with the limb count `n` in `%rdx`, the
    multiplier in `%rcx` and a layout of the `n` words of `rp` and `up` and the `208` frame
    bytes, the machine halts with `rp + up · v` over `n` limbs in `rp` and the carry limb in
    `%rax`. -/
theorem mpn_addmul_1_u1F_linked_correct :
    MpnFusedUnrollFront.addmulUFObj 1 = some amU1FObj
    ∧ amU1FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u1_loop_owned", text := amU1FText }]
    ∧ decodeLprog amU1FText = some amU1FDec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rdx" = BitVec.ofNat 64 n →
      AM1Layout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") n →
      ∃ s', Halts aMachine amU1FDec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU1BytesValue.Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n
            s0.mem s'.mem := by
  refine ⟨amU1FObjBytes_eq, amU1FObj_eq, amU1FText_decode, ?_⟩
  intro s0 n hrdx hL
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := am1F_halts s0 n hrdx (am1Sep_of_layout hL)
  obtain ⟨-, hv⟩ := am1Fold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 n
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ n hw, hax, hv]
  simp

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FLinkedCorrect
