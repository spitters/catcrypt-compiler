/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesCorrect

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_mul_basecase_am`: the front's object computes the product

The basecase product over the one-limb `addmul_1` position, compiled as one program by the
carry-selecting nested front and exported without `adcOfFused`, in the form of run 1's linked
theorems (`MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct`): the front's object bytes
are the literal object (`MpnMulAmExportTerm.amRowsObj_eq`), and the end theorem
`MpnMulAmBytesCorrect.mpn_mul_basecase_am_correct` holds of them.

## Main results

* `mpn_mul_basecase_am_linked_correct`: `MpnMulAmFront.amRowsObj = some amObj`, `amObj` is the
  ELF wrapping of `amText`, `amText` decodes to `amDec`, and from every entry state with a
  `MulLayout` and the `un + vn + 1` words of `rp` zero the machine halts with the product in
  `rp`, for every `un` and `vn`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmLinkedCorrect

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesValue (Keeps)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesCorrect (MulLayout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)

/-- **The basecase product over `addmul_1`, linked.** The front-generated object
    (`MpnMulAmFront.amRowsObj`, the carry-selecting nested program exported with the `mulx` and
    chain fusions and without the `ADC` rewrite) is `amObj`, the ELF wrapping of `amText`, which
    decodes to `amDec`; from every entry state with `rp`, `up`, `vp`, `un`, `vn` in `%rdi`,
    `%rsi`, `%rdx`, `%rcx`, `%r8`, a `MulLayout` and the `un + vn + 1` words of `rp` zero, the
    machine halts with `value(rp[0..un+vn)) = value(up[0..un)) · value(vp[0..vn))`,
    `rp[un+vn] = 0`, `%rsp` and the callee-saved registers restored, and every byte outside the
    `240` frame bytes below the entry `%rsp` and the words of `rp` kept. -/
theorem mpn_mul_basecase_am_linked_correct :
    MpnMulAmFront.amRowsObj = some amObj
    ∧ amObj = ElfObject.buildElfObjectMulti [{ name := "mpn_mul_basecase_am", text := amText }]
    ∧ decodeLprog amText = some amDec
    ∧ ∀ (s0 : AState) (un vn : Nat),
      s0.regs "%rcx" = BitVec.ofNat 64 un → s0.regs "%r8" = BitVec.ofNat 64 vn →
      MulLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") un vn →
      (∀ i, i ≤ un + vn → wordsOf s0.mem (s0.regs "%rdi") i = 0) →
      ∃ s', Halts aMachine amDec 0 s0 s'
        ∧ bignumVal ((List.range (un + vn)).map (wordsOf s'.mem (s0.regs "%rdi")))
            = bignumVal ((List.range un).map (wordsOf s0.mem (s0.regs "%rsi")))
              * bignumVal ((List.range vn).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ wordsOf s'.mem (s0.regs "%rdi") (un + vn) = 0
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem :=
  ⟨MpnMulAmExportTerm.amRowsObj_eq, MpnMulAmBytesCorrect.mpn_mul_basecase_am_correct⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmLinkedCorrect
