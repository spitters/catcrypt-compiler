/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2ExportTerm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_submul_1_u2_loop_owned` on its bytes

`MpnSubmulU2BytesValue.sm_halts` runs the decoded object to its `ret` with the model fold
`smFold` of the entry words in `rp` and its borrow limb in `%rax`; `smFold_val` gives its value.
The separation comes from the address layout of the `addmul_1` kernel
(`MpnAddmulU2LinkedCorrect.AMLayout`, the same frame), and the exporter term
`MpnSubmulU2ExportTerm.smU2ObjBytes_eq` joins the bytes the front-generated program encodes to,
in the form of `MpnAddSubExportTerm.mpn_add_n_linked_correct`.

The count argument `%rdx` is the block count `k`: the kernel subtracts over `2k` limbs; the
multiplier is `%rcx`. The `2k` words of `rp` and of `up` are disjoint.

## Main results

* `mpn_submul_1_u2_bytes_correct`: from every entry state with the `2k` words separated, the
  machine halts with `value(rp'[0..2k)) + value(up[0..2k)) · v = value(rp[0..2k)) +
  b · 2^(64·2k)`, `b = %rax`, `%rsp` and the callee-saved registers restored, and no byte
  written outside the frame and the `2k` words of `rp`.
* `mpn_submul_1_u2_linked_correct`: the same from a layout, with the object bytes the exporter
  emits for `MpnAddmulUnrollFront.submulULprog 2`, for every block count `k`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2LinkedCorrect

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (AMSep Keeps bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect (AMLayout amSep_of_layout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)

/-- **The two-limb `submul_1` kernel subtracts the product and returns the borrow limb.** The
    object (`smU2Obj`) is the ELF wrapping of `smU2Text`, whose bytes decode to `smU2Dec`; from
    every entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`, `%rsi`, `%rdx`,
    `%rcx` and the `2k` words separated (`AMSep`, frame base `%rsp - 112`), the address machine
    halts on `smU2Dec` with `value(rp'[0..2k)) + value(up[0..2k)) · v = value(rp[0..2k)) +
    %rax · 2^(64·2k)` (the words read at the entry), `%rsp` and the callee-saved registers as
    at the entry, and every byte outside the `240` frame bytes below the entry `%rsp` and the
    `2k` words of `rp` as at the entry. -/
theorem mpn_submul_1_u2_bytes_correct :
    smU2Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_submul_1_u2_loop_owned", text := smU2Text }]
    ∧ decodeLprog smU2Text = some smU2Dec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine smU2Dec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  refine ⟨smU2Obj_eq, smU2Text_decode, ?_⟩
  intro s0 k hrdx hS
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := sm_halts s0 k hrdx hS
  obtain ⟨-, hv⟩ := smFold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 k
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ (2 * k) hw, hax, ← hv]
  simp

/-- **`mpn_submul_1_u2_loop_owned` from the object list**, in the form of
    `MpnAddSubExportTerm.mpn_add_n_linked_correct`: the object bytes the encoder emits for the
    front-generated program `MpnAddmulUnrollFront.submulULprog 2` are `smU2Obj`, the ELF
    wrapping of `smU2Text`, which decodes to `smU2Dec`; from every entry state with the block
    count `k` in `%rdx`, the multiplier in `%rcx` and a layout of the `2k` words of `rp` and
    `up` and the `240` frame bytes, the machine halts with `rp - up · v` over `2k` limbs in `rp`
    and the borrow limb in `%rax`. -/
theorem mpn_submul_1_u2_linked_correct :
    MpnAddmulUnrollFront.submulUObj 2 = some smU2Obj
    ∧ smU2Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_submul_1_u2_loop_owned", text := smU2Text }]
    ∧ decodeLprog smU2Text = some smU2Dec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine smU2Dec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  obtain ⟨h1, h2, h3⟩ := mpn_submul_1_u2_bytes_correct
  exact ⟨MpnSubmulU2ExportTerm.smU2ObjBytes_eq, h1, h2,
    fun s0 k hc hL => h3 s0 k hc (amSep_of_layout hL)⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2LinkedCorrect
