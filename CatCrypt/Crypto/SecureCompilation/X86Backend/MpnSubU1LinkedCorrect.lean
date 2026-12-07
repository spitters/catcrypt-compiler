/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1ExportTerm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb-per-trip `mpn_sub_n_u1_loop_owned` on its bytes: difference and borrow, every count

`MpnSubU1BytesValue.sub1_halts` runs the decoded object to its `ret` with the word model
`subFold` of the entry words in `rp` and its borrow in `%rax`. This module reads the value
statement off those words (`MpnCarryIdiomsHand.subFold_val_hand`, no `bv_decide`), takes the
separation from the address layout of the linked `mpn_add_n_loop_owned`
(`MpnAddSubBytesCorrect.addSep_of_layout`, the same `80` frame bytes) and joins the exporter
term `MpnSubU1ExportTerm.subU1ObjBytes_eq`: the theorem is about the bytes the
front-generated program encodes to, in the form of
`MpnAddSubExportTerm.mpn_add_n_linked_correct`, for every limb count `n`.

## Main results

* `mpn_sub_n_u1_bytes_correct`: from every entry state with the `n` words separated, the
  machine halts with `value(rp[0..n)) + value(bp[0..n)) = value(ap[0..n)) + bw · 2^(64·n)`,
  `bw = %rax ≤ 1`, `%rsp` and the callee-saved registers restored, and no byte written outside
  the frame and the `n` words of `rp`.
* `mpn_sub_n_u1_linked_correct`: the same from a layout, with the object bytes the exporter
  emits for `MpnAddSubUnrollFront.subULprog 1`, for every limb count `n`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1LinkedCorrect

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

/-- **The one-limb sub kernel computes the difference and returns the borrow.** The object
    (`subU1Obj`) is the ELF wrapping of `subU1Text`, whose bytes decode to `subU1Dec`; from
    every entry state with `rp`, `ap`, `bp` and `n` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and the
    `n` words separated (`AddSep`, frame base `%rsp - 64`), the address machine halts on
    `subU1Dec` with `value(rp[0..n)) + value(bp[0..n)) = value(ap[0..n)) + %rax · 2^(64·n)`
    (the source words read at the entry), `%rax ≤ 1`, `%rsp` and the callee-saved registers as
    at the entry, and every byte outside the `80` frame bytes below the entry `%rsp` and the
    `n` words of `rp` as at the entry. -/
theorem mpn_sub_n_u1_bytes_correct :
    subU1Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u1_loop_owned", text := subU1Text }]
    ∧ decodeLprog subU1Text = some subU1Dec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rcx" = BitVec.ofNat 64 n →
      MpnAddBytesValue.AddSep (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi")
        (s0.regs "%rdx") n →
      ∃ s', Halts aMachine subU1Dec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddBytesValue.Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem
            s'.mem := by
  refine ⟨subU1Obj_eq, subU1Text_decode, ?_⟩
  intro s0 n hrcx hS
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := sub1_halts s0 n hrcx hS
  obtain ⟨hv, hc⟩ := MpnCarryIdiomsHand.subFold_val_hand
    (arr n (wordsOf s0.mem (s0.regs "%rsi"))) (arr n (wordsOf s0.mem (s0.regs "%rdx")))
    (arr n (wordsOf s0.mem (s0.regs "%rdi"))) 0#64 (by decide) n le_rfl
  refine ⟨s', hh, ?_, by rw [hax]; exact hc, hsp, hcs, hk⟩
  rw [cells_words _ _ n _ hw, hax, ← cells_arr n n (wordsOf s0.mem (s0.regs "%rdx")) le_rfl,
    ← cells_arr n n (wordsOf s0.mem (s0.regs "%rsi")) le_rfl]
  simpa using hv

/-- **`mpn_sub_n_u1_loop_owned` from the object list**, in the form of
    `MpnAddSubExportTerm.mpn_add_n_linked_correct`: the object bytes the encoder emits for the
    front-generated program `MpnAddSubUnrollFront.subULprog 1` are `subU1Obj`, the ELF wrapping
    of `subU1Text`, which decodes to `subU1Dec`; from every entry state with the limb count `n`
    in `%rcx` and a layout of the `n` words of the three arrays and the `80` frame bytes, the
    machine halts with the difference of the `n`-limb operands in `rp` and the borrow in
    `%rax`. -/
theorem mpn_sub_n_u1_linked_correct :
    MpnAddSubUnrollFront.subUObj 1 = some subU1Obj
    ∧ subU1Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u1_loop_owned", text := subU1Text }]
    ∧ decodeLprog subU1Text = some subU1Dec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rcx" = BitVec.ofNat 64 n →
      ArgLayout 80 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n →
      ∃ s', Halts aMachine subU1Dec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddBytesValue.Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem
            s'.mem := by
  obtain ⟨h1, h2, h3⟩ := mpn_sub_n_u1_bytes_correct
  exact ⟨MpnSubU1ExportTerm.subU1ObjBytes_eq, h1, h2,
    fun s0 n hc hL => h3 s0 n hc (addSep_of_layout hL)⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1LinkedCorrect
