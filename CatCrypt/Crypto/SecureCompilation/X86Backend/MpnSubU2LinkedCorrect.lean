/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2ExportTerm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_sub_n_u2_loop_owned` on its bytes: difference and borrow

`MpnSubU2BytesValue.s2_halts` runs the decoded object to its `ret` with the word model
`subFold` of the entry words in `rp` and its borrow in `%rax`. This module reads the value
statement off those words (`MpnCarryIdiomsHand.subFold_val_hand`, no `bv_decide`), derives the
separation from a numeric address layout (`MpnAddSubBytesCorrect.ArgLayout` with the `112`
frame bytes of this kernel), and joins the exporter term `MpnSubU2ExportTerm.subU2ObjBytes_eq`:
the theorem is about the bytes the front-generated program encodes to, in the form of
`MpnAddSubExportTerm.mpn_sub_n_linked_correct`.

The count argument `%rcx` is the block count `k`: the kernel subtracts `2k` limbs.

## Main results

* `s2Sep_of_layout`: the word-level separation from an address layout.
* `mpn_sub_n_u2_bytes_correct`: from every entry state with the `2k` words separated, the
  machine halts with `value(rp[0..2k)) + value(bp[0..2k)) = value(ap[0..2k)) + bw · 2^(64·2k)`,
  `bw = %rax ≤ 1`, `%rsp` and the callee-saved registers restored, and no byte written outside
  the frame and the `2k` words of `rp`.
* `mpn_sub_n_u2_linked_correct`: the same from a layout, with the object bytes the exporter
  emits for `MpnAddSubUnrollFront.subULprog 2`, for every block count `k`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2LinkedCorrect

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

theorem s2Offs_range : ∀ o ∈ s2Offs, -16 ≤ o ∧ o ≤ 88 := by decide

/-- **`S2Sep` from a layout** (frame base `E - 80`, `96` frame bytes). -/
theorem s2Sep_of_layout {E RP AP BP : BitVec 64} {n : Nat} (h : ArgLayout 112 E RP AP BP n) :
    S2Sep (at' E (-96)) RP AP BP n := by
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
  have hsl : ∀ o ∈ s2Offs,
      ((at' (at' E (-96)) o).toNat : Int) = E.toNat - 96 + o ∧ -16 ≤ o ∧ o ≤ 88 := by
    intro o ho
    have := s2Offs_range o ho
    exact ⟨toNat_slot E 96 112 hf o (by omega) (by omega), this⟩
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
    have := s2Offs_range o ho
    exact inFr_of_slot _ x o 112 (by omega) (by decide) hx

/-- **The two-limb sub kernel computes the difference and returns the borrow.** The object
    (`subU2Obj`) is the ELF wrapping of `subU2Text`, whose bytes decode to `subU2Dec`; from
    every entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`, `%rdx`,
    `%rcx` and the `2k` words separated (`S2Sep`, frame base `%rsp - 96`), the address machine
    halts on `subU2Dec` with `value(rp[0..2k)) + value(bp[0..2k)) = value(ap[0..2k)) +
    %rax · 2^(64·2k)` (the source words read at the entry), `%rax ≤ 1`, `%rsp` and the
    callee-saved registers as at the entry, and every byte outside the `112` frame bytes below
    the entry `%rsp` and the `2k` words of `rp` as at the entry. -/
theorem mpn_sub_n_u2_bytes_correct :
    subU2Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u2_loop_owned", text := subU2Text }]
    ∧ decodeLprog subU2Text = some subU2Dec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rcx" = BitVec.ofNat 64 k →
      S2Sep (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
        (2 * k) →
      ∃ s', Halts aMachine subU2Dec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnSubU2BytesValue.Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem
            s'.mem := by
  refine ⟨subU2Obj_eq, subU2Text_decode, ?_⟩
  intro s0 k hrcx hS
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := s2_halts s0 k hrcx hS
  obtain ⟨hv, hc⟩ := MpnCarryIdiomsHand.subFold_val_hand
    (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi"))) (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx")))
    (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi"))) 0#64 (by decide) (2 * k) le_rfl
  refine ⟨s', hh, ?_, by rw [hax]; exact hc, hsp, hcs, hk⟩
  rw [cells_words _ _ (2 * k) _ hw, hax,
    ← cells_arr (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rdx")) le_rfl,
    ← cells_arr (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rsi")) le_rfl]
  simpa using hv

/-- **`mpn_sub_n_u2_loop_owned` from the object list**, in the form of
    `MpnAddSubExportTerm.mpn_sub_n_linked_correct`: the object bytes the encoder emits for the
    front-generated program `MpnAddSubUnrollFront.subULprog 2` are `subU2Obj`, the ELF wrapping
    of `subU2Text`, which decodes to `subU2Dec`; from every entry state with the block count
    `k` in `%rcx` and a layout of the `2k` words of the three arrays and the `112` frame
    bytes, the machine halts with the difference of the `2k`-limb operands in `rp` and the
    borrow in `%rax`. -/
theorem mpn_sub_n_u2_linked_correct :
    MpnAddSubUnrollFront.subUObj 2 = some subU2Obj
    ∧ subU2Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u2_loop_owned", text := subU2Text }]
    ∧ decodeLprog subU2Text = some subU2Dec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rcx" = BitVec.ofNat 64 k →
      ArgLayout 112 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") (2 * k) →
      ∃ s', Halts aMachine subU2Dec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnSubU2BytesValue.Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem
            s'.mem := by
  obtain ⟨h1, h2, h3⟩ := mpn_sub_n_u2_bytes_correct
  exact ⟨MpnSubU2ExportTerm.subU2ObjBytes_eq, h1, h2,
    fun s0 k hc hL => h3 s0 k hc (s2Sep_of_layout hL)⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2LinkedCorrect
