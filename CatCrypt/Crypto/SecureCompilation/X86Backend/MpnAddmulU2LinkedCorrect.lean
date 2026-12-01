/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2ExportTerm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_addmul_1_u2_loop_owned` on its bytes

`MpnAddmulU2BytesValue.am_halts` runs the decoded object to its `ret` with the model fold
`amFold` of the entry words in `rp` and its carry limb in `%rax`; `amFold_val` gives its value.
This module derives the separation from a numeric address layout of `rp`, `up` and the `240`
frame bytes (`AMLayout`), and joins the exporter term `MpnAddmulU2ExportTerm.amU2ObjBytes_eq`:
the theorem is about the bytes the front-generated program encodes to, in the form of
`MpnAddSubExportTerm.mpn_add_n_linked_correct`.

The count argument `%rdx` is the block count `k`: the kernel accumulates `2k` limbs; the
multiplier is `%rcx`. The `2k` words of `rp` and of `up` are disjoint.

## Main results

* `amSep_of_layout`: the word-level separation from an address layout.
* `mpn_addmul_1_u2_bytes_correct`: from every entry state with the `2k` words separated, the
  machine halts with `value(rp'[0..2k)) + cy · 2^(64·2k) = value(rp[0..2k)) +
  value(up[0..2k)) · v`, `cy = %rax`, `%rsp` and the callee-saved registers restored, and no
  byte written outside the frame and the `2k` words of `rp`.
* `mpn_addmul_1_u2_linked_correct`: the same from a layout, with the object bytes the exporter
  emits for `MpnAddmulUnrollFront.addmulULprog 2`, for every block count `k`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect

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

/-- **A layout of the arguments.** With the entry stack pointer `E`: the `n` words of `rp` and
    `up` and the `240` bytes below `E` lie in the address space without wrapping; the words of
    `rp` and `up` are disjoint from each other and from the frame. -/
structure AMLayout (E RP UP : BitVec 64) (n : Nat) : Prop where
  rpFit : RP.toNat + 8 * n < 2 ^ 64
  upFit : UP.toNat + 8 * n < 2 ^ 64
  frFit : 240 ≤ E.toNat
  rpUp : RP.toNat + 8 * n ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat
  rpFr : RP.toNat + 8 * n ≤ E.toNat - 240 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * n ≤ E.toNat - 240 ∨ E.toNat ≤ UP.toNat

theorem amOffs_range : ∀ o ∈ amOffs, -128 ≤ o ∧ o ≤ 104 := by decide

/-- A byte of a frame word at offset `o ≥ -128` lies within `L` bytes of `SP - 128` when
    `o + 136 ≤ L`. -/
theorem inFr_of_slot128 (SP x : BitVec 64) (o : Int) (L : Nat) (ho : -128 ≤ o ∧ o + 136 ≤ L)
    (hL : L < 2 ^ 64) (hx : InRange8 (at' SP o) x) : (x - at' SP (-128)).toNat < L := by
  unfold InRange8 at hx
  have e : x - at' SP (-128) = (x - at' SP o) + BitVec.ofNat 64 (o + 128).toNat := by
    have hc : BitVec.ofInt 64 o = BitVec.ofInt 64 (-128) + BitVec.ofNat 64 (o + 128).toNat := by
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
      congr 1
      omega
    simp only [at', hc]
    abel
  rw [e, BitVec.toNat_add]
  generalize (x - at' SP o).toNat = d at hx ⊢
  have h128 : (BitVec.ofNat 64 (o + 128).toNat).toNat = (o + 128).toNat := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [h128, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`AMSep` from a layout** (frame base `E - 112`, `240` frame bytes). -/
theorem amSep_of_layout {E RP UP : BitVec 64} {n : Nat} (h : AMLayout E RP UP n) :
    AMSep (at' E (-112)) RP UP n := by
  have hr := h.rpFit
  have hu := h.upFit
  have hf := h.frFit
  have hE := E.isLt
  have hru := h.rpUp
  have hrf := h.rpFr
  have huf := h.upFr
  have hsl : ∀ o ∈ amOffs,
      ((at' (at' E (-112)) o).toNat : Int) = E.toNat - 112 + o ∧ -128 ≤ o ∧ o ≤ 104 := by
    intro o ho
    have := amOffs_range o ho
    exact ⟨toNat_slot E 112 240 hf o (by omega) (by omega), this⟩
  refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i j hi hj hij
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix RP j (by omega)] <;> omega
  · intro i hi o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix RP i (by omega)]) <;> omega
  · intro i j hi hj
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix UP j (by omega)] <;> omega
  · intro j hj o ho
    obtain ⟨h1, h2, h3⟩ := hsl o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix UP j (by omega)]) <;> omega
  · intro o ho x hx
    have := amOffs_range o ho
    exact inFr_of_slot128 _ x o 240 (by omega) (by decide) hx

/-- **The two-limb `addmul_1` kernel accumulates the product and returns the carry limb.** The
    object (`amU2Obj`) is the ELF wrapping of `amU2Text`, whose bytes decode to `amU2Dec`; from
    every entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`, `%rsi`, `%rdx`,
    `%rcx` and the `2k` words separated (`AMSep`, frame base `%rsp - 112`), the address machine
    halts on `amU2Dec` with `value(rp'[0..2k)) + %rax · 2^(64·2k) = value(rp[0..2k)) +
    value(up[0..2k)) · v` (the words read at the entry), `%rsp` and the callee-saved registers
    as at the entry, and every byte outside the `240` frame bytes below the entry `%rsp` and
    the `2k` words of `rp` as at the entry. -/
theorem mpn_addmul_1_u2_bytes_correct :
    amU2Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u2_loop_owned", text := amU2Text }]
    ∧ decodeLprog amU2Text = some amU2Dec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine amU2Dec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU2BytesValue.Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k)
            s0.mem s'.mem := by
  refine ⟨amU2Obj_eq, amU2Text_decode, ?_⟩
  intro s0 k hrdx hS
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := am_halts s0 k hrdx hS
  obtain ⟨-, hv⟩ := amFold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 k
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ (2 * k) hw, hax, hv]
  simp

/-- **`mpn_addmul_1_u2_loop_owned` from the object list**, in the form of
    `MpnAddSubExportTerm.mpn_add_n_linked_correct`: the object bytes the encoder emits for the
    front-generated program `MpnAddmulUnrollFront.addmulULprog 2` are `amU2Obj`, the ELF
    wrapping of `amU2Text`, which decodes to `amU2Dec`; from every entry state with the block
    count `k` in `%rdx`, the multiplier in `%rcx` and a layout of the `2k` words of `rp` and
    `up` and the `240` frame bytes, the machine halts with `rp + up · v` over `2k` limbs in `rp`
    and the carry limb in `%rax`. -/
theorem mpn_addmul_1_u2_linked_correct :
    MpnAddmulUnrollFront.addmulUObj 2 = some amU2Obj
    ∧ amU2Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u2_loop_owned", text := amU2Text }]
    ∧ decodeLprog amU2Text = some amU2Dec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine amU2Dec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU2BytesValue.Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k)
            s0.mem s'.mem := by
  obtain ⟨h1, h2, h3⟩ := mpn_addmul_1_u2_bytes_correct
  exact ⟨MpnAddmulU2ExportTerm.amU2ObjBytes_eq, h1, h2,
    fun s0 k hc hL => h3 s0 k hc (amSep_of_layout hL)⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect
