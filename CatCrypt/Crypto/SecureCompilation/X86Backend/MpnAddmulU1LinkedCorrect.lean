/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1ExportTerm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb-per-trip `mpn_addmul_1_u1_loop_owned` on its bytes, every limb count

`MpnAddmulU1BytesValue.am1_halts` runs the decoded object to its `ret` with the model fold
`am1Fold` of the entry words in `rp` and its carry limb in `%rax`; `am1Fold_val` gives its
value. This module derives the separation from a numeric address layout of `rp`, `up` and the
`208` frame bytes (`AM1Layout`), and joins the exporter term
`MpnAddmulU1ExportTerm.amU1ObjBytes_eq`: the theorem is about the bytes the front-generated
program encodes to, in the form of `MpnAddSubExportTerm.mpn_add_n_linked_correct`.

The count argument `%rdx` is the limb count `n`; the multiplier is `%rcx`. The `n` words of
`rp` and of `up` are disjoint.

## Main results

* `am1Sep_of_layout`: the word-level separation from an address layout.
* `mpn_addmul_1_u1_bytes_correct`: from every entry state with the `n` words separated, the
  machine halts with `value(rp'[0..n)) + cy · 2^(64·n) = value(rp[0..n)) + value(up[0..n)) · v`,
  `cy = %rax`, `%rsp` and the callee-saved registers restored, and no byte written outside the
  frame and the `n` words of `rp`.
* `mpn_addmul_1_u1_linked_correct`: the same from a layout, with the object bytes the exporter
  emits for `MpnAddmulUnrollFront.addmulULprog 1`, for every limb count `n`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect (inFr_of_slot128)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (toNat_slot)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)

/-- **A layout of the arguments.** With the entry stack pointer `E`: the `n` words of `rp` and
    `up` and the `208` bytes below `E` lie in the address space without wrapping; the words of
    `rp` and `up` are disjoint from each other and from the frame. -/
structure AM1Layout (E RP UP : BitVec 64) (n : Nat) : Prop where
  rpFit : RP.toNat + 8 * n < 2 ^ 64
  upFit : UP.toNat + 8 * n < 2 ^ 64
  frFit : 208 ≤ E.toNat
  rpUp : RP.toNat + 8 * n ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat
  rpFr : RP.toNat + 8 * n ≤ E.toNat - 208 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * n ≤ E.toNat - 208 ∨ E.toNat ≤ UP.toNat

theorem am1Offs_range : ∀ o ∈ am1Offs, -128 ≤ o ∧ o ≤ 72 := by decide

/-- **`AM1Sep` from a layout** (frame base `E - 80`, `208` frame bytes). -/
theorem am1Sep_of_layout {E RP UP : BitVec 64} {n : Nat} (h : AM1Layout E RP UP n) :
    AM1Sep (at' E (-80)) RP UP n := by
  have hr := h.rpFit
  have hu := h.upFit
  have hf := h.frFit
  have hE := E.isLt
  have hru := h.rpUp
  have hrf := h.rpFr
  have huf := h.upFr
  have hsl : ∀ o ∈ am1Offs,
      ((at' (at' E (-80)) o).toNat : Int) = E.toNat - 80 + o ∧ -128 ≤ o ∧ o ≤ 72 := by
    intro o ho
    have := am1Offs_range o ho
    exact ⟨toNat_slot E 80 208 hf o (by omega) (by omega), this⟩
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
    have := am1Offs_range o ho
    exact inFr_of_slot128 _ x o 208 (by omega) (by decide) hx

/-- **The one-limb `addmul_1` kernel accumulates the product and returns the carry limb.** The
    object (`amU1Obj`) is the ELF wrapping of `amU1Text`, whose bytes decode to `amU1Dec`; from
    every entry state with `rp`, `up`, the limb count `n` and `v` in `%rdi`, `%rsi`, `%rdx`,
    `%rcx` and the `n` words separated (`AM1Sep`, frame base `%rsp - 80`), the address machine
    halts on `amU1Dec` with `value(rp'[0..n)) + %rax · 2^(64·n) = value(rp[0..n)) +
    value(up[0..n)) · v` (the words read at the entry), `%rsp` and the callee-saved registers as
    at the entry, and every byte outside the `208` frame bytes below the entry `%rsp` and the
    `n` words of `rp` as at the entry. -/
theorem mpn_addmul_1_u1_bytes_correct :
    amU1Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u1_loop_owned", text := amU1Text }]
    ∧ decodeLprog amU1Text = some amU1Dec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rdx" = BitVec.ofNat 64 n →
      AM1Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") n →
      ∃ s', Halts aMachine amU1Dec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU1BytesValue.Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n
            s0.mem s'.mem := by
  refine ⟨amU1Obj_eq, amU1Text_decode, ?_⟩
  intro s0 n hrdx hS
  obtain ⟨s', hh, hw, hax, hsp, hcs, hk⟩ := am1_halts s0 n hrdx hS
  obtain ⟨-, hv⟩ := am1Fold_val (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdi"))
    (s0.regs "%rcx") 0#64 n
  refine ⟨s', hh, ?_, hsp, hcs, hk⟩
  rw [bignumVal_congr _ _ n hw, hax, hv]
  simp

/-- **`mpn_addmul_1_u1_loop_owned` from the object list**, in the form of
    `MpnAddSubExportTerm.mpn_add_n_linked_correct`: the object bytes the encoder emits for the
    front-generated program `MpnAddmulUnrollFront.addmulULprog 1` are `amU1Obj`, the ELF
    wrapping of `amU1Text`, which decodes to `amU1Dec`; from every entry state with the limb
    count `n` in `%rdx`, the multiplier in `%rcx` and a layout of the `n` words of `rp` and `up`
    and the `208` frame bytes, the machine halts with `rp + up · v` over `n` limbs in `rp` and
    the carry limb in `%rax`. -/
theorem mpn_addmul_1_u1_linked_correct :
    MpnAddmulUnrollFront.addmulUObj 1 = some amU1Obj
    ∧ amU1Obj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u1_loop_owned", text := amU1Text }]
    ∧ decodeLprog amU1Text = some amU1Dec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rdx" = BitVec.ofNat 64 n →
      AM1Layout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") n →
      ∃ s', Halts aMachine amU1Dec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU1BytesValue.Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n
            s0.mem s'.mem := by
  obtain ⟨h1, h2, h3⟩ := mpn_addmul_1_u1_bytes_correct
  exact ⟨MpnAddmulU1ExportTerm.amU1ObjBytes_eq, h1, h2,
    fun s0 n hc hL => h3 s0 n hc (am1Sep_of_layout hL)⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect
