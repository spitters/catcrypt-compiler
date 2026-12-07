/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# Window frame theorems for the linked kernels of the Karatsuba product

`MpnKaratsubaDenote.karaD_eq_mulBaseD` proves the Karatsuba product correct over the kernels'
denotations `addD`, `subD` and `mulBaseD` for every crossover. A Karatsuba driver calls the
kernels on windows of its operand, result and scratch arrays. This module is the frame half of
that argument (the task's "denotation-level theorem plus a frame theorem"): a call of a linked
kernel whose destination is the window `rp + 8j` of an `N`-word array leaves that array as its
entry words with the window replaced by the kernel's output, which is the kernel's denotation
on the input windows, and keeps every word of any other array disjoint from the window and the
kernel's frame.

The machine-level driver that sequences such calls through the Karatsuba recursion is not
proved here; `MpnMulRowsFrame.mpn_mul_rows_u2_correct` is the sequenced instance for the
basecase rows.

## Main results

* `window_gen`, `kept_gen`: for any run that changes only bytes of a frame interval and of the
  window, the destination words are `take j ++ window ++ drop (j + n)` and every word of a
  disjoint array is kept.
* `mpn_add_n_u2_window`: the linked `mpn_add_n_u2_loop_owned` on a window: the window words and
  the carry limb are `addD` of the operand words.
* `mpn_sub_n_u2_window`: the linked `mpn_sub_n_u2_loop_owned` on a window, for
  `value(b) ≤ value(a)`: the borrow is `0` and the window words are `subD` of the operands.
* `mpn_addmul_1_u2_window`: the linked `mpn_addmul_1_u2_loop_owned` on a window: the window words
  and the carry limb are `addmulD` of the entry window, the operand and the multiplier.
* `mpn_add_n_u1_window`, `mpn_sub_n_u1_window`, `mpn_addmul_1_u1_window`: the same for the
  one-limb kernels, for every limb count.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (toNat_slot ArgLayout)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (addD subD add_denote sub_denote)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote (addmulD addmul_denote)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
  (read64_congr inRange8_toNat ix_ix wordsOf_ix)

/-! ## 1. Generic frames -/

/-- The bytes of the `n` words from `W`. -/
def InWin (W : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ t, t < n ∧ InRange8 (ix W (BitVec.ofNat 64 t)) x

theorem inWin_toNat {W x : BitVec 64} {n : Nat} (hW : W.toNat + 8 * n < 2 ^ 64)
    (h : InWin W n x) : W.toNat ≤ x.toNat ∧ x.toNat < W.toNat + 8 * n := by
  obtain ⟨t, ht, hx⟩ := h
  have e := toNat_ix W t (by omega)
  have := inRange8_toNat (by rw [e]; omega) hx
  rw [e] at this
  omega

/-- **A word of an array disjoint from the window and the frame interval is kept** by a run
    that changes only bytes of the frame `Fr` (within `[lo, up)`) and of the window. -/
theorem kept_gen {lo up : Nat} {Fr : BitVec 64 → Prop}
    (hFr : ∀ x, Fr x → lo ≤ x.toNat ∧ x.toNat < up)
    {W : BitVec 64} {n : Nat} (hW : W.toNat + 8 * n < 2 ^ 64) {m m' : AMem}
    (hK : ∀ x, ¬ Fr x → ¬ InWin W n x → m' x = m x)
    {B : BitVec 64} {n' i : Nat} (hi : i < n') (hB : B.toNat + 8 * n' < 2 ^ 64)
    (hBW : B.toNat + 8 * n' ≤ W.toNat ∨ W.toNat + 8 * n ≤ B.toNat)
    (hBF : B.toNat + 8 * n' ≤ lo ∨ up ≤ B.toNat) :
    wordsOf m' B i = wordsOf m B i := by
  apply read64_congr
  intro x hx
  have ei := toNat_ix B i (by omega)
  have hxr := inRange8_toNat (by rw [ei]; omega) hx
  rw [ei] at hxr
  apply hK x
  · intro hf
    have := hFr x hf
    omega
  · intro ho
    have := inWin_toNat hW ho
    omega

/-- **The window frame.** A run that changes only bytes of the frame `Fr` (within `[lo, up)`,
    disjoint from the `N` words of `rp`) and of the window `rp + 8j` of `n` words leaves the
    `N` words of `rp` as their entry words with the window replaced by the window's words after
    the run. -/
theorem window_gen {lo up : Nat} {Fr : BitVec 64 → Prop}
    (hFr : ∀ x, Fr x → lo ≤ x.toNat ∧ x.toNat < up)
    {RP : BitVec 64} {N j n : Nat} {m m' : AMem} (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hjn : j + n ≤ N) (hRF : RP.toNat + 8 * N ≤ lo ∨ up ≤ RP.toNat)
    (hK : ∀ x, ¬ Fr x → ¬ InWin (ix RP (BitVec.ofNat 64 j)) n x → m' x = m x) :
    (List.range N).map (wordsOf m' RP)
      = ((List.range N).map (wordsOf m RP)).take j
        ++ (List.range n).map (wordsOf m' (ix RP (BitVec.ofNat 64 j)))
        ++ ((List.range N).map (wordsOf m RP)).drop (j + n) := by
  have ej := toNat_ix RP j (by omega)
  have kept : ∀ i, i < N → (i < j ∨ j + n ≤ i) → wordsOf m' RP i = wordsOf m RP i := by
    intro i hi hij
    apply read64_congr
    intro x hx
    have ei := toNat_ix RP i (by omega)
    have hxr := inRange8_toNat (by rw [ei]; omega) hx
    rw [ei] at hxr
    apply hK x
    · intro hf
      have := hFr x hf
      omega
    · intro ho
      have := inWin_toNat (by rw [ej]; omega) ho
      rw [ej] at this
      omega
  have get : ∀ (mm : AMem) i, i < N → ((List.range N).map (wordsOf mm RP))[i]?
      = some (wordsOf mm RP i) := by
    intro mm i hi
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some]
  have lt : (((List.range N).map (wordsOf m RP)).take j).length = j := by
    simp only [List.length_take, List.length_map, List.length_range]; omega
  have lX : (((List.range N).map (wordsOf m RP)).take j
      ++ (List.range n).map (wordsOf m' (ix RP (BitVec.ofNat 64 j)))).length = j + n := by
    simp only [List.length_append, lt, List.length_map, List.length_range]
  apply List.ext_getElem?
  intro i
  rcases Nat.lt_or_ge i (j + n) with c0 | c0
  · rw [List.getElem?_append_left (by rw [lX]; exact c0), get m' i (by omega)]
    rcases Nat.lt_or_ge i j with c1 | c1
    · rw [List.getElem?_append_left (by rw [lt]; exact c1), List.getElem?_take_of_lt c1,
        get m i (by omega), kept i (by omega) (.inl c1)]
    · rw [List.getElem?_append_right (by rw [lt]; exact c1), lt, List.getElem?_map,
        List.getElem?_range (by omega), Option.map_some, wordsOf_ix _ _ _ _ (by omega)]
      congr 2
      omega
  · rw [List.getElem?_append_right (by rw [lX]; exact c0), lX, List.getElem?_drop,
      show j + n + (i - (j + n)) = i by omega]
    rcases Nat.lt_or_ge i N with c4 | c4
    · rw [get m' i c4, get m i c4, kept i c4 (.inr c0)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## 2. The frames of the kernels -/

/-- The frame bytes of the two-limb `add_n` kernel: the `96` bytes below the entry `%rsp`. -/
theorem addFr {E x : BitVec 64} (hE : 96 ≤ E.toNat)
    (h : MpnSubBytesValue.InFrB (at' E (-80)) x) :
    E.toNat - 96 ≤ x.toNat ∧ x.toNat < E.toNat := by
  have hb : ((at' (at' E (-80)) (-16)).toNat : Int) = E.toNat - 80 + (-16) :=
    toNat_slot E 80 96 hE (-16) (by omega) (by omega)
  have key : ∀ b : BitVec 64, (b.toNat : Int) = E.toNat - 80 + (-16) → (x - b).toNat < 96 →
      E.toNat - 96 ≤ x.toNat ∧ x.toNat < E.toNat := by
    intro b hb h
    have hx := x.isLt
    have hE' := E.isLt
    simp only [BitVec.toNat_sub, Nat.reducePow] at h hx hE' ⊢
    omega
  exact key _ hb h

/-- The frame bytes of the two-limb `sub_n` kernel: the `112` bytes below the entry `%rsp`. -/
theorem subFr {E x : BitVec 64} (hE : 112 ≤ E.toNat)
    (h : MpnSubU2BytesValue.InFrB (at' E (-96)) x) :
    E.toNat - 112 ≤ x.toNat ∧ x.toNat < E.toNat := by
  have hb : ((at' (at' E (-96)) (-16)).toNat : Int) = E.toNat - 96 + (-16) :=
    toNat_slot E 96 112 hE (-16) (by omega) (by omega)
  have key : ∀ b : BitVec 64, (b.toNat : Int) = E.toNat - 96 + (-16) → (x - b).toNat < 112 →
      E.toNat - 112 ≤ x.toNat ∧ x.toNat < E.toNat := by
    intro b hb h
    have hx := x.isLt
    have hE' := E.isLt
    simp only [BitVec.toNat_sub, Nat.reducePow] at h hx hE' ⊢
    omega
  exact key _ hb h

/-- The frame bytes of the two-limb `addmul_1` kernel: the `240` bytes below the entry `%rsp`. -/
theorem amFr {E x : BitVec 64} (hE : 240 ≤ E.toNat)
    (h : MpnAddmulU2BytesValue.InFrB (at' E (-112)) x) :
    E.toNat - 240 ≤ x.toNat ∧ x.toNat < E.toNat :=
  MpnMulRowsFrame.inFrB_toNat hE h

/-- The frame bytes of the one-limb `add_n` and `sub_n` kernels: the `80` bytes below the entry
    `%rsp`. -/
theorem add1Fr {E x : BitVec 64} (hE : 80 ≤ E.toNat)
    (h : MpnAddBytesValue.InFrB (at' E (-64)) x) :
    E.toNat - 80 ≤ x.toNat ∧ x.toNat < E.toNat := by
  have hb : ((at' (at' E (-64)) (-16)).toNat : Int) = E.toNat - 64 + (-16) :=
    toNat_slot E 64 80 hE (-16) (by omega) (by omega)
  have key : ∀ b : BitVec 64, (b.toNat : Int) = E.toNat - 64 + (-16) → (x - b).toNat < 80 →
      E.toNat - 80 ≤ x.toNat ∧ x.toNat < E.toNat := by
    intro b hb h
    have hx := x.isLt
    have hE' := E.isLt
    simp only [BitVec.toNat_sub, Nat.reducePow] at h hx hE' ⊢
    omega
  exact key _ hb h

/-- The frame bytes of the one-limb `addmul_1` and `submul_1` kernels: the `208` bytes below the
    entry `%rsp`. -/
theorem am1Fr {E : BitVec 64} (hE : 208 ≤ E.toNat) :
    ∀ x, MpnAddmulU1BytesValue.InFrB (at' E (-80)) x →
      E.toNat - 208 ≤ x.toNat ∧ x.toNat < E.toNat := by
  intro x h
  have hb : ((at' (at' E (-80)) (-128)).toNat : Int) = E.toNat - 80 + (-128) :=
    toNat_slot E 80 208 hE (-128) (by omega) (by omega)
  have key : ∀ b : BitVec 64, (b.toNat : Int) = E.toNat - 80 + (-128) → (x - b).toNat < 208 →
      E.toNat - 208 ≤ x.toNat ∧ x.toNat < E.toNat := by
    intro b hb h
    have hx := x.isLt
    have hE' := E.isLt
    simp only [BitVec.toNat_sub, Nat.reducePow] at h hx hE' ⊢
    omega
  exact key _ hb h

/-! ## 3. The kernels on windows -/

/-- **`mpn_add_n_u2_loop_owned` on a window.** From an entry state with the destination
    `%rdi` the window `rp + 8j` of an `N`-word array (`j + 2k ≤ N`, the array disjoint from the
    `96` frame bytes), the block count `k` and the argument layout of the linked theorem, the
    machine halts with the `N` words of `rp` their entry words with the window replaced, the
    window words and the carry limb `addD` of the operand words, every word of an array
    disjoint from the window and the frame kept, and `%rsp` and the callee-saved registers as
    at the entry. -/
theorem mpn_add_n_u2_window (s0 : AState) (k N j : Nat) (RP : BitVec 64)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hL : ArgLayout 96 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") (2 * k))
    (hdi : s0.regs "%rdi" = ix RP (BitVec.ofNat 64 j)) (hjn : j + 2 * k ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hRF : RP.toNat + 8 * N ≤ (s0.regs "%rsp").toNat - 96 ∨ (s0.regs "%rsp").toNat ≤ RP.toNat) :
    ∃ s', Halts aMachine MpnAddU2Shipped.addU2Dec 0 s0 s'
      ∧ (List.range N).map (wordsOf s'.mem RP)
          = ((List.range N).map (wordsOf s0.mem RP)).take j
            ++ (List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi"))
            ++ ((List.range N).map (wordsOf s0.mem RP)).drop (j + 2 * k)
      ∧ (List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")) ++ [s'.regs "%rax"]
          = addD ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
      ∧ (∀ (B : BitVec 64) (n' i : Nat), i < n' → B.toNat + 8 * n' < 2 ^ 64 →
          (B.toNat + 8 * n' ≤ (s0.regs "%rdi").toNat
            ∨ (s0.regs "%rdi").toNat + 8 * (2 * k) ≤ B.toNat) →
          (B.toNat + 8 * n' ≤ (s0.regs "%rsp").toNat - 96 ∨ (s0.regs "%rsp").toNat ≤ B.toNat) →
          wordsOf s'.mem B i = wordsOf s0.mem B i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R) := by
  have hE := hL.frFit
  obtain ⟨s', hh, hv, -, hsp, hcs, hK⟩ := (MpnAddU2LinkedCorrect.mpn_add_n_u2_linked_correct).2.2.2 s0 k hrcx hL
  have hFr : ∀ x, MpnSubBytesValue.InFrB (at' (s0.regs "%rsp") (-80)) x →
      (s0.regs "%rsp").toNat - 96 ≤ x.toNat ∧ x.toNat < (s0.regs "%rsp").toNat :=
    fun x h => addFr hE h
  have hK' : ∀ x, ¬ MpnSubBytesValue.InFrB (at' (s0.regs "%rsp") (-80)) x →
      ¬ InWin (s0.regs "%rdi") (2 * k) x → s'.mem x = s0.mem x := fun x a b => hK x a b
  refine ⟨s', hh, ?_, ?_, ?_, hsp, hcs⟩
  · rw [hdi] at hK' ⊢
    exact window_gen hFr hfit hjn hRF hK'
  · exact add_denote _ _ ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi"))) _
      (by simp) (by simp) (by rw [List.length_map, List.length_range]; exact hv)
  · intro B n' i hi hB hBW hBF
    exact kept_gen hFr hL.rpFit hK' hi hB hBW hBF

/-- **`mpn_sub_n_u2_loop_owned` on a window**, for operands with `value(b) ≤ value(a)`: as
    `mpn_add_n_u2_window` with the `112` frame bytes, the borrow `0` and the window words
    `subD` of the operand words. -/
theorem mpn_sub_n_u2_window (s0 : AState) (k N j : Nat) (RP : BitVec 64)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hL : ArgLayout 112 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (2 * k))
    (hdi : s0.regs "%rdi" = ix RP (BitVec.ofNat 64 j)) (hjn : j + 2 * k ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hRF : RP.toNat + 8 * N ≤ (s0.regs "%rsp").toNat - 112 ∨ (s0.regs "%rsp").toNat ≤ RP.toNat)
    (hle : bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
      ≤ bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))) :
    ∃ s', Halts aMachine MpnSubU2Shipped.subU2Dec 0 s0 s'
      ∧ (List.range N).map (wordsOf s'.mem RP)
          = ((List.range N).map (wordsOf s0.mem RP)).take j
            ++ (List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi"))
            ++ ((List.range N).map (wordsOf s0.mem RP)).drop (j + 2 * k)
      ∧ (s'.regs "%rax").toNat = 0
      ∧ (List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi"))
          = subD ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
      ∧ (∀ (B : BitVec 64) (n' i : Nat), i < n' → B.toNat + 8 * n' < 2 ^ 64 →
          (B.toNat + 8 * n' ≤ (s0.regs "%rdi").toNat
            ∨ (s0.regs "%rdi").toNat + 8 * (2 * k) ≤ B.toNat) →
          (B.toNat + 8 * n' ≤ (s0.regs "%rsp").toNat - 112 ∨ (s0.regs "%rsp").toNat ≤ B.toNat) →
          wordsOf s'.mem B i = wordsOf s0.mem B i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R) := by
  have hE := hL.frFit
  obtain ⟨s', hh, hv, -, hsp, hcs, hK⟩ := (MpnSubU2LinkedCorrect.mpn_sub_n_u2_linked_correct).2.2.2 s0 k hrcx hL
  have hFr : ∀ x, MpnSubU2BytesValue.InFrB (at' (s0.regs "%rsp") (-96)) x →
      (s0.regs "%rsp").toNat - 112 ≤ x.toNat ∧ x.toNat < (s0.regs "%rsp").toNat :=
    fun x h => subFr hE h
  have hK' : ∀ x, ¬ MpnSubU2BytesValue.InFrB (at' (s0.regs "%rsp") (-96)) x →
      ¬ InWin (s0.regs "%rdi") (2 * k) x → s'.mem x = s0.mem x := fun x a b => hK x a b
  obtain ⟨hb0, hw⟩ := sub_denote _ _ ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
    (s'.regs "%rax") (by simp) hle (by rw [List.length_map, List.length_range]; exact hv)
  refine ⟨s', hh, ?_, hb0, hw, ?_, hsp, hcs⟩
  · rw [hdi] at hK' ⊢
    exact window_gen hFr hfit hjn hRF hK'
  · intro B n' i hi hB hBW hBF
    exact kept_gen hFr hL.rpFit hK' hi hB hBW hBF

/-- **`mpn_addmul_1_u2_loop_owned` on a window**: as `mpn_add_n_u2_window` with the `240` frame
    bytes and the address layout of the linked `addmul_1` theorem; the window words and the
    carry limb are `addmulD` of the entry window words, the operand words and the multiplier. -/
theorem mpn_addmul_1_u2_window (s0 : AState) (k N j : Nat) (RP : BitVec 64)
    (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hL : MpnAddmulU2LinkedCorrect.AMLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi")
      (2 * k))
    (hdi : s0.regs "%rdi" = ix RP (BitVec.ofNat 64 j)) (hjn : j + 2 * k ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hRF : RP.toNat + 8 * N ≤ (s0.regs "%rsp").toNat - 240 ∨ (s0.regs "%rsp").toNat ≤ RP.toNat) :
    ∃ s', Halts aMachine MpnAddmulU2Shipped.amU2Dec 0 s0 s'
      ∧ (List.range N).map (wordsOf s'.mem RP)
          = ((List.range N).map (wordsOf s0.mem RP)).take j
            ++ (List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi"))
            ++ ((List.range N).map (wordsOf s0.mem RP)).drop (j + 2 * k)
      ∧ (List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")) ++ [s'.regs "%rax"]
          = addmulD ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
              ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi"))) (s0.regs "%rcx")
      ∧ (∀ (B : BitVec 64) (n' i : Nat), i < n' → B.toNat + 8 * n' < 2 ^ 64 →
          (B.toNat + 8 * n' ≤ (s0.regs "%rdi").toNat
            ∨ (s0.regs "%rdi").toNat + 8 * (2 * k) ≤ B.toNat) →
          (B.toNat + 8 * n' ≤ (s0.regs "%rsp").toNat - 240 ∨ (s0.regs "%rsp").toNat ≤ B.toNat) →
          wordsOf s'.mem B i = wordsOf s0.mem B i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R) := by
  have hE := hL.frFit
  obtain ⟨s', hh, hv, hsp, hcs, hK⟩ :=
    (MpnAddmulU2LinkedCorrect.mpn_addmul_1_u2_linked_correct).2.2.2 s0 k hrdx hL
  have hFr : ∀ x, MpnAddmulU2BytesValue.InFrB (at' (s0.regs "%rsp") (-112)) x →
      (s0.regs "%rsp").toNat - 240 ≤ x.toNat ∧ x.toNat < (s0.regs "%rsp").toNat :=
    fun x h => amFr hE h
  have hK' : ∀ x, ¬ MpnAddmulU2BytesValue.InFrB (at' (s0.regs "%rsp") (-112)) x →
      ¬ InWin (s0.regs "%rdi") (2 * k) x → s'.mem x = s0.mem x := fun x a b => hK x a b
  refine ⟨s', hh, ?_, ?_, ?_, hsp, hcs⟩
  · rw [hdi] at hK' ⊢
    exact window_gen hFr hfit hjn hRF hK'
  · exact addmul_denote _ _ ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi"))) _ _
      (by simp) (by rw [List.length_map, List.length_range]; exact hv)
  · intro B n' i hi hB hBW hBF
    exact kept_gen hFr hL.rpFit hK' hi hB hBW hBF

/-! ## 4. The one-limb kernels on windows, every limb count -/

/-- **`mpn_add_n_u1_loop_owned` on a window**, for every limb count `n`: as
    `mpn_add_n_u2_window` with the `80` frame bytes. -/
theorem mpn_add_n_u1_window (s0 : AState) (n N j : Nat) (RP : BitVec 64)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 n)
    (hL : ArgLayout 80 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n)
    (hdi : s0.regs "%rdi" = ix RP (BitVec.ofNat 64 j)) (hjn : j + n ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hRF : RP.toNat + 8 * N ≤ (s0.regs "%rsp").toNat - 80 ∨ (s0.regs "%rsp").toNat ≤ RP.toNat) :
    ∃ s', Halts aMachine MpnAddU1Shipped.addU1Dec 0 s0 s'
      ∧ (List.range N).map (wordsOf s'.mem RP)
          = ((List.range N).map (wordsOf s0.mem RP)).take j
            ++ (List.range n).map (wordsOf s'.mem (s0.regs "%rdi"))
            ++ ((List.range N).map (wordsOf s0.mem RP)).drop (j + n)
      ∧ (List.range n).map (wordsOf s'.mem (s0.regs "%rdi")) ++ [s'.regs "%rax"]
          = addD ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
      ∧ (∀ (B : BitVec 64) (n' i : Nat), i < n' → B.toNat + 8 * n' < 2 ^ 64 →
          (B.toNat + 8 * n' ≤ (s0.regs "%rdi").toNat
            ∨ (s0.regs "%rdi").toNat + 8 * n ≤ B.toNat) →
          (B.toNat + 8 * n' ≤ (s0.regs "%rsp").toNat - 80 ∨ (s0.regs "%rsp").toNat ≤ B.toNat) →
          wordsOf s'.mem B i = wordsOf s0.mem B i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R) := by
  have hE := hL.frFit
  obtain ⟨s', hh, hv, -, hsp, hcs, hK⟩ :=
    (MpnAddU1LinkedCorrect.mpn_add_n_u1_linked_correct).2.2.2 s0 n hrcx hL
  have hFr : ∀ x, MpnAddBytesValue.InFrB (at' (s0.regs "%rsp") (-64)) x →
      (s0.regs "%rsp").toNat - 80 ≤ x.toNat ∧ x.toNat < (s0.regs "%rsp").toNat :=
    fun x h => add1Fr hE h
  have hK' : ∀ x, ¬ MpnAddBytesValue.InFrB (at' (s0.regs "%rsp") (-64)) x →
      ¬ InWin (s0.regs "%rdi") n x → s'.mem x = s0.mem x := fun x a b => hK x a b
  refine ⟨s', hh, ?_, ?_, ?_, hsp, hcs⟩
  · rw [hdi] at hK' ⊢
    exact window_gen hFr hfit hjn hRF hK'
  · exact add_denote _ _ ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi"))) _
      (by simp) (by simp) (by rw [List.length_map, List.length_range]; exact hv)
  · intro B n' i hi hB hBW hBF
    exact kept_gen hFr hL.rpFit hK' hi hB hBW hBF

/-- **`mpn_sub_n_u1_loop_owned` on a window**, for every limb count `n` and operands with
    `value(b) ≤ value(a)`: as `mpn_sub_n_u2_window` with the `80` frame bytes. -/
theorem mpn_sub_n_u1_window (s0 : AState) (n N j : Nat) (RP : BitVec 64)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 n)
    (hL : ArgLayout 80 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n)
    (hdi : s0.regs "%rdi" = ix RP (BitVec.ofNat 64 j)) (hjn : j + n ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hRF : RP.toNat + 8 * N ≤ (s0.regs "%rsp").toNat - 80 ∨ (s0.regs "%rsp").toNat ≤ RP.toNat)
    (hle : bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
      ≤ bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))) :
    ∃ s', Halts aMachine MpnSubU1Shipped.subU1Dec 0 s0 s'
      ∧ (List.range N).map (wordsOf s'.mem RP)
          = ((List.range N).map (wordsOf s0.mem RP)).take j
            ++ (List.range n).map (wordsOf s'.mem (s0.regs "%rdi"))
            ++ ((List.range N).map (wordsOf s0.mem RP)).drop (j + n)
      ∧ (s'.regs "%rax").toNat = 0
      ∧ (List.range n).map (wordsOf s'.mem (s0.regs "%rdi"))
          = subD ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
      ∧ (∀ (B : BitVec 64) (n' i : Nat), i < n' → B.toNat + 8 * n' < 2 ^ 64 →
          (B.toNat + 8 * n' ≤ (s0.regs "%rdi").toNat
            ∨ (s0.regs "%rdi").toNat + 8 * n ≤ B.toNat) →
          (B.toNat + 8 * n' ≤ (s0.regs "%rsp").toNat - 80 ∨ (s0.regs "%rsp").toNat ≤ B.toNat) →
          wordsOf s'.mem B i = wordsOf s0.mem B i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R) := by
  have hE := hL.frFit
  obtain ⟨s', hh, hv, -, hsp, hcs, hK⟩ :=
    (MpnSubU1LinkedCorrect.mpn_sub_n_u1_linked_correct).2.2.2 s0 n hrcx hL
  have hFr : ∀ x, MpnAddBytesValue.InFrB (at' (s0.regs "%rsp") (-64)) x →
      (s0.regs "%rsp").toNat - 80 ≤ x.toNat ∧ x.toNat < (s0.regs "%rsp").toNat :=
    fun x h => add1Fr hE h
  have hK' : ∀ x, ¬ MpnAddBytesValue.InFrB (at' (s0.regs "%rsp") (-64)) x →
      ¬ InWin (s0.regs "%rdi") n x → s'.mem x = s0.mem x := fun x a b => hK x a b
  obtain ⟨hb0, hw⟩ := sub_denote _ _ ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
    (s'.regs "%rax") (by simp) hle (by rw [List.length_map, List.length_range]; exact hv)
  refine ⟨s', hh, ?_, hb0, hw, ?_, hsp, hcs⟩
  · rw [hdi] at hK' ⊢
    exact window_gen hFr hfit hjn hRF hK'
  · intro B n' i hi hB hBW hBF
    exact kept_gen hFr hL.rpFit hK' hi hB hBW hBF

/-- **`mpn_addmul_1_u1_loop_owned` on a window**, for every limb count `n`: as
    `mpn_addmul_1_u2_window` with the `208` frame bytes. -/
theorem mpn_addmul_1_u1_window (s0 : AState) (n N j : Nat) (RP : BitVec 64)
    (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 n)
    (hL : MpnAddmulU1LinkedCorrect.AM1Layout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") n)
    (hdi : s0.regs "%rdi" = ix RP (BitVec.ofNat 64 j)) (hjn : j + n ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64)
    (hRF : RP.toNat + 8 * N ≤ (s0.regs "%rsp").toNat - 208 ∨ (s0.regs "%rsp").toNat ≤ RP.toNat) :
    ∃ s', Halts aMachine MpnAddmulU1Shipped.amU1Dec 0 s0 s'
      ∧ (List.range N).map (wordsOf s'.mem RP)
          = ((List.range N).map (wordsOf s0.mem RP)).take j
            ++ (List.range n).map (wordsOf s'.mem (s0.regs "%rdi"))
            ++ ((List.range N).map (wordsOf s0.mem RP)).drop (j + n)
      ∧ (List.range n).map (wordsOf s'.mem (s0.regs "%rdi")) ++ [s'.regs "%rax"]
          = addmulD ((List.range n).map (wordsOf s0.mem (s0.regs "%rdi")))
              ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi"))) (s0.regs "%rcx")
      ∧ (∀ (B : BitVec 64) (n' i : Nat), i < n' → B.toNat + 8 * n' < 2 ^ 64 →
          (B.toNat + 8 * n' ≤ (s0.regs "%rdi").toNat
            ∨ (s0.regs "%rdi").toNat + 8 * n ≤ B.toNat) →
          (B.toNat + 8 * n' ≤ (s0.regs "%rsp").toNat - 208 ∨ (s0.regs "%rsp").toNat ≤ B.toNat) →
          wordsOf s'.mem B i = wordsOf s0.mem B i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R) := by
  have hE := hL.frFit
  obtain ⟨s', hh, hv, hsp, hcs, hK⟩ :=
    (MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct).2.2.2 s0 n hrdx hL
  have hFr := am1Fr hE
  have hK' : ∀ x, ¬ MpnAddmulU1BytesValue.InFrB (at' (s0.regs "%rsp") (-80)) x →
      ¬ InWin (s0.regs "%rdi") n x → s'.mem x = s0.mem x := fun x a b => hK x a b
  refine ⟨s', hh, ?_, ?_, ?_, hsp, hcs⟩
  · rw [hdi] at hK' ⊢
    exact window_gen hFr hfit hjn hRF hK'
  · exact addmul_denote _ _ ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi"))) _ _
      (by simp) (by rw [List.length_map, List.length_range]; exact hv)
  · intro B n' i hi hB hBW hBF
    exact kept_gen hFr hL.rpFit hK' hi hB hBW hBF

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame
