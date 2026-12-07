/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote

@[expose] public section

set_option autoImplicit false

/-!
# The basecase product by rows of the linked `addmul_1`: the frame theorem

`MpnMulRowsDenote.rowsD_eq_mulBaseD` states that GMP's row schedule over the `addmul_1`
denotation is the basecase product. This module ties that schedule to runs of the linked bytes
of `mpn_addmul_1_u2_loop_owned` (`MpnAddmulU2LinkedCorrect.mpn_addmul_1_u2_linked_correct`):
row `j` is a call of the object on the window `rp + 8j` with `up`, the block count `k` and the
multiplier word `vp[j]` (`rowEntry`), followed by the store of the returned carry limb `%rax`
at `rp[j + 2k]` (`rowStore`). The driver itself (the register set-up and the carry store) is a
state transformer here, not bytes: this is the frame theorem that carries the linked theorem
of one row to the whole product.

The frame part is the kernel's `Keeps`: a run changes only the `240` frame bytes below the entry
`%rsp` and the `2k` words of its window; the words of `rp` outside the window, `up` and `vp` are
outside both when the layout (`RowsLayout`) separates them.

## Main results

* `row_frame`: a run of the kernel on the window `rp + 8j` that keeps the bytes outside the
  frame and the window, with the value statement of the linked theorem, followed by the carry
  store, leaves in the `N` words of `rp` the denotation's row step `rowStep`.
* `mpn_mul_rows_u2_correct`: from every entry state with a layout of the `2k + m` words of `rp`
  (zero), the `2k` words of `up`, the `m` words of `vp` and the frame, the row driver over the
  linked object runs `m` rows to a state with the `2k + m` words of `rp` the basecase
  denotation `mulBaseD up vp`, `%rsp` and the callee-saved registers as at the entry, and no
  byte written outside the frame and the words of `rp`.
* `mpn_mul_rows_u2_value`: the same with `value(rp) = value(up) · value(vp)`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped (amU2Dec)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue (InFrB InOutB Keeps)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2LinkedCorrect
  (AMLayout mpn_addmul_1_u2_linked_correct)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (toNat_slot)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (mulBaseD mulBaseD_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote

/-! ## 1. Addresses -/

/-- A word read from two memories that agree on its eight bytes. -/
theorem read64_congr (m m' : AMem) (a : BitVec 64) (h : ∀ x, InRange8 a x → m' x = m x) :
    read64 m' a = read64 m a := by
  have hk : ∀ k, k < 8 → m' (a + BitVec.ofNat 64 k) = m (a + BitVec.ofNat 64 k) := fun k hk =>
    h _ (by simp only [InRange8, toNat_add_sub_self a k hk]; exact hk)
  have h0 : m' a = m a := by simpa using hk 0 (by decide)
  unfold read64
  rw [h0, hk 1 (by decide), hk 2 (by decide), hk 3 (by decide), hk 4 (by decide),
    hk 5 (by decide), hk 6 (by decide), hk 7 (by decide)]

theorem inRange8_toNat {a x : BitVec 64} (ha : a.toNat + 8 ≤ 2 ^ 64) (h : InRange8 a x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8 := by
  have hx := x.isLt
  simp only [InRange8, BitVec.toNat_sub, Nat.reducePow] at h ha hx ⊢
  omega

theorem frB_arith {E x b : BitVec 64} (hE : 240 ≤ E.toNat)
    (hb : (b.toNat : Int) = E.toNat - 112 + (-128)) (h : (x - b).toNat < 240) :
    E.toNat - 240 ≤ x.toNat ∧ x.toNat < E.toNat := by
  have hx := x.isLt
  have hE' := E.isLt
  simp only [BitVec.toNat_sub, Nat.reducePow] at h hx hE' ⊢
  omega

/-- The frame bytes are the `240` bytes below the entry stack pointer `E`. -/
theorem inFrB_toNat {E x : BitVec 64} (hE : 240 ≤ E.toNat) (h : InFrB (at' E (-112)) x) :
    E.toNat - 240 ≤ x.toNat ∧ x.toNat < E.toNat :=
  frB_arith hE (toNat_slot E 112 240 hE (-128) (by omega) (by omega)) h

theorem inOutB_toNat {B x : BitVec 64} {n : Nat} (hB : B.toNat + 8 * n < 2 ^ 64)
    (h : InOutB B n x) : B.toNat ≤ x.toNat ∧ x.toNat < B.toNat + 8 * n := by
  obtain ⟨t, ht, hx⟩ := h
  have e := toNat_ix B t (by omega)
  have := inRange8_toNat (by rw [e]; omega) hx
  rw [e] at this
  omega

theorem ix_ix (B : BitVec 64) (j i : Nat) (h : j + i < 2 ^ 64) :
    ix (ix B (BitVec.ofNat 64 j)) (BitVec.ofNat 64 i) = ix B (BitVec.ofNat 64 (j + i)) := by
  simp only [ix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  congr 2
  push_cast
  ring

theorem wordsOf_ix (m : AMem) (B : BitVec 64) (j i : Nat) (h : j + i < 2 ^ 64) :
    wordsOf m (ix B (BitVec.ofNat 64 j)) i = wordsOf m B (j + i) := by
  simp only [wordsOf]
  rw [ix_ix B j i h]

/-- A byte of the window `rp + 8j` of `n` words is a byte of the `N` words of `rp`. -/
theorem inOutB_window {B x : BitVec 64} {j n N : Nat} (hjn : j + n ≤ N) (hN : N < 2 ^ 64)
    (h : InOutB (ix B (BitVec.ofNat 64 j)) n x) : InOutB B N x := by
  obtain ⟨t, ht, hx⟩ := h
  exact ⟨j + t, by omega, by rw [← ix_ix B j t (by omega)]; exact hx⟩

/-! ## 2. One row -/

/-- **The frame theorem of one row.** A run from `m` to `m'` that keeps every byte outside the
    frame below `E` and the `2k` words of the window `rp + 8j`, with the value statement of the
    linked `addmul_1` theorem for the multiplicand words `a` and the multiplier `v`, followed by
    the store of the carry limb `c` at `rp[j + 2k]`, leaves in the `N` words of `rp` the row
    step `rowStep a acc v j` of their entry words `acc`. -/
theorem row_frame {E RP : BitVec 64} {k N j : Nat} (a : List (BitVec 64)) (v c : BitVec 64)
    (m m' : AMem) (ha : a.length = 2 * k) (hj : j + 2 * k + 1 ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64) (hE : 240 ≤ E.toNat)
    (hfr : RP.toNat + 8 * N ≤ E.toNat - 240 ∨ E.toNat ≤ RP.toNat)
    (hK : Keeps (at' E (-112)) (ix RP (BitVec.ofNat 64 j)) (2 * k) m m')
    (hv : bignumVal ((List.range (2 * k)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j))))
        + c.toNat * (2 ^ 64) ^ (2 * k)
      = bignumVal ((List.range (2 * k)).map (wordsOf m (ix RP (BitVec.ofNat 64 j))))
        + bignumVal a * v.toNat) :
    (List.range N).map (wordsOf (write64 m' (ix RP (BitVec.ofNat 64 (j + 2 * k))) c) RP)
      = rowStep a ((List.range N).map (wordsOf m RP)) v j := by
  have hN : N < 2 ^ 64 := by omega
  have hw : (List.range (2 * k)).map (wordsOf m (ix RP (BitVec.ofNat 64 j)))
      = (((List.range N).map (wordsOf m RP)).drop j).take a.length := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop, ha]
      omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      exact wordsOf_ix _ _ _ _ (by simp at h1; omega)
  have hden := addmul_denote ((List.range (2 * k)).map (wordsOf m (ix RP (BitVec.ofNat 64 j))))
    a ((List.range (2 * k)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j)))) v c (by simp [ha])
    (by rw [List.length_map, List.length_range]; exact hv)
  rw [rowStep, ← hw, ← hden]
  -- the words outside the window and the carry word
  have kept : ∀ i, i < N → (i < j ∨ j + 2 * k ≤ i) →
      read64 m' (ix RP (BitVec.ofNat 64 i)) = read64 m (ix RP (BitVec.ofNat 64 i)) := by
    intro i hi hij
    apply read64_congr
    intro x hx
    have ei := toNat_ix RP i (by omega)
    have hxr := inRange8_toNat (by rw [ei]; omega) hx
    rw [ei] at hxr
    apply hK x
    · intro hf
      have := inFrB_toNat hE hf
      omega
    · intro ho
      have ej := toNat_ix RP j (by omega)
      have := inOutB_toNat (by rw [ej]; omega) ho
      rw [ej] at this
      omega
  have wr : ∀ i, i < N → i ≠ j + 2 * k →
      read64 (write64 m' (ix RP (BitVec.ofNat 64 (j + 2 * k))) c) (ix RP (BitVec.ofNat 64 i))
        = read64 m' (ix RP (BitVec.ofNat 64 i)) := by
    intro i hi hne
    apply read64_write64_of_disjoint
    apply disj_of_toNat <;>
      simp only [toNat_ix RP i (by omega), toNat_ix RP (j + 2 * k) (by omega)] <;> omega
  have lt : (((List.range N).map (wordsOf m RP)).take j).length = j := by
    simp only [List.length_take, List.length_map, List.length_range]; omega
  have lw : ((List.range (2 * k)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j)))).length = 2 * k := by
    simp
  have lhs : ∀ n, n < N →
      ((List.range N).map (wordsOf (write64 m' (ix RP (BitVec.ofNat 64 (j + 2 * k))) c) RP))[n]?
        = some (read64 (write64 m' (ix RP (BitVec.ofNat 64 (j + 2 * k))) c)
            (ix RP (BitVec.ofNat 64 n))) := by
    intro n hn
    simp only [List.getElem?_map, List.getElem?_range, hn, Option.map_some, wordsOf]
  have Lget : ∀ n, n < N → ((List.range N).map (wordsOf m RP))[n]?
      = some (read64 m (ix RP (BitVec.ofNat 64 n))) := by
    intro n hn
    simp only [List.getElem?_map, List.getElem?_range, hn, Option.map_some, wordsOf]
  have lX : (((List.range N).map (wordsOf m RP)).take j
      ++ ((List.range (2 * k)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j))) ++ [c])).length
        = j + 2 * k + 1 := by
    simp only [List.length_append, List.length_take, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    omega
  apply List.ext_getElem?
  intro n
  rcases Nat.lt_or_ge n (j + 2 * k + 1) with c0 | c0
  · rw [List.getElem?_append_left (by rw [lX]; exact c0), lhs n (by omega)]
    rcases Nat.lt_or_ge n j with c1 | c1
    · rw [List.getElem?_append_left (by rw [lt]; exact c1), List.getElem?_take_of_lt c1,
        Lget n (by omega), wr n (by omega) (by omega), kept n (by omega) (.inl c1)]
    · rw [List.getElem?_append_right (by rw [lt]; exact c1), lt]
      rcases Nat.lt_or_ge (n - j) (2 * k) with c2 | c2
      · rw [List.getElem?_append_left (by rw [lw]; exact c2), List.getElem?_map,
          List.getElem?_range c2, Option.map_some, wr n (by omega) (by omega),
          wordsOf_ix _ _ _ _ (by omega)]
        simp only [wordsOf]
        congr 4
        omega
      · have hn : n = j + 2 * k := by omega
        subst hn
        rw [List.getElem?_append_right (by rw [lw]; omega), lw,
          show j + 2 * k - j - 2 * k = 0 by omega, read64_write64_same]
        rfl
  · rw [List.getElem?_append_right (by rw [lX]; exact c0), lX, List.getElem?_drop, ha,
      show j + 2 * k + 1 + (n - (j + 2 * k + 1)) = n by omega]
    rcases Nat.lt_or_ge n N with c4 | c4
    · rw [lhs n c4, Lget n c4, wr n c4 (by omega), kept n c4 (.inr (by omega))]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## 3. The row driver -/

/-- The entry state of row `j`: `%rdi` the window `rp + 8j`, `%rsi` `up`, `%rdx` the block
    count `k`, `%rcx` the multiplier word `vp[j]`; the rest as in `s`. -/
def rowEntry (s : AState) (RP UP VP : BitVec 64) (k j : Nat) : AState :=
  { s with regs := fun r =>
      if r = "%rdi" then ix RP (BitVec.ofNat 64 j)
      else if r = "%rsi" then UP
      else if r = "%rdx" then BitVec.ofNat 64 k
      else if r = "%rcx" then read64 s.mem (ix VP (BitVec.ofNat 64 j))
      else s.regs r }

/-- After the call of row `j`: the carry limb `%rax` stored at `rp[j + 2k]`. -/
def rowStore (s : AState) (RP : BitVec 64) (k j : Nat) : AState :=
  { s with mem := write64 s.mem (ix RP (BitVec.ofNat 64 (j + 2 * k))) (s.regs "%rax") }

/-- **The row driver over the linked object.** `RowsRun RP UP VP k j s s'`: from `s`, rows
    `0 .. j - 1`, each a halting run of the decoded `addmul_1` object from `rowEntry` followed
    by `rowStore`, reach `s'`. -/
def RowsRun (RP UP VP : BitVec 64) (k : Nat) : Nat → AState → AState → Prop
  | 0, s, s' => s' = s
  | j + 1, s, s' => ∃ t u, RowsRun RP UP VP k j s t
      ∧ Halts aMachine amU2Dec 0 (rowEntry t RP UP VP k j) u ∧ s' = rowStore u RP k j

/-- **A layout of the product.** With the entry stack pointer `E`: the `n + m` words of `rp`,
    the `n` words of `up`, the `m` words of `vp` and the `240` bytes below `E` lie in the
    address space without wrapping; `rp` is disjoint from `up`, `vp` and the frame, and `up` and
    `vp` from the frame (`up` and `vp` may overlap). -/
structure RowsLayout (E RP UP VP : BitVec 64) (n m : Nat) : Prop where
  rpFit : RP.toNat + 8 * (n + m) < 2 ^ 64
  upFit : UP.toNat + 8 * n < 2 ^ 64
  vpFit : VP.toNat + 8 * m < 2 ^ 64
  frFit : 240 ≤ E.toNat
  rpUp : RP.toNat + 8 * (n + m) ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat
  rpVp : RP.toNat + 8 * (n + m) ≤ VP.toNat ∨ VP.toNat + 8 * m ≤ RP.toNat
  rpFr : RP.toNat + 8 * (n + m) ≤ E.toNat - 240 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * n ≤ E.toNat - 240 ∨ E.toNat ≤ UP.toNat
  vpFr : VP.toNat + 8 * m ≤ E.toNat - 240 ∨ E.toNat ≤ VP.toNat

/-- A word of an array outside the frame and the words of `rp` is kept. -/
theorem kept_word {E RP B : BitVec 64} {N n i : Nat} {m m' : AMem} (hE : 240 ≤ E.toNat)
    (hRP : RP.toNat + 8 * N < 2 ^ 64) (hB : B.toNat + 8 * n < 2 ^ 64) (hi : i < n)
    (hBR : RP.toNat + 8 * N ≤ B.toNat ∨ B.toNat + 8 * n ≤ RP.toNat)
    (hBF : B.toNat + 8 * n ≤ E.toNat - 240 ∨ E.toNat ≤ B.toNat)
    (hK : Keeps (at' E (-112)) RP N m m') :
    wordsOf m' B i = wordsOf m B i := by
  apply read64_congr
  intro x hx
  have ei := toNat_ix B i (by omega)
  have hxr := inRange8_toNat (by rw [ei]; omega) hx
  rw [ei] at hxr
  apply hK x
  · intro hf
    have := inFrB_toNat hE hf
    omega
  · intro ho
    have := inOutB_toNat hRP ho
    omega

theorem rowEntry_regs (s : AState) (RP UP VP : BitVec 64) (k j : Nat) (r : String)
    (h1 : r ≠ "%rdi") (h2 : r ≠ "%rsi") (h3 : r ≠ "%rdx") (h4 : r ≠ "%rcx") :
    (rowEntry s RP UP VP k j).regs r = s.regs r := by
  simp only [rowEntry, h1, h2, h3, h4, ite_false]

/-- **The invariant of the driver.** After `j ≤ m` rows the words of `rp` are the denotation's
    `rowsUpTo`, `%rsp` and the callee-saved registers are as at the entry, and no byte outside
    the frame and the `2k + m` words of `rp` has changed. -/
theorem rows_inv (s0 : AState) (k m : Nat) (RP UP VP : BitVec 64)
    (hL : RowsLayout (s0.regs "%rsp") RP UP VP (2 * k) m)
    (hz : ∀ i, i < 2 * k + m → wordsOf s0.mem RP i = 0) :
    ∀ j, j ≤ m → ∃ t, RowsRun RP UP VP k j s0 t
      ∧ (List.range (2 * k + m)).map (wordsOf t.mem RP)
          = rowsUpTo ((List.range (2 * k)).map (wordsOf s0.mem UP))
              ((List.range m).map (wordsOf s0.mem VP)) j
      ∧ t.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, t.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) RP (2 * k + m) s0.mem t.mem := by
  have hRP := hL.rpFit
  have hUP := hL.upFit
  have hVP := hL.vpFit
  have hE := hL.frFit
  have hru := hL.rpUp
  have hrv := hL.rpVp
  have hrf := hL.rpFr
  have huf := hL.upFr
  have hvf := hL.vpFr
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨s0, rfl, ?_, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
      simp only [rowsUpTo, List.length_map, List.length_range]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hz i (by simpa using h1)
  | succ j ih =>
      intro hj
      obtain ⟨t, hrun, hw, hsp, hcs, hK⟩ := ih (by omega)
      set E := s0.regs "%rsp"
      have eE : (rowEntry t RP UP VP k j).regs "%rsp" = E :=
        (rowEntry_regs t RP UP VP k j "%rsp" (by decide) (by decide) (by decide) (by decide)).trans
          hsp
      have eDI : (rowEntry t RP UP VP k j).regs "%rdi" = ix RP (BitVec.ofNat 64 j) := by
        simp [rowEntry]
      have eSI : (rowEntry t RP UP VP k j).regs "%rsi" = UP := by simp [rowEntry]
      have eDX : (rowEntry t RP UP VP k j).regs "%rdx" = BitVec.ofNat 64 k := by simp [rowEntry]
      have eCX : (rowEntry t RP UP VP k j).regs "%rcx" = read64 t.mem (ix VP (BitVec.ofNat 64 j)) :=
        by simp [rowEntry]
      have eM : (rowEntry t RP UP VP k j).mem = t.mem := rfl
      have ej := toNat_ix RP j (by omega)
      have hlay : AMLayout ((rowEntry t RP UP VP k j).regs "%rsp")
          ((rowEntry t RP UP VP k j).regs "%rdi") ((rowEntry t RP UP VP k j).regs "%rsi")
          (2 * k) := by
        rw [eE, eDI, eSI]
        exact ⟨by rw [ej]; omega, hUP, hE, by rw [ej]; omega, by rw [ej]; omega, huf⟩
      obtain ⟨u, hh, hv, usp, ucs, uK⟩ :=
        (mpn_addmul_1_u2_linked_correct).2.2.2 (rowEntry t RP UP VP k j) k eDX hlay
      rw [eDI, eSI, eCX, eM] at hv
      rw [eE, eDI, eM] at uK
      -- the multiplicand and multiplier words are those of the entry
      have hup : (List.range (2 * k)).map (wordsOf t.mem UP)
          = (List.range (2 * k)).map (wordsOf s0.mem UP) :=
        List.map_congr_left (fun i hi => kept_word hE hRP hUP (List.mem_range.mp hi) hru huf hK)
      have hvp : read64 t.mem (ix VP (BitVec.ofNat 64 j))
          = ((List.range m).map (wordsOf s0.mem VP)).getD j 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        exact kept_word (i := j) hE hRP hVP (by omega) hrv hvf hK
      rw [hup, hvp] at hv
      have hrow := row_frame (E := E) ((List.range (2 * k)).map (wordsOf s0.mem UP))
        (((List.range m).map (wordsOf s0.mem VP)).getD j 0#64) (u.regs "%rax") t.mem u.mem
        (by simp) (by omega) hRP hE hrf uK hv
      refine ⟨rowStore u RP k j, ⟨t, u, hrun, hh, rfl⟩, ?_, ?_, ?_, ?_⟩
      · show (List.range (2 * k + m)).map (wordsOf (write64 u.mem
            (ix RP (BitVec.ofNat 64 (j + 2 * k))) (u.regs "%rax")) RP) = _
        rw [hrow, hw]
        rfl
      · show u.regs "%rsp" = _
        rw [usp, eE]
      · intro R hR
        show u.regs R = _
        rw [ucs R hR]
        simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
        have : (rowEntry t RP UP VP k j).regs R = t.regs R := by
          rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact rowEntry_regs _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
        rw [this, hcs _ (by simp only [calleeSavedL]; rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      · intro x hf ho
        show write64 u.mem (ix RP (BitVec.ofNat 64 (j + 2 * k))) (u.regs "%rax") x = _
        rw [write64_of_not_inRange _ _ _ _ (fun hr => ho ⟨j + 2 * k, by omega, hr⟩)]
        rw [uK x hf (fun hw' => ho (inOutB_window (by omega) (by omega) hw'))]
        exact hK x hf ho

/-! ## 4. The product -/

/-- **The basecase product by rows of the linked `addmul_1` (u = 2).** From every entry state
    with the `2k + m` words of `rp` zero and a layout of `rp`, `up` (`2k` words), `vp` (`m`
    words) and the `240` frame bytes below `%rsp`, the row driver over the decoded linked object
    `amU2Dec` of `MpnAddmulUnrollFront.addmulULprog 2` (its bytes:
    `mpn_addmul_1_u2_linked_correct`) runs the `m` rows to a state whose `2k + m` words of `rp`
    are the basecase denotation `mulBaseD up vp`, with `%rsp` and the callee-saved registers as
    at the entry and every byte outside the frame and the words of `rp` as at the entry. -/
theorem mpn_mul_rows_u2_correct (s0 : AState) (k m : Nat) (RP UP VP : BitVec 64)
    (hL : RowsLayout (s0.regs "%rsp") RP UP VP (2 * k) m)
    (hz : ∀ i, i < 2 * k + m → wordsOf s0.mem RP i = 0) :
    ∃ sf, RowsRun RP UP VP k m s0 sf
      ∧ (List.range (2 * k + m)).map (wordsOf sf.mem RP)
          = mulBaseD ((List.range (2 * k)).map (wordsOf s0.mem UP))
              ((List.range m).map (wordsOf s0.mem VP))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) RP (2 * k + m) s0.mem sf.mem := by
  obtain ⟨sf, hr, hw, hsp, hcs, hK⟩ := rows_inv s0 k m RP UP VP hL hz m le_rfl
  refine ⟨sf, hr, ?_, hsp, hcs, hK⟩
  rw [hw, ← rowsD_eq_mulBaseD]
  simp [rowsD]

/-- **The value of the product.** As `mpn_mul_rows_u2_correct`, with
    `value(rp[0..2k+m)) = value(up[0..2k)) · value(vp[0..m))`. -/
theorem mpn_mul_rows_u2_value (s0 : AState) (k m : Nat) (RP UP VP : BitVec 64)
    (hL : RowsLayout (s0.regs "%rsp") RP UP VP (2 * k) m)
    (hz : ∀ i, i < 2 * k + m → wordsOf s0.mem RP i = 0) :
    ∃ sf, RowsRun RP UP VP k m s0 sf
      ∧ bignumVal ((List.range (2 * k + m)).map (wordsOf sf.mem RP))
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem UP))
            * bignumVal ((List.range m).map (wordsOf s0.mem VP))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R) := by
  obtain ⟨sf, hr, hw, hsp, hcs, -⟩ := mpn_mul_rows_u2_correct s0 k m RP UP VP hL hz
  exact ⟨sf, hr, by rw [hw, mulBaseD_val], hsp, hcs⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
