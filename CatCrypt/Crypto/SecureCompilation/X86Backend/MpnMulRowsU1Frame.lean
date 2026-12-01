/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect

@[expose] public section

set_option autoImplicit false

/-!
# The basecase product by rows of the linked one-limb `addmul_1`, for every operand length

As `MpnMulRowsFrame` for the two-limb kernel, with the one-limb kernel
`mpn_addmul_1_u1_loop_owned` (`MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct`), whose
limb count is any `n`: row `j` is a call of the object on the window `rp + 8j` with `up`, the
limb count `n` and the multiplier word `vp[j]` (`MpnMulRowsFrame.rowEntry`), followed by the
store of the returned carry limb `%rax` at `rp[j + n]` (`rowStore1`). The driver is a state
transformer, not bytes. The row step is proved for any frame interval (`row_frame_gen`).

## Main results

* `row_frame_gen`: a run that keeps the bytes outside a frame interval and the window
  `rp + 8j`, with the value statement of the linked `addmul_1` theorem, followed by the carry
  store, leaves in the `N` words of `rp` the denotation's row step `rowStep`.
* `mpn_mul_rows_u1_correct`: from every entry state with a layout of the `n + m` words of `rp`
  (zero), the `n` words of `up`, the `m` words of `vp` and the frame, the row driver over the
  linked one-limb object runs `m` rows to a state with the `n + m` words of `rp` the basecase
  denotation `mulBaseD up vp`, `%rsp` and the callee-saved registers as at the entry, and no
  byte written outside the frame and the words of `rp`.
* `mpn_mul_rows_u1_value`: the same with `value(rp) = value(up) · value(vp)`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect (AM1Layout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (disj_of_toNat toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (toNat_slot)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (mulBaseD mulBaseD_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
  (read64_congr inRange8_toNat ix_ix wordsOf_ix inOutB_window rowEntry rowEntry_regs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame (InWin inWin_toNat kept_gen am1Fr)

/-- `Keeps` of the one-limb `addmul_1` kernel. -/
abbrev Keeps1 := MpnAddmulU1BytesValue.Keeps

/-! ## 1. One row, for any frame -/

/-- **The frame theorem of one row**, for any frame. A run from `m` to `m'` that keeps every
    byte outside the frame `Fr` (within `[lo, up)`, disjoint from the `N` words of `rp`) and the
    `n` words of the window `rp + 8j`, with the value statement of the
    linked `addmul_1` theorem for the multiplicand words `a` and the multiplier `v`, followed by
    the store of the carry limb `c` at `rp[j + n]`, leaves in the `N` words of `rp` the row
    step `rowStep a acc v j` of their entry words `acc`. -/
theorem row_frame_gen {lo up : Nat} {Fr : BitVec 64 → Prop}
    (hFr : ∀ x, Fr x → lo ≤ x.toNat ∧ x.toNat < up) {RP : BitVec 64} {n N j : Nat} (a : List (BitVec 64)) (v c : BitVec 64)
    (m m' : AMem) (ha : a.length = n) (hj : j + n + 1 ≤ N)
    (hfit : RP.toNat + 8 * N < 2 ^ 64) (hfr : RP.toNat + 8 * N ≤ lo ∨ up ≤ RP.toNat)
    (hK : ∀ x, ¬ Fr x → ¬ InWin (ix RP (BitVec.ofNat 64 j)) n x → m' x = m x)
    (hv : bignumVal ((List.range (n)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j))))
        + c.toNat * (2 ^ 64) ^ (n)
      = bignumVal ((List.range (n)).map (wordsOf m (ix RP (BitVec.ofNat 64 j))))
        + bignumVal a * v.toNat) :
    (List.range N).map (wordsOf (write64 m' (ix RP (BitVec.ofNat 64 (j + n))) c) RP)
      = rowStep a ((List.range N).map (wordsOf m RP)) v j := by
  have hN : N < 2 ^ 64 := by omega
  have hw : (List.range (n)).map (wordsOf m (ix RP (BitVec.ofNat 64 j)))
      = (((List.range N).map (wordsOf m RP)).drop j).take a.length := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_take, List.length_drop, ha]
      omega
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      exact wordsOf_ix _ _ _ _ (by simp at h1; omega)
  have hden := addmul_denote ((List.range (n)).map (wordsOf m (ix RP (BitVec.ofNat 64 j))))
    a ((List.range (n)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j)))) v c (by simp [ha])
    (by rw [List.length_map, List.length_range]; exact hv)
  rw [rowStep, ← hw, ← hden]
  -- the words outside the window and the carry word
  have kept : ∀ i, i < N → (i < j ∨ j + n ≤ i) →
      read64 m' (ix RP (BitVec.ofNat 64 i)) = read64 m (ix RP (BitVec.ofNat 64 i)) := by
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
      have ej := toNat_ix RP j (by omega)
      have := inWin_toNat (by rw [ej]; omega) ho
      rw [ej] at this
      omega
  have wr : ∀ i, i < N → i ≠ j + n →
      read64 (write64 m' (ix RP (BitVec.ofNat 64 (j + n))) c) (ix RP (BitVec.ofNat 64 i))
        = read64 m' (ix RP (BitVec.ofNat 64 i)) := by
    intro i hi hne
    apply read64_write64_of_disjoint
    apply disj_of_toNat <;>
      simp only [toNat_ix RP i (by omega), toNat_ix RP (j + n) (by omega)] <;> omega
  have lt : (((List.range N).map (wordsOf m RP)).take j).length = j := by
    simp only [List.length_take, List.length_map, List.length_range]; omega
  have lw : ((List.range (n)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j)))).length = n := by
    simp
  have lhs : ∀ q, q < N →
      ((List.range N).map (wordsOf (write64 m' (ix RP (BitVec.ofNat 64 (j + n))) c) RP))[q]?
        = some (read64 (write64 m' (ix RP (BitVec.ofNat 64 (j + n))) c)
            (ix RP (BitVec.ofNat 64 q))) := by
    intro q hn
    simp only [List.getElem?_map, List.getElem?_range, hn, Option.map_some, wordsOf]
  have Lget : ∀ q, q < N → ((List.range N).map (wordsOf m RP))[q]?
      = some (read64 m (ix RP (BitVec.ofNat 64 q))) := by
    intro q hn
    simp only [List.getElem?_map, List.getElem?_range, hn, Option.map_some, wordsOf]
  have lX : (((List.range N).map (wordsOf m RP)).take j
      ++ ((List.range (n)).map (wordsOf m' (ix RP (BitVec.ofNat 64 j))) ++ [c])).length
        = j + n + 1 := by
    simp only [List.length_append, List.length_take, List.length_map, List.length_range,
      List.length_cons, List.length_nil]
    omega
  apply List.ext_getElem?
  intro q
  rcases Nat.lt_or_ge q (j + n + 1) with c0 | c0
  · rw [List.getElem?_append_left (by rw [lX]; exact c0), lhs q (by omega)]
    rcases Nat.lt_or_ge q j with c1 | c1
    · rw [List.getElem?_append_left (by rw [lt]; exact c1), List.getElem?_take_of_lt c1,
        Lget q (by omega), wr q (by omega) (by omega), kept q (by omega) (.inl c1)]
    · rw [List.getElem?_append_right (by rw [lt]; exact c1), lt]
      rcases Nat.lt_or_ge (q - j) (n) with c2 | c2
      · rw [List.getElem?_append_left (by rw [lw]; exact c2), List.getElem?_map,
          List.getElem?_range c2, Option.map_some, wr q (by omega) (by omega),
          wordsOf_ix _ _ _ _ (by omega)]
        simp only [wordsOf]
        congr 4
        omega
      · have hn : q = j + n := by omega
        subst hn
        rw [List.getElem?_append_right (by rw [lw]; omega), lw,
          show j + n - j - n = 0 by omega, read64_write64_same]
        rfl
  · rw [List.getElem?_append_right (by rw [lX]; exact c0), lX, List.getElem?_drop, ha,
      show j + n + 1 + (q - (j + n + 1)) = q by omega]
    rcases Nat.lt_or_ge q N with c4 | c4
    · rw [lhs q c4, Lget q c4, wr q c4 (by omega), kept q c4 (.inr (by omega))]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## 2. The row driver over the one-limb kernel -/

/-- After the call of row `j` on `n` limbs: the carry limb `%rax` stored at `rp[j + n]`. -/
def rowStore1 (s : AState) (RP : BitVec 64) (n j : Nat) : AState :=
  { s with mem := write64 s.mem (ix RP (BitVec.ofNat 64 (j + n))) (s.regs "%rax") }

/-- **The row driver over the linked one-limb object.** `RowsRun1 RP UP VP n j s s'`: from `s`,
    rows `0 .. j - 1`, each a halting run of the decoded `addmul_1` object `amU1Dec` from
    `rowEntry` (the window `rp + 8j`, `up`, the limb count `n`, `vp[j]`) followed by
    `rowStore1`, reach `s'`. -/
def RowsRun1 (RP UP VP : BitVec 64) (n : Nat) : Nat → AState → AState → Prop
  | 0, s, s' => s' = s
  | j + 1, s, s' => ∃ t u, RowsRun1 RP UP VP n j s t
      ∧ Halts aMachine MpnAddmulU1Shipped.amU1Dec 0 (rowEntry t RP UP VP n j) u
      ∧ s' = rowStore1 u RP n j

/-- **A layout of the product.** With the entry stack pointer `E`: the `n + m` words of `rp`,
    the `n` words of `up`, the `m` words of `vp` and the `208` bytes below `E` lie in the
    address space without wrapping; `rp` is disjoint from `up`, `vp` and the frame, and `up` and
    `vp` from the frame (`up` and `vp` may overlap). -/
structure RowsLayout1 (E RP UP VP : BitVec 64) (n m : Nat) : Prop where
  rpFit : RP.toNat + 8 * (n + m) < 2 ^ 64
  upFit : UP.toNat + 8 * n < 2 ^ 64
  vpFit : VP.toNat + 8 * m < 2 ^ 64
  frFit : 208 ≤ E.toNat
  rpUp : RP.toNat + 8 * (n + m) ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat
  rpVp : RP.toNat + 8 * (n + m) ≤ VP.toNat ∨ VP.toNat + 8 * m ≤ RP.toNat
  rpFr : RP.toNat + 8 * (n + m) ≤ E.toNat - 208 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * n ≤ E.toNat - 208 ∨ E.toNat ≤ UP.toNat
  vpFr : VP.toNat + 8 * m ≤ E.toNat - 208 ∨ E.toNat ≤ VP.toNat

/-- **The invariant of the driver.** After `j ≤ m` rows the words of `rp` are the denotation's
    `rowsUpTo`, `%rsp` and the callee-saved registers are as at the entry, and no byte outside
    the frame and the `n + m` words of `rp` has changed. -/
theorem rows_inv1 (s0 : AState) (n m : Nat) (RP UP VP : BitVec 64)
    (hL : RowsLayout1 (s0.regs "%rsp") RP UP VP n m)
    (hz : ∀ i, i < n + m → wordsOf s0.mem RP i = 0) :
    ∀ j, j ≤ m → ∃ t, RowsRun1 RP UP VP n j s0 t
      ∧ (List.range (n + m)).map (wordsOf t.mem RP)
          = rowsUpTo ((List.range (n)).map (wordsOf s0.mem UP))
              ((List.range m).map (wordsOf s0.mem VP)) j
      ∧ t.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, t.regs R = s0.regs R)
      ∧ Keeps1 (at' (s0.regs "%rsp") (-80)) RP (n + m) s0.mem t.mem := by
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
      have eE : (rowEntry t RP UP VP n j).regs "%rsp" = E :=
        (rowEntry_regs t RP UP VP n j "%rsp" (by decide) (by decide) (by decide) (by decide)).trans
          hsp
      have eDI : (rowEntry t RP UP VP n j).regs "%rdi" = ix RP (BitVec.ofNat 64 j) := by
        simp [rowEntry]
      have eSI : (rowEntry t RP UP VP n j).regs "%rsi" = UP := by simp [rowEntry]
      have eDX : (rowEntry t RP UP VP n j).regs "%rdx" = BitVec.ofNat 64 n := by simp [rowEntry]
      have eCX : (rowEntry t RP UP VP n j).regs "%rcx" = read64 t.mem (ix VP (BitVec.ofNat 64 j)) :=
        by simp [rowEntry]
      have eM : (rowEntry t RP UP VP n j).mem = t.mem := rfl
      have ej := toNat_ix RP j (by omega)
      have hlay : AM1Layout ((rowEntry t RP UP VP n j).regs "%rsp")
          ((rowEntry t RP UP VP n j).regs "%rdi") ((rowEntry t RP UP VP n j).regs "%rsi")
          (n) := by
        rw [eE, eDI, eSI]
        exact ⟨by rw [ej]; omega, hUP, hE, by rw [ej]; omega, by rw [ej]; omega, huf⟩
      obtain ⟨u, hh, hv, usp, ucs, uK⟩ :=
        (MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct).2.2.2 (rowEntry t RP UP VP n j) n eDX hlay
      rw [eDI, eSI, eCX, eM] at hv
      rw [eE, eDI, eM] at uK
      -- the multiplicand and multiplier words are those of the entry
      have hup : (List.range (n)).map (wordsOf t.mem UP)
          = (List.range (n)).map (wordsOf s0.mem UP) :=
        List.map_congr_left (fun i hi => kept_gen (am1Fr hE) hRP (fun x a b => hK x a b)
          (List.mem_range.mp hi) hUP hru.symm huf)
      have hvp : read64 t.mem (ix VP (BitVec.ofNat 64 j))
          = ((List.range m).map (wordsOf s0.mem VP)).getD j 0#64 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
        exact kept_gen (n' := m) (i := j) (am1Fr hE) hRP (fun x a b => hK x a b) (by omega) hVP hrv.symm hvf
      rw [hup, hvp] at hv
      have hrow := row_frame_gen (am1Fr hE) ((List.range (n)).map (wordsOf s0.mem UP))
        (((List.range m).map (wordsOf s0.mem VP)).getD j 0#64) (u.regs "%rax") t.mem u.mem
        (by simp) (by omega) hRP hrf (fun x a b => uK x a b) hv
      refine ⟨rowStore1 u RP n j, ⟨t, u, hrun, hh, rfl⟩, ?_, ?_, ?_, ?_⟩
      · show (List.range (n + m)).map (wordsOf (write64 u.mem
            (ix RP (BitVec.ofNat 64 (j + n))) (u.regs "%rax")) RP) = _
        rw [hrow, hw]
        rfl
      · show u.regs "%rsp" = _
        rw [usp, eE]
      · intro R hR
        show u.regs R = _
        rw [ucs R hR]
        simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
        have : (rowEntry t RP UP VP n j).regs R = t.regs R := by
          rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact rowEntry_regs _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
        rw [this, hcs _ (by simp only [calleeSavedL]; rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)]
      · intro x hf ho
        show write64 u.mem (ix RP (BitVec.ofNat 64 (j + n))) (u.regs "%rax") x = _
        rw [write64_of_not_inRange _ _ _ _ (fun hr => ho ⟨j + n, by omega, hr⟩)]
        rw [uK x hf (fun hw' => ho (inOutB_window (by omega) (by omega) hw'))]
        exact hK x hf ho

/-! ## 3. The product -/

/-- **The basecase product by rows of the linked `addmul_1` (u = 1), for every `n`.** From
    every entry state with the `n + m` words of `rp` zero and a layout of `rp`, `up` (`n`
    words), `vp` (`m` words) and the `208` frame bytes below `%rsp`, the row driver over the
    decoded linked object `amU1Dec` of `MpnAddmulUnrollFront.addmulULprog 1` (its bytes:
    `mpn_addmul_1_u1_linked_correct`) runs the `m` rows to a state whose `n + m` words of `rp`
    are the basecase denotation `mulBaseD up vp`, with `%rsp` and the callee-saved registers as
    at the entry and every byte outside the frame and the words of `rp` as at the entry. -/
theorem mpn_mul_rows_u1_correct (s0 : AState) (n m : Nat) (RP UP VP : BitVec 64)
    (hL : RowsLayout1 (s0.regs "%rsp") RP UP VP n m)
    (hz : ∀ i, i < n + m → wordsOf s0.mem RP i = 0) :
    ∃ sf, RowsRun1 RP UP VP n m s0 sf
      ∧ (List.range (n + m)).map (wordsOf sf.mem RP)
          = mulBaseD ((List.range (n)).map (wordsOf s0.mem UP))
              ((List.range m).map (wordsOf s0.mem VP))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R)
      ∧ Keeps1 (at' (s0.regs "%rsp") (-80)) RP (n + m) s0.mem sf.mem := by
  obtain ⟨sf, hr, hw, hsp, hcs, hK⟩ := rows_inv1 s0 n m RP UP VP hL hz m le_rfl
  refine ⟨sf, hr, ?_, hsp, hcs, hK⟩
  rw [hw, ← rowsD_eq_mulBaseD]
  simp [rowsD]

/-- **The value of the product.** As `mpn_mul_rows_u1_correct`, with
    `value(rp[0..n+m)) = value(up[0..n)) · value(vp[0..m))`. -/
theorem mpn_mul_rows_u1_value (s0 : AState) (n m : Nat) (RP UP VP : BitVec 64)
    (hL : RowsLayout1 (s0.regs "%rsp") RP UP VP n m)
    (hz : ∀ i, i < n + m → wordsOf s0.mem RP i = 0) :
    ∃ sf, RowsRun1 RP UP VP n m s0 sf
      ∧ bignumVal ((List.range (n + m)).map (wordsOf sf.mem RP))
          = bignumVal ((List.range (n)).map (wordsOf s0.mem UP))
            * bignumVal ((List.range m).map (wordsOf s0.mem VP))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R) := by
  obtain ⟨sf, hr, hw, hsp, hcs, -⟩ := mpn_mul_rows_u1_correct s0 n m RP UP VP hL hz
  exact ⟨sf, hr, by rw [hw, mulBaseD_val], hsp, hcs⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame
