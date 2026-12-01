/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOddDenote
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive

@[expose] public section

set_option autoImplicit false

/-!
# The odd-size step of Karatsuba at machine level

On `n = 2m + 1` limbs, `oddRun Sub` runs a product `Sub` of the low `2m` limbs into the result
buffer `RP`, then two calls of the linked one-limb `addmul_1` on the window `RP + 16m`, each
followed by the store of its carry limb after the window (as a row of
`MpnMulRowsU1Frame.RowsRun1`): the row `b₀ · aₜ` over `2m` limbs (`up := VP`,
`v := UP[2m]`) and the row `a · bₜ` over `2m + 1` limbs (`up := UP`, `v := VP[2m]`).
`MpnKaratsubaOddDenote.oddStep_eq_mulBaseD` identifies the result with `mulBaseD`.

## Main results

* `one_row`: one row (a halting run of the linked object from `rowEntry`, then `rowStore1`)
  leaves `rowStep` in the `N` words of `RP`, restores `%rsp` and the callee-saved registers and
  keeps every byte outside the `208` frame bytes and the `N` words.
* `oddRun`, `oddRun_spec`: from a `ProdSpecAt` product run on `2m` limbs with a frame
  `F' ≤ F`, `oddRun` meets `ProdSpecAt` on `2m + 1` limbs with the frame `F`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOdd

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1LinkedCorrect (AM1Layout)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (toNat_ix)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (mulBaseD)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote (rowStep)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
  (read64_congr inRange8_toNat rowEntry rowEntry_regs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame (am1Fr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame (row_frame_gen rowStore1)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOddDenote (oddStep_eq_mulBaseD)

/-- The `n` words of the buffer `X` in the memory `mm`. -/
local notation "ws " mm:max X:max n:max => List.map (wordsOf mm X) (List.range n)

/-! ## 1. One row -/

/-- **One row on the window `RP + 8j`.** The linked one-limb `addmul_1` from `rowEntry` (the
    window, `up := UP`, the limb count `n`, the multiplier `VP[j]`), then the store of its carry
    limb at `RP[j + n]`: the `N` words of `RP` become `rowStep` of their entry words, `%rsp` and
    the callee-saved registers are restored, and every byte outside the `208` frame bytes and
    the `N` words of `RP` is kept. -/
theorem one_row (t : AState) (RP UP VP : BitVec 64) (n j N : Nat)
    (hE : 208 ≤ (t.regs "%rsp").toNat) (hRP : RP.toNat + 8 * N < 2 ^ 64) (hjn : j + n + 1 ≤ N)
    (hUP : UP.toNat + 8 * n < 2 ^ 64)
    (hrf : RP.toNat + 8 * N ≤ (t.regs "%rsp").toNat - 208 ∨ (t.regs "%rsp").toNat ≤ RP.toNat)
    (hru : RP.toNat + 8 * N ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat)
    (huf : UP.toNat + 8 * n ≤ (t.regs "%rsp").toNat - 208 ∨ (t.regs "%rsp").toNat ≤ UP.toNat) :
    ∃ u, Halts aMachine MpnAddmulU1Shipped.amU1Dec 0 (rowEntry t RP UP VP n j) u
      ∧ (ws (rowStore1 u RP n j).mem RP N)
          = rowStep (ws t.mem UP n) (ws t.mem RP N) (read64 t.mem (ix VP (BitVec.ofNat 64 j))) j
      ∧ (rowStore1 u RP n j).regs "%rsp" = t.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, (rowStore1 u RP n j).regs R = t.regs R)
      ∧ (∀ x, ¬ InFrT (t.regs "%rsp") x → ¬ InIv RP N x → (rowStore1 u RP n j).mem x = t.mem x) := by
  set E := t.regs "%rsp"
  have eE : (rowEntry t RP UP VP n j).regs "%rsp" = E :=
    rowEntry_regs t RP UP VP n j "%rsp" (by decide) (by decide) (by decide) (by decide)
  have eDI : (rowEntry t RP UP VP n j).regs "%rdi" = ix RP (BitVec.ofNat 64 j) := by
    simp [rowEntry]
  have eSI : (rowEntry t RP UP VP n j).regs "%rsi" = UP := by simp [rowEntry]
  have eDX : (rowEntry t RP UP VP n j).regs "%rdx" = BitVec.ofNat 64 n := by simp [rowEntry]
  have eCX : (rowEntry t RP UP VP n j).regs "%rcx" = read64 t.mem (ix VP (BitVec.ofNat 64 j)) := by
    simp [rowEntry]
  have eM : (rowEntry t RP UP VP n j).mem = t.mem := rfl
  have ej := toNat_ix RP j (by omega)
  have ejn := toNat_ix RP (j + n) (by omega)
  have hlay : AM1Layout ((rowEntry t RP UP VP n j).regs "%rsp")
      ((rowEntry t RP UP VP n j).regs "%rdi") ((rowEntry t RP UP VP n j).regs "%rsi") n := by
    rw [eE, eDI, eSI]
    exact ⟨by rw [ej]; omega, hUP, hE, by rw [ej]; omega, by rw [ej]; omega, huf⟩
  obtain ⟨u, hh, hv, usp, ucs, uK⟩ :=
    (MpnAddmulU1LinkedCorrect.mpn_addmul_1_u1_linked_correct).2.2.2 (rowEntry t RP UP VP n j) n
      eDX hlay
  rw [eDI, eSI, eCX, eM] at hv
  rw [eE, eDI, eM] at uK
  have hrow := row_frame_gen (am1Fr hE) (ws t.mem UP n) (read64 t.mem (ix VP (BitVec.ofNat 64 j)))
    (u.regs "%rax") t.mem u.mem (by simp) hjn hRP hrf (fun x a b => uK x a b) hv
  refine ⟨u, hh, hrow, by show u.regs "%rsp" = _; rw [usp, eE], ?_, ?_⟩
  · intro R hR
    show u.regs R = _
    rw [ucs R hR]
    simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact rowEntry_regs _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  · intro x hf hx
    show write64 u.mem (ix RP (BitVec.ofNat 64 (j + n))) (u.regs "%rax") x = _
    rw [store_bkeep _ _ _ (by omega) x (by simp only [InIv] at hx ⊢; omega)]
    exact prod_bkeep hE (by rw [ej]; omega) uK x hf (by simp only [InIv] at hx ⊢; omega)

/-! ## 2. The odd-size run -/

/-- **The odd-size step over a product run `Sub`**, on `n` limbs: `Sub` on the low `n - 1`
    limbs into `RP`, the row `VP[0, n - 1) · UP[n - 1]` on the window `RP + 8(n - 1)` with its
    carry stored at `RP[2n - 2]`, the row `UP[0, n) · VP[n - 1]` on the same window with its carry
    stored at `RP[2n - 1]`. -/
def oddRun (Sub : RunT) : RunT := fun RP UP VP n s s' =>
  ∃ s1 u1 u2, Sub RP UP VP (n - 1) s s1
    ∧ Halts aMachine MpnAddmulU1Shipped.amU1Dec 0 (rowEntry s1 RP VP UP (n - 1) (n - 1)) u1
    ∧ Halts aMachine MpnAddmulU1Shipped.amU1Dec 0
        (rowEntry (rowStore1 u1 RP (n - 1) (n - 1)) RP UP VP n (n - 1)) u2
    ∧ s' = rowStore1 u2 RP n (n - 1)

/-- A word outside an interval and a window is kept by a run that keeps every byte outside
    them. -/
theorem word_kept {lo up : Nat} {Wn X : BitVec 64} {n i : Nat} {m m' : AMem}
    (hK : ∀ x, ¬ (lo ≤ x.toNat ∧ x.toNat < up) → ¬ InIv Wn n x → m' x = m x)
    (hX : X.toNat + 8 * (i + 1) < 2 ^ 64)
    (hW : Wn.toNat + 8 * n ≤ X.toNat + 8 * i ∨ X.toNat + 8 * (i + 1) ≤ Wn.toNat)
    (hF : X.toNat + 8 * (i + 1) ≤ lo ∨ up ≤ X.toNat + 8 * i) :
    wordsOf m' X i = wordsOf m X i := by
  apply read64_congr
  intro x hx
  have ei := toNat_ix X i (by omega)
  have hxr := inRange8_toNat (by rw [ei]; omega) hx
  rw [ei] at hxr
  apply hK x
  · intro hf; omega
  · intro ho; simp only [InIv] at ho; omega

/-- The words of a buffer from a memory that agrees with another on them. -/
theorem ws_congr' {m m' : AMem} {X : BitVec 64} {k : Nat}
    (h : ∀ i, i < k → wordsOf m' X i = wordsOf m X i) : (ws m' X k) = (ws m X k) :=
  List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

/-- Two more words of a buffer. -/
theorem ws_add_two (mm : AMem) (X : BitVec 64) (k : Nat) :
    (ws mm X (k + 2)) = (ws mm X k) ++ [wordsOf mm X k, wordsOf mm X (k + 1)] := by
  simp [List.range_succ]

/-- The low `k` words of `k + 1` words, and the top word. -/
theorem ws_take (mm : AMem) (X : BitVec 64) (k : Nat) :
    (ws mm X (k + 1)).take k = (ws mm X k) ∧ (ws mm X (k + 1)).getD k 0#64 = wordsOf mm X k := by
  constructor
  · rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  · simp [List.getD_eq_getElem?_getD]

/-- **The sub-product of the odd step.** The product run on the low `2m` limbs leaves
    `mulBaseD` of the low limbs followed by two zero words in the `4m + 2` words of `RP`, keeps
    the operands, restores `%rsp` and the callee-saved registers, and keeps every byte outside
    the frame and the `4m + 2` words of `RP`. -/
theorem odd_sub (Sub : RunT) (F F' m : Nat) (hF' : 208 ≤ F') (hFF : F' ≤ F)
    (hP : ProdSpecAt Sub F' (2 * m)) (s : AState) (RP UP VP : BitVec 64)
    (hL : PLayout F (s.regs "%rsp") RP UP VP (2 * m + 1))
    (hz : ∀ i, i < 2 * (2 * m + 1) + 2 → wordsOf s.mem RP i = 0) :
    ∃ s1, Sub RP UP VP (2 * m) s s1
      ∧ (ws s1.mem RP (4 * m + 2))
          = mulBaseD (ws s.mem UP (2 * m)) (ws s.mem VP (2 * m)) ++ [0#64, 0#64]
      ∧ (∀ i, i < 2 * m + 1 → wordsOf s1.mem UP i = wordsOf s.mem UP i)
      ∧ (∀ i, i < 2 * m + 1 → wordsOf s1.mem VP i = wordsOf s.mem VP i)
      ∧ s1.regs "%rsp" = s.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s1.regs R = s.regs R)
      ∧ (∀ x, ¬ ((s.regs "%rsp").toNat - F ≤ x.toNat ∧ x.toNat < (s.regs "%rsp").toNat) →
          ¬ InIv RP (4 * m + 2) x → s1.mem x = s.mem x) := by
  have f208 := hL.f208
  have frFit := hL.frFit
  have rpFit := hL.rpFit
  have upFit := hL.upFit
  have vpFit := hL.vpFit
  have rpUp := hL.rpUp
  have rpVp := hL.rpVp
  have rpFr := hL.rpFr
  have upFr := hL.upFr
  have vpFr := hL.vpFr
  obtain ⟨s1, r1, w1, sp1, cs1, k1⟩ := hP s RP UP VP
    ⟨hF', by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    (fun i hi => hz i (by omega))
  refine ⟨s1, r1, ?_, ?_, ?_, sp1, cs1, ?_⟩
  · rw [show 4 * m + 2 = (2 * m + 2 * m) + 2 by omega, ws_add_two, w1]
    congr 2
    · rw [word_kept k1 (by omega) (by omega) (by omega), hz _ (by omega)]; rfl
    · rw [word_kept k1 (by omega) (by omega) (by omega), hz _ (by omega)]; rfl
  · exact fun i hi => word_kept k1 (by omega) (by omega) (by omega)
  · exact fun i hi => word_kept k1 (by omega) (by omega) (by omega)
  · intro x hf hx
    apply k1 x
    · intro h; apply hf; omega
    · intro h; apply hx; simp only [InIv] at h ⊢; omega

/-- **The two rows of the odd step**, from a state with the layout of `2m + 1` limbs. -/
theorem odd_rows (F m : Nat) (t : AState) (RP UP VP : BitVec 64)
    (hL : PLayout F (t.regs "%rsp") RP UP VP (2 * m + 1)) :
    ∃ u1 u2, Halts aMachine MpnAddmulU1Shipped.amU1Dec 0 (rowEntry t RP VP UP (2 * m) (2 * m)) u1
      ∧ Halts aMachine MpnAddmulU1Shipped.amU1Dec 0
          (rowEntry (rowStore1 u1 RP (2 * m) (2 * m)) RP UP VP (2 * m + 1) (2 * m)) u2
      ∧ (ws (rowStore1 u2 RP (2 * m + 1) (2 * m)).mem RP (4 * m + 2))
          = rowStep (ws t.mem UP (2 * m + 1))
              (rowStep (ws t.mem VP (2 * m)) (ws t.mem RP (4 * m + 2))
                (wordsOf t.mem UP (2 * m)) (2 * m))
              (wordsOf t.mem VP (2 * m)) (2 * m)
      ∧ (rowStore1 u2 RP (2 * m + 1) (2 * m)).regs "%rsp" = t.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, (rowStore1 u2 RP (2 * m + 1) (2 * m)).regs R = t.regs R)
      ∧ (∀ x, ¬ InFrT (t.regs "%rsp") x → ¬ InIv RP (4 * m + 2) x →
          (rowStore1 u2 RP (2 * m + 1) (2 * m)).mem x = t.mem x) := by
  have f208 := hL.f208
  have frFit := hL.frFit
  have rpFit := hL.rpFit
  have upFit := hL.upFit
  have vpFit := hL.vpFit
  have rpUp := hL.rpUp
  have rpVp := hL.rpVp
  have rpFr := hL.rpFr
  have upFr := hL.upFr
  have vpFr := hL.vpFr
  obtain ⟨u1, h1, w1, sp1, cs1, k1⟩ := one_row t RP VP UP (2 * m) (2 * m) (4 * m + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set t2 := rowStore1 u1 RP (2 * m) (2 * m)
  have k1' : ∀ x, ¬ ((t.regs "%rsp").toNat - 208 ≤ x.toNat ∧ x.toNat < (t.regs "%rsp").toNat) →
      ¬ InIv RP (4 * m + 2) x → t2.mem x = t.mem x := fun x a b => k1 x a b
  obtain ⟨u2, h2, w2, sp2, cs2, k2⟩ := one_row t2 RP UP VP (2 * m + 1) (2 * m) (4 * m + 2)
    (by rw [sp1]; omega) (by omega) (by omega) (by omega) (by rw [sp1]; omega) (by omega)
    (by rw [sp1]; omega)
  refine ⟨u1, u2, h1, h2, ?_, by rw [sp2, sp1], ?_, ?_⟩
  · rw [w2, w1]
    have hu : (ws t2.mem UP (2 * m + 1)) = (ws t.mem UP (2 * m + 1)) :=
      ws_congr' (fun i hi => word_kept k1' (by omega) (by omega) (by omega))
    have hv : read64 t2.mem (ix VP (BitVec.ofNat 64 (2 * m))) = wordsOf t.mem VP (2 * m) :=
      word_kept k1' (by omega) (by omega) (by omega)
    rw [hu, hv]
    rfl
  · intro R hR; rw [cs2 R hR, cs1 R hR]
  · intro x hf hx
    rw [k2 x (by rw [sp1]; exact hf) hx]
    exact k1 x hf hx

/-- **The odd step meets the product specification.** From a product run `Sub` meeting
    `ProdSpecAt` on `2m` limbs with a frame `F'` of at least `208` bytes and at most `F`,
    `oddRun Sub` meets `ProdSpecAt` on `2m + 1` limbs with the frame `F`. -/
theorem oddRun_spec (Sub : RunT) (F F' m : Nat) (hF' : 208 ≤ F') (hFF : F' ≤ F)
    (hP : ProdSpecAt Sub F' (2 * m)) : ProdSpecAt (oddRun Sub) F (2 * m + 1) := by
  intro s RP UP VP hL hz
  have f208 := hL.f208
  have frFit := hL.frFit
  obtain ⟨s1, r1, w1, hu, hv, sp1, cs1, k1⟩ := odd_sub Sub F F' m hF' hFF hP s RP UP VP hL hz
  obtain ⟨u1, u2, h1, h2, w2, sp2, cs2, k2⟩ := odd_rows F m s1 RP UP VP (by rw [sp1]; exact hL)
  refine ⟨rowStore1 u2 RP (2 * m + 1) (2 * m), ?_, ?_, by rw [sp2, sp1], ?_, ?_⟩
  · refine ⟨s1, u1, u2, ?_, ?_, ?_, ?_⟩
    · simpa using r1
    · simpa using h1
    · simpa using h2
    · simp
  · have eu : (ws s1.mem UP (2 * m + 1)) = (ws s.mem UP (2 * m + 1)) := ws_congr' hu
    have ev : (ws s1.mem VP (2 * m)) = (ws s.mem VP (2 * m)) :=
      ws_congr' (fun i hi => hv i (by omega))
    rw [show 2 * m + 1 + (2 * m + 1) = 4 * m + 2 by omega, w2, w1, eu, ev, hu (2 * m) (by omega),
      hv (2 * m) (by omega)]
    obtain ⟨ta, ga⟩ := ws_take s.mem UP (2 * m)
    obtain ⟨tb, gb⟩ := ws_take s.mem VP (2 * m)
    have e := oddStep_eq_mulBaseD m (ws s.mem UP (2 * m + 1)) (ws s.mem VP (2 * m + 1))
      (by simp) (by simp)
    rw [ta, tb, ga, gb] at e
    rw [← e, ← tb]
  · intro R hR; rw [cs2 R hR, cs1 R hR]
  · intro x hf hx
    rw [k2 x (by rw [sp1]; simp only [InFrT]; omega)
      (by intro h; apply hx; simp only [InIv] at h ⊢; omega)]
    exact k1 x hf (by intro h; apply hx; simp only [InIv] at h ⊢; omega)

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOdd
