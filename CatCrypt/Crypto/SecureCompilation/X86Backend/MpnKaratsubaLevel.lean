/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelBack

@[expose] public section

set_option autoImplicit false

/-!
# One Karatsuba level over the linked one-limb kernels: the theorems

The driver `MpnKaratsubaDrive.KaraRunP Run` (two `add_n` with the carries stored, three product
runs, two in-place `sub_n`, one in-place `add_n`, along `MpnKaratsubaSched.kara1`) computes the
basecase product, for any product run meeting `MpnKaratsubaDrive.ProdSpecF`. The proof is split
at the state boundaries (`MpnKaratsubaLevelFront.kara1_front`: calls 1–3,
`MpnKaratsubaLevelMid.kara1_mid`: 4–5, `MpnKaratsubaLevelBack.kara1_back`: 6–7), because one
declaration exceeds the default heartbeat budget and one module the memory cap of the
build-cost guard.

## Main results

* `mpn_kara1P_correct`: the level over any product run meeting `ProdSpecF` with frames
  `208 ≤ F m, F (m + 1) ≤ G`, for every `m ≥ 2`: the `4m` result words are `mulBaseD` of the
  `2m` operand words, `%rsp` and the callee-saved registers are restored, and every byte
  outside the `G` frame bytes and the written buffers (`InBufs`) is kept.
* `mpn_kara1_u1_correct`: the instance over the row driver of the linked `addmul_1`
  (`KaraRun1`, `F = G = 208`).
* `mpn_kara1_u1_value`: the same with `value(R[0, 4m)) = value(A) · value(B)`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevel


open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (ArgLayout)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (addD subD mulBaseD mulBaseD_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaSched (pad kara1 kara1_eq_mulBaseD kara1_sub_ok)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
  (read64_congr inRange8_toNat wordsOf_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame
  (InWin inWin_toNat kept_gen window_gen am1Fr add1Fr mpn_add_n_u1_window mpn_sub_n_u1_window)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame
  (RowsRun1 RowsLayout1 mpn_mul_rows_u1_correct Keeps1)

/-- The `n` words of the buffer `X` in the memory `mm`. -/
local notation "ws " mm:max X:max n:max => List.map (wordsOf mm X) (List.range n)

/-- `omega` with the named layout facts only (the layout's disjunctions are not in the context). -/
local macro "lay " "[" ts:term,* "]" : tactic => do
  let mut acc ← `(tactic| omega)
  for t in ts.getElems.reverse do
    acc ← `(tactic| (have := $t; $acc))
  return acc

-- The fit facts of the layout and the addresses of the windows, by name.
set_option hygiene false in
local macro "kprep" : tactic => `(tactic| (
  have aFit := hL.aFit; have bFit := hL.bFit; have saFit := hL.saFit; have sbFit := hL.sbFit
  have z1Fit := hL.z1Fit; have rFit := hL.rFit; have frFit := hL.frFit; have g208 := hL.g208
  have eAm := toNat_ix A m (by omega); have eBm := toNat_ix B m (by omega)
  have eRm := toNat_ix R m (by omega); have eR2 := toNat_ix R (2 * m) (by omega)
  have eR4 := toNat_ix R (4 * m) (by omega); have eZt := toNat_ix Z1 (2 * m + 2) (by omega)
  have eR22 := toNat_ix (ix R (BitVec.ofNat 64 (2 * m))) (2 * m) (by omega)
  have lw : ∀ (mm : AMem) (X : BitVec 64) (k : Nat), (ws mm X k).length = k := by simp))

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelFront (kara1_front)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelMid (kara1_mid)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelBack (kara1_back)

/-! ## The level -/

/-- **One Karatsuba level over any product run meeting `ProdSpecAt` at the sizes `m` and
    `m + 1`, for every `m ≥ 2`.** For frames `208 ≤ F m, F (m + 1) ≤ G` of the sub-products: from every entry state with a layout
    of the six buffers and the `G` frame bytes below `%rsp`, and the `3m + 2` words of `Z1` and
    the `4m + 2` words of `R` zero, the driver `KaraRunP Run` runs to a state whose `4m` words of
    `R` are the basecase denotation `mulBaseD` of the `2m` words of `A` and `B`, with `%rsp` and
    the callee-saved registers as at the entry and every byte outside the frame and the written
    buffers kept. -/
theorem mpn_kara1P_correct (Run : RunT) (F : Nat → Nat) (G : Nat)
    (s0 : AState) (m : Nat) (hm : 2 ≤ m) (hPm : ProdSpecAt Run (F m) m)
    (hPm1 : ProdSpecAt Run (F (m + 1)) (m + 1)) (hF1 : 208 ≤ F m) (hF2 : 208 ≤ F (m + 1))
    (hF3 : F m ≤ G) (hF4 : F (m + 1) ≤ G)
    (A B SA SB Z1 R : BitVec 64)
    (hL : KLayout G (s0.regs "%rsp") A B SA SB Z1 R m)
    (hz1 : ∀ i, i < 3 * m + 2 → wordsOf s0.mem Z1 i = 0)
    (hzr : ∀ i, i < 4 * m + 2 → wordsOf s0.mem R i = 0) :
    ∃ sf, KaraRunP Run m A B SA SB Z1 R s0 sf
      ∧ (ws sf.mem R (4 * m)) = mulBaseD (ws s0.mem A (2 * m)) (ws s0.mem B (2 * m))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R)
      ∧ (∀ x, ¬ InFrG G (s0.regs "%rsp") x → ¬ InBufs SA SB Z1 R m x → sf.mem x = s0.mem x) := by
  obtain ⟨s1, s2, s3, s4, h1, h2, r3, r4, sp4, cs4, hZ4, w4, hR2_4, hZt4, hA4, hB4, bk4⟩ :=
    kara1_front Run F G s0 m hm hPm hPm1 hF1 hF2 hF3 hF4 A B SA SB Z1 R _ rfl hL hz1 hzr
  have aFit := hL.aFit
  have bFit := hL.bFit
  have lw : ∀ (mm : AMem) (X : BitVec 64) (k : Nat), (ws mm X k).length = k := by simp
  have hAs : (ws s0.mem A (2 * m)) = (ws s0.mem A m) ++ (ws s0.mem (ix A (BitVec.ofNat 64 m)) m) := by
    rw [two_mul]; exact ws_split _ _ _ _ (by omega)
  have hBs : (ws s0.mem B (2 * m)) = (ws s0.mem B m) ++ (ws s0.mem (ix B (BitVec.ofNat 64 m)) m) := by
    rw [two_mul]; exact ws_split _ _ _ _ (by omega)
  have hA1 : (ws s4.mem (ix A (BitVec.ofNat 64 m)) m) = (ws s0.mem (ix A (BitVec.ofNat 64 m)) m) :=
    ws_congr fun i hi => by
      rw [wordsOf_ix _ _ _ _ (by omega), wordsOf_ix _ _ _ _ (by omega), hA4 _ (by omega)]
  have hB1 : (ws s4.mem (ix B (BitVec.ofNat 64 m)) m) = (ws s0.mem (ix B (BitVec.ofNat 64 m)) m) :=
    ws_congr fun i hi => by
      rw [wordsOf_ix _ _ _ _ (by omega), wordsOf_ix _ _ _ _ (by omega), hB4 _ (by omega)]
  have hsub := kara1_sub_ok m (ws s0.mem A (2 * m)) (ws s0.mem B (2 * m))
  have hfin := (kara1_eq_mulBaseD m (ws s0.mem A (2 * m)) (ws s0.mem B (2 * m))
    (lw _ _ _) (lw _ _ _) hm).2
  rw [hAs, hBs] at hsub hfin ⊢
  have la0 := lw s0.mem A m
  have lb0 := lw s0.mem B m
  have la1 := lw s0.mem (ix A (BitVec.ofNat 64 m)) m
  have lb1 := lw s0.mem (ix B (BitVec.ofNat 64 m)) m
  simp only [List.take_left' la0, List.drop_left' la0, List.take_left' lb0,
    List.drop_left' lb0] at hsub
  simp only [kara1, List.take_left' la0, List.drop_left' la0, List.take_left' lb0,
    List.drop_left' lb0] at hfin
  generalize ws s0.mem A m = a0 at *
  generalize ws s0.mem B m = b0 at *
  generalize ws s0.mem (ix A (BitVec.ofNat 64 m)) m = a1 at *
  generalize ws s0.mem (ix B (BitVec.ofNat 64 m)) m = b1 at *
  obtain ⟨s5, s6, h5, r6, sp6, cs6, hZ6, hR0, w6, hR4, hZt6, bk6⟩ :=
    kara1_mid Run F G s4 m hm hPm hF1 hF3 A B SA SB Z1 R _ hL a0 a1 b0 b1 la0 lb0 sp4 hZ4 w4 hR2_4 hZt4 hA1 hB1 hsub.1
  obtain ⟨s7, sf, h7, h8, sp8, cs8, wf, bk8⟩ :=
    kara1_back G s6 m hm A B SA SB Z1 R _ hL a0 a1 b0 b1 la0 la1 lb0 lb1 sp6 hZ6 hR0 w6 hR4 hZt6 hsub.2
  exact ⟨sf, ⟨s1, s2, s3, s4, s5, s6, s7, h1, h2, r3, r4, h5, r6, h7, h8⟩, by rw [wf, hfin], sp8,
    fun R hR => (cs8 R hR).trans ((cs6 R hR).trans (cs4 R hR)),
    fun x hf hb => (bk8 x hf hb).trans ((bk6 x hf hb).trans (bk4 x hf hb))⟩

/-- **One Karatsuba level over the linked one-limb kernels, for every `m ≥ 2`.** From every
    entry state with a layout of the six buffers and the `208` frame bytes below `%rsp`, and
    the `3m + 2` words of `Z1` and the `4m + 2` words of `R` zero, the driver `KaraRun1` runs to a
    state whose `4m` words of `R` are the basecase denotation `mulBaseD` of the `2m` words of
    `A` and `B`, with `%rsp` and the callee-saved registers as at the entry. -/
theorem mpn_kara1_u1_correct (s0 : AState) (m : Nat) (hm : 2 ≤ m) (A B SA SB Z1 R : BitVec 64)
    (hL : KLayout 208 (s0.regs "%rsp") A B SA SB Z1 R m)
    (hz1 : ∀ i, i < 3 * m + 2 → wordsOf s0.mem Z1 i = 0)
    (hzr : ∀ i, i < 4 * m + 2 → wordsOf s0.mem R i = 0) :
    ∃ sf, KaraRun1 m A B SA SB Z1 R s0 sf
      ∧ (ws sf.mem R (4 * m)) = mulBaseD (ws s0.mem A (2 * m)) (ws s0.mem B (2 * m))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R)
      ∧ (∀ x, ¬ InFrG 208 (s0.regs "%rsp") x → ¬ InBufs SA SB Z1 R m x → sf.mem x = s0.mem x) :=
  mpn_kara1P_correct rowsRun (fun _ => 208) 208 s0 m hm (rowsRun_specF (fun _ => 208) m)
    (rowsRun_specF (fun _ => 208) (m + 1)) le_rfl le_rfl le_rfl le_rfl A B SA SB Z1 R hL hz1 hzr

/-- **The value of one Karatsuba level.** As `mpn_kara1_u1_correct`, with
    `value(R[0, 4m)) = value(A[0, 2m)) · value(B[0, 2m))`. -/
theorem mpn_kara1_u1_value (s0 : AState) (m : Nat) (hm : 2 ≤ m) (A B SA SB Z1 R : BitVec 64)
    (hL : KLayout 208 (s0.regs "%rsp") A B SA SB Z1 R m)
    (hz1 : ∀ i, i < 3 * m + 2 → wordsOf s0.mem Z1 i = 0)
    (hzr : ∀ i, i < 4 * m + 2 → wordsOf s0.mem R i = 0) :
    ∃ sf, KaraRun1 m A B SA SB Z1 R s0 sf
      ∧ bignumVal (ws sf.mem R (4 * m))
          = bignumVal (ws s0.mem A (2 * m)) * bignumVal (ws s0.mem B (2 * m))
      ∧ sf.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s0.regs R) := by
  obtain ⟨sf, hr, hw, hsp, hcs, -⟩ := mpn_kara1_u1_correct s0 m hm A B SA SB Z1 R hL hz1 hzr
  exact ⟨sf, hr, by rw [hw, mulBaseD_val], hsp, hcs⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevel
