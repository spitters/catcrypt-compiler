/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake2
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Keccak
public import CatCrypt.Crypto.SecureCompilation.CompileFromHaxBlake3

/-!
# The BLAKE3 compression as a round-based hash function

`blake3RoundHash` is the compression function of BLAKE3 as a `RoundHash`: the eight chaining
words and the sixteen message words are the array words, laid out by `blake2InWords`, and the
two counter words, the block length and the flags are the register words. The output is the
sixteen words of the extended output; the first eight are the new chaining value. The mixing
function of the reference is `blake3GSpec`, and its let-list is `blake2MixLets` at BLAKE2s, whose
rotation amounts BLAKE3 shares.

## Main definitions

* `blake3MsgPerm`: the message permutation.
* `blake3CompressRef`: the reference compression, stated through `blake3GSpec`.
* `blake3RoundHash`: the record.

## Main results

* `blake3RoundHash_ref`: the reference function of the record is `blake3CompressRef`.
* `blake3RoundHash_body_value`: its program returns `blake3CompressRef`.
* `blake3RoundHash_fits`: the record has a narrow kernel.
* `blake3RoundHash_kernelAbi_correct`: if the record is accepted, its linked kernel computes the
  BLAKE3 compression.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.CompileFromHaxBlake3 (blake3GSpec)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)

/-! ## 1. The reference function -/

/-- **The message permutation of BLAKE3** (BLAKE3 specification paper, table 2). It is a local
    definition with the values of `BLAKE3.CompressEmit.msgPermNat`, whose package imports this
    one. -/
def blake3MsgPerm : Fin 16 → Fin 16 :=
  ![2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]

/-- The indices of the two message words of the `k`-th application of `G` in the round `r`: the
    positions `2k` and `2k + 1` of the message permuted `r` times. -/
def blake3MsgIdx (r : Nat) (k : Fin 8) : Fin 16 × Fin 16 :=
  (blake3MsgPerm^[r] ⟨2 * k.val, by omega⟩, blake3MsgPerm^[r] ⟨2 * k.val + 1, by omega⟩)

/-- The mixing function `blake3GSpec` on the positions `a`, `b`, `c`, `d` of the state `v`, with
    the message words `x` and `y`. -/
def blake3MixRef (v : Fin 16 → BitVec 32) (a b c d : Fin 16) (x y : BitVec 32) :
    Fin 16 → BitVec 32 :=
  let g := blake3GSpec (v a) (v b) (v c) (v d) x y
  upd4 v a b c d g.1 g.2.1 g.2.2.1 g.2.2.2

/-- The round `r` on the state `v` with the message words `M`: `G` on the four columns, then on
    the four diagonals. -/
def blake3RoundRef (M : Fin 16 → BitVec 32) (v : Fin 16 → BitVec 32) (r : Nat) :
    Fin 16 → BitVec 32 :=
  (List.finRange 8).foldl (fun v k => blake3MixRef v (blake2Quad k).1 (blake2Quad k).2.1
    (blake2Quad k).2.2.1 (blake2Quad k).2.2.2 (M (blake3MsgIdx r k).1)
    (M (blake3MsgIdx r k).2)) v

/-- The initial state: the chaining words `H`, the first four words of the initialisation
    vector, which is that of BLAKE2s, the low and high counter words `t0` and `t1`, the block
    length `len` and the flags `fl`. -/
def blake3InitRef (H : Fin 8 → BitVec 32) (t0 t1 len fl : BitVec 32) : Fin 16 → BitVec 32 :=
  ![H 0, H 1, H 2, H 3, H 4, H 5, H 6, H 7, blake2sP.IV 0, blake2sP.IV 1, blake2sP.IV 2,
    blake2sP.IV 3, t0, t1, len, fl]

/-- The output words of the chaining words `H` and the last state `v`: `v i ⊕ v (i + 8)` at
    `i < 8`, and `v i ⊕ H (i - 8)` at `8 ≤ i`. -/
def blake3FeedRef (H : Fin 8 → BitVec 32) (v : Fin 16 → BitVec 32) : Fin 16 → BitVec 32 :=
  fun i => if h : i.val < 8 then v i ^^^ v ⟨i.val + 8, by omega⟩
    else v i ^^^ H ⟨i.val - 8, by omega⟩

/-- **The BLAKE3 compression function** on the chaining words `H`, the message words `M`, the
    counter words `t0`, `t1`, the block length `len` and the flags `fl`: seven rounds over the
    initial state, then the output words. -/
def blake3CompressRef (H : Fin 8 → BitVec 32) (M : Fin 16 → BitVec 32)
    (t0 t1 len fl : BitVec 32) : Fin 16 → BitVec 32 :=
  blake3FeedRef H ((List.range 7).foldl (blake3RoundRef M) (blake3InitRef H t0 t1 len fl))

/-! ## 2. The let-lists -/

/-- The initial state: the chaining words numbered `0, …, 7`, the four words of the
    initialisation vector bound as the words numbered `28, …, 31`, and the register words
    numbered `24, …, 27`. -/
def blake3InitLets : (Fin 16 → Nat) × LetSt 32 :=
  (![0, 1, 2, 3, 4, 5, 6, 7, 28, 29, 30, 31, 24, 25, 26, 27],
    ⟨32, [.const (blake2sP.IV 3), .const (blake2sP.IV 2), .const (blake2sP.IV 1),
      .const (blake2sP.IV 0)]⟩)

/-- The symbolic round `r`; the message word `M j` is numbered `8 + j`. -/
def blake3RoundLets (q : (Fin 16 → Nat) × LetSt 32) (r : Nat) : (Fin 16 → Nat) × LetSt 32 :=
  (List.finRange 8).foldl (fun q k => blake2MixLets blake2sP q.1 (blake2Quad k).1
    (blake2Quad k).2.1 (blake2Quad k).2.2.1 (blake2Quad k).2.2.2
    (8 + (blake3MsgIdx r k).1.val) (8 + (blake3MsgIdx r k).2.val) q.2) q

/-- The expression of the output word `i` over the state numbered `st`; the chaining word
    `H i` is numbered `i`. -/
def blake3FeedE (st : Fin 16 → Nat) (i : Fin 16) : WExp 32 :=
  .bin .xor (.var (st i))
    (.var (if h : i.val < 8 then st ⟨i.val + 8, by omega⟩ else i.val - 8))

/-- One symbolic application of `G` evaluates to `mixRef`, for let-lists whose first binding is
    the word numbered `n`. -/
theorem blake2MixLets_stateInv (P : Blake2Params) (n : Nat) (ρ : Nat → BitVec P.w)
    (st : Fin 16 → Nat) (a b c d : Fin 16) (x y : Nat) (s : LetSt P.w) (hs : s.Good n)
    (hst : ∀ i, st i < s.next) (hy : y < s.next) :
    StateInv n ρ (blake2MixLets P st a b c d x y s)
      (P.mixRef (fun i => s.val n ρ (st i)) a b c d (s.val n ρ x) (s.val n ρ y)) := by
  have hg : s.next = n + s.rev.length := by grind [LetSt.Good]
  unfold StateInv
  refine ⟨?_, ?_, ?_⟩
  · simp [blake2MixLets, LetSt.push, LetSt.Good]; omega
  · intro i
    have := hst i
    simp only [blake2MixLets, LetSt.push, upd4]
    split_ifs <;> omega
  · simp only [blake2MixLets, LetSt.push]
    rw [show ∀ m (e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ : WExp P.w),
      (⟨m, e₁ :: e₂ :: e₃ :: e₄ :: e₅ :: e₆ :: e₇ :: e₈ :: s.rev⟩ : LetSt P.w) =
        ⟨m, [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈] ++ s.rev⟩ from fun _ _ _ _ _ _ _ _ _ => rfl,
      LetSt.val_extend ρ hs, upd4_comp]
    have hne : ∀ j, j < s.next → j ≠ s.next ∧ j ≠ s.next + 1 ∧ j ≠ s.next + 1 + 1 ∧
        j ≠ s.next + 1 + 1 + 1 ∧ j ≠ s.next + 1 + 1 + 1 + 1 ∧
        j ≠ s.next + 1 + 1 + 1 + 1 + 1 ∧ j ≠ s.next + 1 + 1 + 1 + 1 + 1 + 1 ∧
        j ≠ s.next + 1 + 1 + 1 + 1 + 1 + 1 + 1 := fun j hj => by omega
    have hy' := hne y hy
    have hst' := fun i => hne (st i) (hst i)
    unfold Blake2Params.mixRef
    congr 1
    · funext i
      simp [evalLets, hst']
    all_goals simp (config := {zetaDelta := true}) [evalLets, WExp.eval, JasminBinOp.apply,
      hst', hy', Nat.add_assoc]

/-- The symbolic initial state evaluates to `blake3InitRef`. -/
theorem blake3InitLets_stateInv (ρ : Nat → BitVec 32) :
    StateInv 28 ρ blake3InitLets
      (blake3InitRef (fun i => ρ i.val) (ρ 24) (ρ 25) (ρ 26) (ρ 27)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [blake3InitLets]
  · funext i
    fin_cases i <;> rfl

/-- A symbolic round evaluates to `blake3RoundRef`. -/
theorem blake3RoundLets_stateInv (ρ : Nat → BitVec 32) (r : Nat)
    (q : (Fin 16 → Nat) × LetSt 32) (v : Fin 16 → BitVec 32) (hq : StateInv 28 ρ q v) :
    StateInv 28 ρ (blake3RoundLets q r) (blake3RoundRef (fun j => ρ (8 + j.val)) v r) := by
  unfold blake3RoundLets blake3RoundRef
  refine List.foldl_rel hq fun k _ q v hq => ?_
  obtain ⟨hg, hlt, rfl⟩ := hq
  have h28 : 28 ≤ q.2.next := by unfold LetSt.Good at hg; omega
  have hin : ∀ j : Fin 16, q.2.val 28 ρ (8 + j.val) = ρ (8 + j.val) :=
    fun j => evalLets_of_lt _ _ _ _ (by omega)
  have key := blake2MixLets_stateInv blake2sP 28 ρ q.1 (blake2Quad k).1 (blake2Quad k).2.1
    (blake2Quad k).2.2.1 (blake2Quad k).2.2.2 (8 + (blake3MsgIdx r k).1.val)
    (8 + (blake3MsgIdx r k).2.val) q.2 hg hlt (by omega)
  exact (congrArg₂ (fun x y => StateInv 28 ρ _ (blake3MixRef _ _ _ _ _ x y)) (hin _) (hin _)).mp key

/-- The let-list of the output words evaluates to `blake3FeedRef`. -/
theorem blake3FeedLets_val (ρ : Nat → BitVec 32) (q : (Fin 16 → Nat) × LetSt 32)
    (v : Fin 16 → BitVec 32) (hq : StateInv 28 ρ q v) (i : Fin 16) :
    (keccakTPushAll (List.ofFn (blake3FeedE q.1)) q.2).val 28 ρ (q.2.next + i.val) =
      blake3FeedRef (fun j => ρ j.val) v i := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  have h28 : 28 ≤ q.2.next := by unfold LetSt.Good at hg; omega
  have hin : ∀ j < 28, q.2.val 28 ρ j = ρ j := fun j hj => evalLets_of_lt _ _ _ _ hj
  have hE : ∀ i, keccakTVarsLt q.2.next (blake3FeedE q.1 i) := by
    grind [blake3FeedE, keccakTVarsLt]
  rw [(keccakTPushOfFn_spec (blake3FeedE q.1) q.2 hg hE ρ).2.2.2 i]
  unfold blake3FeedE blake3FeedRef
  split
  · simp [WExp.eval, JasminBinOp.apply]
  · simp [WExp.eval, JasminBinOp.apply, hin _ (show i.val - 8 < 28 by omega)]

/-! ## 3. The record -/

/-- **The BLAKE3 compression function as a round-based hash function**: the chaining words
    `H i` and the message words `M j` are the array words `i` and `8 + j`, and the registers hold
    the low and high counter words, the block length and the flags. -/
def blake3RoundHash : RoundHash where
  w := 32
  nMem := 24
  nReg := 4
  nSt := 16
  nOut := 16
  rounds := 7
  nMem_le := by decide
  nOut_le := by decide
  initRef I := blake3InitRef (fun i => I ⟨i.val, by omega⟩) (I ⟨24, by omega⟩)
    (I ⟨25, by omega⟩) (I ⟨26, by omega⟩) (I ⟨27, by omega⟩)
  roundRef r I v := blake3RoundRef (fun j => I ⟨8 + j.val, by omega⟩) v r
  feedRef I v := blake3FeedRef (fun i => I ⟨i.val, by omega⟩) v
  init := blake3InitLets
  round r q := blake3RoundLets q r
  feed q := (fun i => q.2.next + i.val, keccakTPushAll (List.ofFn (blake3FeedE q.1)) q.2)
  init_spec ρ := blake3InitLets_stateInv ρ
  round_spec r ρ q v hq := blake3RoundLets_stateInv ρ r q v hq
  feed_spec ρ q v hq := funext fun i => blake3FeedLets_val ρ q v hq i

/-- **The reference function of the BLAKE3 record is `blake3CompressRef`**, on array words `A`
    and register words `T`. -/
theorem blake3RoundHash_ref_append (A : Fin 24 → BitVec 32) (T : Fin 4 → BitVec 32) :
    blake3RoundHash.ref (Fin.append A T) =
      blake3CompressRef (fun i => A ⟨i.val, by omega⟩) (fun j => A ⟨8 + j.val, by omega⟩)
        (T 0) (T 1) (T 2) (T 3) := by
  have hA : ∀ (k : Nat) (h : k < 24), Fin.append A T ⟨k, by omega⟩ = A ⟨k, h⟩ :=
    fun k h => Fin.append_left A T ⟨k, h⟩
  have h0 : Fin.append A T ⟨24, by omega⟩ = T 0 := Fin.append_right A T 0
  have h1 : Fin.append A T ⟨25, by omega⟩ = T 1 := Fin.append_right A T 1
  have h2 : Fin.append A T ⟨26, by omega⟩ = T 2 := Fin.append_right A T 2
  have h3 : Fin.append A T ⟨27, by omega⟩ = T 3 := Fin.append_right A T 3
  have hH : (fun i : Fin 8 => Fin.append A T ⟨i.val, by omega⟩) =
      fun i => A ⟨i.val, by omega⟩ := by
    grind
  have hM : (fun j : Fin 16 => Fin.append A T ⟨8 + j.val, by omega⟩) =
      fun j => A ⟨8 + j.val, by omega⟩ := by
    grind
  simp only [RoundHash.ref, blake3RoundHash, blake3CompressRef]
  rw [hH, hM, h0, h1, h2, h3]

/-- **The reference function of the BLAKE3 record is `blake3CompressRef`**, on the chaining
    words `H`, the message words `M` and the register words. -/
theorem blake3RoundHash_ref (H : Fin 8 → BitVec 32) (M : Fin 16 → BitVec 32)
    (t0 t1 len fl : BitVec 32) :
    blake3RoundHash.ref (Fin.append (blake2InWords H M) ![t0, t1, len, fl]) =
      blake3CompressRef H M t0 t1 len fl := by
  have hH : (fun i : Fin 8 => blake2InWords H M ⟨i.val, by omega⟩) = H :=
    funext fun i => by simp [blake2InWords]
  have hM : (fun j : Fin 16 => blake2InWords H M ⟨8 + j.val, by omega⟩) = M :=
    funext fun j => by simp [blake2InWords]
  exact (blake3RoundHash_ref_append (blake2InWords H M) ![t0, t1, len, fl]).trans
    (congrArg₂ (fun h m => blake3CompressRef h m t0 t1 len fl) hH hM)

/-- **The value of the BLAKE3 record**: at the input array `blake2InWords H M`, the register
    words and any contents `O` of the output array, the program returns `blake3CompressRef`. -/
theorem blake3RoundHash_body_value (H : Fin 8 → BitVec 32) (M : Fin 16 → BitVec 32)
    (t0 t1 len fl : BitVec 32) (O : Fin 16 → BitVec 32) :
    blake3RoundHash.body.denote (.cons (blake2InWords H M)
        (.cons t0 (.cons t1 (.cons len (.cons fl (.cons O .nil)))))) =
      blake3CompressRef H M t0 t1 len fl :=
  (blake3RoundHash.body_value (blake2InWords H M) ![t0, t1, len, fl] O).trans
    (blake3RoundHash_ref H M t0 t1 len fl)

/-! ## 4. The kernel -/

/-- The BLAKE3 record has a narrow kernel. -/
theorem blake3RoundHash_fits : blake3RoundHash.Fits :=
  ⟨(by decide : NarrowWords.wideW 32 = 64), (by decide : 4 ≤ 4), (by decide : 8 * 16 ≤ 2 ^ 64)⟩

/-- The four register words of the source arguments, which follow the output array in reverse
    order. -/
theorem decRegs_four (ov fv bv hv lv sv : Value) :
    decRegs 4 [ov, fv, bv, hv, lv, sv] =
      (dec (.word 64) lv).bind fun l => (dec (.word 64) hv).bind fun h =>
      (dec (.word 64) bv).bind fun b => (dec (.word 64) fv).bind fun f =>
        some ![l, h, b, f] := by
  unfold decRegs
  cases hl : dec (.word 64) lv <;> cases hh : dec (.word 64) hv <;>
    cases hb : dec (.word 64) bv <;> cases hf : dec (.word 64) fv <;>
    try (simp [Fin.forall_fin_succ, hl, hh, hb, hf]; done)
  rw [dite_eq_left fun i => by fin_cases i <;> simp [hl, hh, hb, hf]]
  exact congrArg some (funext fun i => by fin_cases i <;> simp [hl, hh, hb, hf])

/-- **The BLAKE3 compression on source values**: the output array `ov`, the flags `fv`, the
    block length `bv`, the high and low counter words `hv` and `lv`, and the input array `sv` of
    the chaining words followed by the message words. It is defined where the values decode as
    64-bit words below `2 ^ 32`. -/
def blake3CompressVals (ov fv bv hv lv sv : Value) : Option (Fin 16 → BitVec 32) :=
  (dec (.arr 16 (.word 64)) ov).bind fun o =>
  (dec (.arr 24 (.word 64)) sv).bind fun s =>
  (dec (.word 64) lv).bind fun l => (dec (.word 64) hv).bind fun h =>
  (dec (.word 64) bv).bind fun b => (dec (.word 64) fv).bind fun f =>
    if (∀ i : Fin 16, BitVec.toNat (o i) < 2 ^ 32) ∧
        (∀ i : Fin 24, BitVec.toNat (s i) < 2 ^ 32) ∧
        ∀ i : Fin 4, BitVec.toNat (![l, h, b, f] i) < 2 ^ 32 then
      some (blake3CompressRef (fun i => (s ⟨i.val, by omega⟩).setWidth 32)
        (fun j => (s ⟨8 + j.val, by omega⟩).setWidth 32)
        (l.setWidth 32) (h.setWidth 32) (b.setWidth 32) (f.setWidth 32))
    else none

/-- **The reference function of the BLAKE3 record on source values** is
    `blake3CompressVals`. -/
theorem blake3RoundHash_refVals (ov fv bv hv lv sv : Value) :
    blake3RoundHash.refVals [ov, fv, bv, hv, lv, sv] =
      blake3CompressVals ov fv bv hv lv sv := by
  unfold RoundHash.refVals blake3CompressVals
  refine (ite_eq_left rfl).trans ?_
  refine Option.bind_congr fun o _ => Option.bind_congr fun s _ => ?_
  refine (congrArg (fun x => Option.bind x _) (decRegs_four ov fv bv hv lv sv)).trans ?_
  refine (Option.bind_assoc ..).trans (Option.bind_congr fun l _ => ?_)
  refine (Option.bind_assoc ..).trans (Option.bind_congr fun h _ => ?_)
  refine (Option.bind_assoc ..).trans (Option.bind_congr fun b _ => ?_)
  refine (Option.bind_assoc ..).trans (Option.bind_congr fun f _ => ?_)
  have hr := blake3RoundHash_ref_append (lowWords 32 s) (lowWords 32 ![l, h, b, f])
  exact (Option.bind_some ..).trans (if_congr Iff.rfl (congrArg some hr) rfl)

/-- **An accepted BLAKE3 record gives a linked kernel of the BLAKE3 compression**: the code
    meets its contract at the System V convention, the function is a linked kernel, and its
    meaning on the source arguments is `blake3CompressVals`, its words zero extended to 64
    bits. -/
theorem blake3RoundHash_kernelAbi_correct {name : String}
    (h : blake3RoundHash.accepts name = true) :
    (RoundHash.kernelAbi blake3RoundHash_fits h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi blake3RoundHash_fits h) ∧
      ∀ ov fv bv hv lv sv,
        (RoundHash.kernelAbi blake3RoundHash_fits h).sem [ov, fv, bv, hv, lv, sv] =
          (blake3CompressVals ov fv bv hv lv sv).map fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun ov fv bv hv lv sv =>
    congrArg (Option.map _) (blake3RoundHash_refVals ov fv bv hv lv sv)⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate
