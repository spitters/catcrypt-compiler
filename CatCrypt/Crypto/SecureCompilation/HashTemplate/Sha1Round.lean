/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Keccak

/-!
# The SHA-1 compression as a round-based hash function

`sha1CompressRef` is the SHA-1 compression of FIPS 180-4, section 6.1.2: the message schedule
of eighty words, eighty rounds on five working words, and the addition of the chaining words.
`sha1RoundHash` is this function as a `RoundHash`. The input array holds the five chaining words
and the sixteen message words. The state has 21 words: the five working words and a window of
the last sixteen schedule words, the schedule word `W s` in the slot `s % 16`.

## Main definitions

* `sha1Schedule`, `sha1Step`, `sha1CompressRef`: the reference schedule, round and compression.
* `sha1RoundHash`: the record.

## Main results

* `sha1RoundHash_ref`: the reference function of the record is `sha1CompressRef`.
* `sha1RoundHash_body_value`: its program returns `sha1CompressRef`.
* `sha1RoundHash_fits`: the record has a narrow kernel.
* `sha1RoundHash_kernelAbi_correct`: an accepted record gives a linked kernel of the SHA-1
  compression.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)

/-! ## 1. The reference function (FIPS 180-4) -/

/-- The function `f_t` (section 4.1.1): `Ch` for `t < 20`, `Maj` for `40 ≤ t < 60`, and `Parity`
    otherwise. -/
def sha1F (t : Nat) (x y z : BitVec 32) : BitVec 32 :=
  if t < 20 then (x &&& y) ^^^ (~~~x &&& z)
  else if t < 40 then x ^^^ y ^^^ z
  else if t < 60 then (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
  else x ^^^ y ^^^ z

/-- The constant `K_t` (section 4.2.1). -/
def sha1K (t : Nat) : BitVec 32 :=
  if t < 20 then 0x5a827999
  else if t < 40 then 0x6ed9eba1
  else if t < 60 then 0x8f1bbcdc
  else 0xca62c1d6

/-- The message schedule `W_t` of the message words `M` (section 6.1.2, step 1). -/
def sha1Schedule (M : Fin 16 → BitVec 32) (t : Nat) : BitVec 32 :=
  if h : t < 16 then M ⟨t, h⟩
  else (sha1Schedule M (t - 3) ^^^ sha1Schedule M (t - 8) ^^^ sha1Schedule M (t - 14) ^^^
    sha1Schedule M (t - 16)).rotateLeft 1
termination_by t
decreasing_by all_goals omega

/-- The round `t` on the working words `a, …, e` with the schedule word `wt` (section 6.1.2,
    step 3). -/
def sha1Step (t : Nat) (s : Fin 5 → BitVec 32) (wt : BitVec 32) : Fin 5 → BitVec 32 :=
  ![(s 0).rotateLeft 5 + sha1F t (s 1) (s 2) (s 3) + s 4 + sha1K t + wt,
    s 0, (s 1).rotateLeft 30, s 2, s 3]

/-- **The SHA-1 compression** of the message block `M` into the chaining words `H`
    (section 6.1.2). -/
def sha1CompressRef (H : Fin 5 → BitVec 32) (M : Fin 16 → BitVec 32) : Fin 5 → BitVec 32 :=
  fun i => (List.range 80).foldl (fun s t => sha1Step t s (sha1Schedule M t)) H i + H i

/-! ## 2. The round on the working words and the schedule window -/

/-- The position of the working word `i` in the state. -/
def sha1Work (i : Fin 5) : Fin 21 := ⟨i.val, by omega⟩

/-- The position of the schedule word `W s` in the state. -/
def sha1Slot (s : Nat) : Fin 21 := ⟨5 + s % 16, by omega⟩

/-- The schedule word of the round `t` from the window: the slot of `t` for `t < 16`, and the
    schedule recursion on the window otherwise. -/
def sha1WinRef (t : Nat) (v : Fin 21 → BitVec 32) : BitVec 32 :=
  if t < 16 then v (sha1Slot t)
  else (v (sha1Slot (t + 13)) ^^^ v (sha1Slot (t + 8)) ^^^ v (sha1Slot (t + 2)) ^^^
    v (sha1Slot t)).rotateLeft 1

/-- The state with the working words `a` and the word `x` in the slot of `t`, the other slots
    from `v`. -/
def sha1Join {α : Type} (t : Nat) (a : Fin 5 → α) (x : α) (v : Fin 21 → α) (i : Fin 21) : α :=
  if h : i.val < 5 then a ⟨i.val, h⟩ else if i = sha1Slot t then x else v i

/-- The round `t` on the working words and the window. -/
def sha1WinStep (t : Nat) (v : Fin 21 → BitVec 32) : Fin 21 → BitVec 32 :=
  sha1Join t (sha1Step t (fun i => v (sha1Work i)) (sha1WinRef t v)) (sha1WinRef t v) v

/-! ## 3. The let-lists -/

/-- The function `f_t` on the words numbered `x`, `y`, `z`. -/
def sha1FE (t x y z : Nat) : WExp 32 :=
  if t < 20 then chE x y z
  else if t < 40 then .bin .xor (.bin .xor (.var x) (.var y)) (.var z)
  else if t < 60 then majE x y z
  else .bin .xor (.bin .xor (.var x) (.var y)) (.var z)

/-- The number of the schedule word of the round `t`, bound first for `t ≥ 16`. -/
def sha1WinLets (t : Nat) (q : (Fin 21 → Nat) × LetSt 32) : Nat × LetSt 32 :=
  if t < 16 then (q.1 (sha1Slot t), q.2)
  else q.2.push (.rotr 31 (.bin .xor (.bin .xor (.bin .xor (.var (q.1 (sha1Slot (t + 13))))
    (.var (q.1 (sha1Slot (t + 8))))) (.var (q.1 (sha1Slot (t + 2))))) (.var (q.1 (sha1Slot t)))))

/-- The two words that the round `t` computes from the working words numbered `st` and the
    schedule word numbered `wt`: the new word `a` and the rotated word `b`. -/
def sha1StepE (t : Nat) (st : Fin 5 → Nat) (wt : Nat) : Fin 2 → WExp 32 :=
  ![.bin .add (.bin .add (.bin .add (.bin .add (.rotr 27 (.var (st 0)))
      (sha1FE t (st 1) (st 2) (st 3))) (.var (st 4))) (.const (sha1K t))) (.var wt),
    .rotr 2 (.var (st 1))]

/-- The symbolic round `t` on the working words and the window. -/
def sha1WinStepLets (t : Nat) (q : (Fin 21 → Nat) × LetSt 32) : (Fin 21 → Nat) × LetSt 32 :=
  let p := sha1WinLets t q
  let st := fun i => q.1 (sha1Work i)
  (sha1Join t ![p.2.next, st 0, p.2.next + 1, st 2, st 3] p.1 q.1,
    keccakTPushAll (List.ofFn (sha1StepE t st p.1)) p.2)

/-- The symbolic feed-forward: the sums of the working and the chaining words. -/
def sha1FeedLets (q : (Fin 21 → Nat) × LetSt 32) : (Fin 5 → Nat) × LetSt 32 :=
  (fun i => q.2.next + i.val, keccakTPushAll (List.ofFn fun i : Fin 5 =>
    .bin .add (.var (q.1 (sha1Work i))) (.var i.val)) q.2)

/-- A right rotation of a 32-bit word by `32 - k` is the left rotation by `k`. -/
theorem sha1_rotateRight (x : BitVec 32) (k : Nat) (h0 : 0 < k) (hk : k < 32) :
    x.rotateRight (32 - k) = x.rotateLeft k := by
  rw [BitVec.rotateLeft_def, BitVec.rotateRight_def, Nat.mod_eq_of_lt (by omega : 32 - k < 32),
    Nat.mod_eq_of_lt hk, show 32 - (32 - k) = k by omega, BitVec.or_comm]

/-- The expression of `f_t` evaluates to `sha1F`. -/
theorem sha1FE_eval (ρ : Nat → BitVec 32) (t x y z : Nat) :
    (sha1FE t x y z).eval ρ = sha1F t (ρ x) (ρ y) (ρ z) := by
  unfold sha1FE sha1F
  split_ifs <;> simp [chE, majE, WExp.eval, JasminBinOp.apply]

/-- The variables of the expression of `f_t`. -/
theorem sha1FE_varsLt (n t x y z : Nat) (hx : x < n) (hy : y < n) (hz : z < n) :
    keccakTVarsLt n (sha1FE t x y z) := by
  unfold sha1FE
  split_ifs <;> simp [chE, majE, keccakTVarsLt, hx, hy, hz]

/-- The expressions of the round evaluate to the words of `sha1Step`. -/
theorem sha1StepE_eval (ρ : Nat → BitVec 32) (t : Nat) (st : Fin 5 → Nat) (wt : Nat) :
    (sha1StepE t st wt 0).eval ρ = sha1Step t (fun i => ρ (st i)) (ρ wt) 0 ∧
      (sha1StepE t st wt 1).eval ρ = sha1Step t (fun i => ρ (st i)) (ρ wt) 2 := by
  have h5 := fun x => sha1_rotateRight x 5 (by decide) (by decide)
  have h30 := fun x => sha1_rotateRight x 30 (by decide) (by decide)
  constructor
  · simp [sha1StepE, sha1Step, WExp.eval, JasminBinOp.apply, sha1FE_eval, ← h5]
  · simp [sha1StepE, sha1Step, WExp.eval, ← h30]

/-- The symbolic schedule word evaluates to `sha1WinRef`. -/
theorem sha1WinLets_spec (t : Nat) (ρ : Nat → BitVec 32) (q : (Fin 21 → Nat) × LetSt 32)
    (v : Fin 21 → BitVec 32) (hq : StateInv 21 ρ q v) :
    (sha1WinLets t q).2.Good 21 ∧ q.2.Ext (sha1WinLets t q).2 ∧
      (sha1WinLets t q).1 < (sha1WinLets t q).2.next ∧
      (sha1WinLets t q).2.val 21 ρ (sha1WinLets t q).1 = sha1WinRef t v := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  have h1 := fun x => sha1_rotateRight x 1 (by decide) (by decide)
  by_cases ht : t < 16
  · simp [sha1WinLets, sha1WinRef, ht, hg, hlt, LetSt.Ext.refl]
  · simp only [sha1WinLets, sha1WinRef, ht, ite_false]
    refine ⟨LetSt.push_good _ hg, LetSt.Ext.push _ _, by simp [LetSt.push], ?_⟩
    rw [LetSt.push_val _ hg]
    simp [LetSt.push, WExp.eval, JasminBinOp.apply, ← h1]

/-- The symbolic round evaluates to `sha1WinStep`. -/
theorem sha1WinStepLets_stateInv (t : Nat) (ρ : Nat → BitVec 32)
    (q : (Fin 21 → Nat) × LetSt 32) (v : Fin 21 → BitVec 32) (hq : StateInv 21 ρ q v) :
    StateInv 21 ρ (sha1WinStepLets t q) (sha1WinStep t v) := by
  obtain ⟨g1, e1, l1, v1⟩ := sha1WinLets_spec t ρ q v hq
  obtain ⟨hg, hlt, rfl⟩ := hq
  have hst : ∀ i, q.1 i < (sha1WinLets t q).2.next := fun i => (hlt i).trans_le (e1.next_le hg g1)
  have hold : ∀ i, (sha1WinLets t q).2.val 21 ρ (q.1 i) = q.2.val 21 ρ (q.1 i) := fun i =>
    e1.val_eq hg ρ _ (hlt i)
  have hvars : ∀ i, keccakTVarsLt (sha1WinLets t q).2.next
      (sha1StepE t (fun i => q.1 (sha1Work i)) (sha1WinLets t q).1 i) := by
    intro i
    fin_cases i <;> simp [sha1StepE, keccakTVarsLt, sha1FE_varsLt, hst, l1]
  obtain ⟨g2, n2, p2, v2⟩ := keccakTPushOfFn_spec _ (sha1WinLets t q).2 g1 hvars ρ
  obtain ⟨ha, hb⟩ := sha1StepE_eval ((sha1WinLets t q).2.val 21 ρ) t
    (fun i => q.1 (sha1Work i)) (sha1WinLets t q).1
  have v20 := (v2 0).trans ha
  have v21 := (v2 1).trans hb
  simp only [hold, v1] at v20 v21
  refine ⟨g2, fun i => ?_, funext fun i => ?_⟩
  · have h1 := hst i
    simp only [sha1WinStepLets, sha1Join, n2]
    split_ifs with h
    · obtain ⟨i, hi⟩ := i
      have hw := fun j => hst (sha1Work j)
      interval_cases i <;> simp [hw, Nat.lt_add_right]
    · omega
    · omega
  · simp only [sha1WinStepLets, sha1WinStep, sha1Join]
    split_ifs with h
    · obtain ⟨i, hi⟩ := i
      have hw := fun j => (p2 _ (hst (sha1Work j))).trans (hold (sha1Work j))
      interval_cases i
      · exact v20
      · exact hw 0
      · exact v21
      · exact hw 2
      · exact hw 3
    · exact (p2 _ l1).trans v1
    · exact (p2 _ (hst i)).trans (hold i)

/-- The symbolic feed-forward evaluates to the sums of the working and the chaining words. -/
theorem sha1FeedLets_val (ρ : Nat → BitVec 32) (q : (Fin 21 → Nat) × LetSt 32)
    (v : Fin 21 → BitVec 32) (hq : StateInv 21 ρ q v) (i : Fin 5) :
    (sha1FeedLets q).2.val 21 ρ ((sha1FeedLets q).1 i) = v (sha1Work i) + ρ i.val := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  have hn : 21 ≤ q.2.next := by unfold LetSt.Good at hg; omega
  have hi : q.2.val 21 ρ i.val = ρ i.val := evalLets_of_lt _ _ _ _ (by omega)
  obtain ⟨-, -, -, h⟩ := keccakTPushOfFn_spec (fun i : Fin 5 =>
    .bin .add (.var (q.1 (sha1Work i))) (.var i.val)) q.2 hg
    (fun i => ⟨hlt _, by simp only [keccakTVarsLt]; omega⟩) ρ
  exact (h i).trans (congrArg (_ + ·) hi)

/-! ## 4. The record -/

/-- **The SHA-1 compression as a round-based hash function**: the array words are the five
    chaining words and the sixteen message words, there are no register words, and the input
    words are the initial state. -/
def sha1RoundHash : RoundHash where
  w := 32
  nMem := 21
  nReg := 0
  nSt := 21
  nOut := 5
  rounds := 80
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef t _ v := sha1WinStep t v
  feedRef I v i := v (sha1Work i) + I (sha1Work i)
  init := (fun i => i.val, ⟨21, []⟩)
  round t q := sha1WinStepLets t q
  feed q := sha1FeedLets q
  init_spec _ := ⟨rfl, fun i => i.isLt, rfl⟩
  round_spec t ρ q v hq := sha1WinStepLets_stateInv t ρ q v hq
  feed_spec ρ q v hq := funext fun i => sha1FeedLets_val ρ q v hq i

/-! ## 5. The window and the message schedule -/

/-- The input array of the chaining words `H` and the message words `M`. -/
def sha1InWords (H : Fin 5 → BitVec 32) (M : Fin 16 → BitVec 32) : Fin 21 → BitVec 32 :=
  fun i => if h : i.val < 5 then H ⟨i.val, h⟩ else M ⟨i.val - 5, by omega⟩

/-- After `t` rounds the working words are those of the compression, and the window holds the
    last sixteen schedule words bound so far. -/
def Sha1WinInv (H : Fin 5 → BitVec 32) (M : Fin 16 → BitVec 32) (t : Nat)
    (v : Fin 21 → BitVec 32) : Prop :=
  (fun i => v (sha1Work i)) =
      (List.range t).foldl (fun s t => sha1Step t s (sha1Schedule M t)) H ∧
    ∀ s, s < max 16 t → max 16 t ≤ s + 16 → v (sha1Slot s) = sha1Schedule M s

/-- The schedule word read from the window is `W_t`. -/
theorem Sha1WinInv.winRef {H : Fin 5 → BitVec 32} {M : Fin 16 → BitVec 32} {t : Nat}
    {v : Fin 21 → BitVec 32} (h : Sha1WinInv H M t v) : sha1WinRef t v = sha1Schedule M t := by
  by_cases ht : t < 16
  · simp only [sha1WinRef, ht, ite_true]
    exact h.2 t (by omega) (by omega)
  · have hs : ∀ a b, a % 16 = b % 16 → sha1Slot a = sha1Slot b := fun a b hab => by
      simp only [sha1Slot, hab]
    have hW : sha1Schedule M t = (sha1Schedule M (t - 3) ^^^ sha1Schedule M (t - 8) ^^^
        sha1Schedule M (t - 14) ^^^ sha1Schedule M (t - 16)).rotateLeft 1 := by
      rw [sha1Schedule, dite_eq_right ht]
    simp only [sha1WinRef, ht, ite_false]
    rw [hW, hs (t + 13) (t - 3) (by omega), hs (t + 8) (t - 8) (by omega),
      hs (t + 2) (t - 14) (by omega), hs t (t - 16) (by omega),
      h.2 (t - 3) (by omega) (by omega), h.2 (t - 8) (by omega) (by omega),
      h.2 (t - 14) (by omega) (by omega), h.2 (t - 16) (by omega) (by omega)]

/-- A round preserves the window invariant. -/
theorem Sha1WinInv.step {H : Fin 5 → BitVec 32} {M : Fin 16 → BitVec 32} {t : Nat}
    {v : Fin 21 → BitVec 32} (h : Sha1WinInv H M t v) :
    Sha1WinInv H M (t + 1) (sha1WinStep t v) := by
  refine ⟨?_, fun s hs hs' => ?_⟩
  · rw [List.range_succ, List.foldl_append, ← h.1]
    funext i
    simp [sha1WinStep, sha1Join, sha1Work, h.winRef]
  · by_cases hst : s = t
    · subst hst
      simp [sha1WinStep, sha1Join, h.winRef, sha1Slot]
    · have hne : s % 16 ≠ t % 16 := by omega
      rw [← h.2 s (by omega) (by omega)]
      simp [sha1WinStep, sha1Join, sha1Slot, hne]

/-- The invariant holds after every number of rounds. -/
theorem sha1WinInv_foldl (H : Fin 5 → BitVec 32) (M : Fin 16 → BitVec 32) (n : Nat) :
    Sha1WinInv H M n ((List.range n).foldl (fun v t => sha1WinStep t v) (sha1InWords H M)) := by
  induction n with
  | zero =>
      refine ⟨by funext i; simp [sha1InWords, sha1Work], fun s hs _ => ?_⟩
      have hs : s < 16 := by omega
      rw [sha1Schedule, dite_eq_left hs]
      simp [sha1InWords, sha1Slot, Nat.mod_eq_of_lt hs]
  | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      exact ih.step

/-- **The reference function of the SHA-1 record is `sha1CompressRef`**, at the input array of
    the chaining words `H` and the message words `M`. -/
theorem sha1RoundHash_ref (H : Fin 5 → BitVec 32) (M : Fin 16 → BitVec 32) :
    sha1RoundHash.ref (Fin.append (sha1InWords H M) ![]) = sha1CompressRef H M := by
  have hI : Fin.append (sha1InWords H M) (![] : Fin 0 → BitVec 32) = sha1InWords H M :=
    funext fun i => Fin.append_left (sha1InWords H M) ![] i
  have h : sha1RoundHash.ref (sha1InWords H M) = sha1CompressRef H M := by
    funext i
    have hH (j : Fin 5) : sha1InWords H M (sha1Work j) = H j := by simp [sha1InWords, sha1Work]
    exact congrArg₂ (· + ·) (congrFun (sha1WinInv_foldl H M 80).1 i) (hH i)
  exact (congrArg sha1RoundHash.ref hI).trans h

/-- **The value of the SHA-1 record**: at the input array of the chaining words `H` and the
    message words `M`, and any contents `O` of the output array, the program returns
    `sha1CompressRef H M`. -/
theorem sha1RoundHash_body_value (H O : Fin 5 → BitVec 32) (M : Fin 16 → BitVec 32) :
    sha1RoundHash.body.denote (.cons (sha1InWords H M) (.cons O .nil)) = sha1CompressRef H M :=
  (sha1RoundHash.body_value (sha1InWords H M) ![] O).trans (sha1RoundHash_ref H M)

/-! ## 6. The kernel -/

/-- The chaining words of an input array of the SHA-1 compression. -/
def sha1Chain (a : Fin 21 → BitVec 32) : Fin 5 → BitVec 32 := fun i => a ⟨i.val, by omega⟩

/-- The message words of an input array of the SHA-1 compression. -/
def sha1Msg (a : Fin 21 → BitVec 32) : Fin 16 → BitVec 32 := fun j => a ⟨5 + j.val, by omega⟩

/-- The input array is that of its chaining words and its message words. -/
theorem sha1InWords_chain_msg (a : Fin 21 → BitVec 32) :
    sha1InWords (sha1Chain a) (sha1Msg a) = a := by
  funext i
  simp only [sha1InWords, sha1Chain, sha1Msg]
  grind

/-- The SHA-1 record has a narrow kernel. -/
theorem sha1RoundHash_fits : sha1RoundHash.Fits :=
  ⟨(by decide : NarrowWords.wideW 32 = 64), Nat.zero_le 4, (by decide : 8 * 5 ≤ 2 ^ 64)⟩

/-- **The reference function of the SHA-1 record on source values**: the output array decoded
    as 5 words and the input array as 21 words, and, where every word lies below `2 ^ 32`,
    `sha1CompressRef` at the low bits of the chaining words and of the message words. -/
theorem sha1RoundHash_refVals (hv hmv : Value) :
    sha1RoundHash.refVals [hv, hmv] =
      (dec (.arr 5 (.word 64)) hv).bind fun hh =>
      (dec (.arr 21 (.word 64)) hmv).bind fun hm =>
        if (∀ i : Fin 5, BitVec.toNat (hh i) < 2 ^ 32) ∧
            (∀ i : Fin 21, BitVec.toNat (hm i) < 2 ^ 32) then
          some (sha1CompressRef (sha1Chain (lowWords 32 hm)) (sha1Msg (lowWords 32 hm)))
        else none := by
  have hd : decRegs 0 [hv, hmv] = some ![] := by
    unfold decRegs
    rw [dite_eq_left fun i => i.elim0]
    exact congrArg some (Subsingleton.elim _ _)
  have hr (a : Fin 21 → BitVec 32) (t : Fin 0 → BitVec 32) :
      sha1RoundHash.ref (Fin.append a t) = sha1CompressRef (sha1Chain a) (sha1Msg a) :=
    (congrArg₂ (fun x y => sha1RoundHash.ref (Fin.append x y))
      (sha1InWords_chain_msg a).symm (Subsingleton.elim t ![])).trans (sha1RoundHash_ref _ _)
  unfold RoundHash.refVals
  refine (ite_eq_left rfl).trans ?_
  refine Option.bind_congr fun hh _ => Option.bind_congr fun hm _ => ?_
  refine (congrArg (fun x => Option.bind x _) hd).trans ?_
  exact ite_congr
    (propext ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun i => i.elim0⟩⟩)
    (fun _ => congrArg some (hr _ _)) fun _ => rfl

/-- **An accepted SHA-1 record gives a linked kernel of the SHA-1 compression**: the code
    meets its contract at the System V convention, the function is a linked kernel, and on an
    output array `hv` and an input array `hmv` whose words lie below `2 ^ 32` its meaning is
    `sha1CompressRef`, the result words zero extended to 64 bits. -/
theorem sha1RoundHash_kernelAbi_correct {name : String}
    (h : sha1RoundHash.accepts name = true) :
    (RoundHash.kernelAbi sha1RoundHash_fits h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi sha1RoundHash_fits h) ∧
      ∀ hv hmv, (RoundHash.kernelAbi sha1RoundHash_fits h).sem [hv, hmv] =
        ((dec (.arr 5 (.word 64)) hv).bind fun hh =>
          (dec (.arr 21 (.word 64)) hmv).bind fun hm =>
          if (∀ i : Fin 5, BitVec.toNat (hh i) < 2 ^ 32) ∧
              (∀ i : Fin 21, BitVec.toNat (hm i) < 2 ^ 32) then
            some (sha1CompressRef (sha1Chain (lowWords 32 hm)) (sha1Msg (lowWords 32 hm)))
          else none).map fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun hv hmv =>
    congrArg (Option.map _) (sha1RoundHash_refVals hv hmv)⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate
