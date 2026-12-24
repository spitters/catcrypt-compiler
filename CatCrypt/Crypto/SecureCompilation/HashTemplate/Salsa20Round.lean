/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashKernel
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHashChaCha

/-!
# The Salsa20 core as a round-based hash function

`salsaRoundHash n` is the Salsa20 core of D. J. Bernstein (*Salsa20 specification*, sections 3
to 8) with `n` double rounds, on sixteen little-endian words: Salsa20/20, Salsa20/12 and
Salsa20/8 are the instances at 10, 6 and 4. `hsalsaRoundHash n` is HSalsa20, the key derivation
of XSalsa20: the same rounds, without the feed-forward, at the words 0, 5, 10, 15, 6, 7, 8, 9 of
the last state. `chachaNRoundHash n` is the ChaCha block function with `n` double rounds, from
the record `chachaRoundHash`; ChaCha12 is the instance at 6.

The sixteen words of the state are the array words of each record, and there are no register
words.

## Main definitions

* `salsaQuarterRound`, `salsaColumnRound`, `salsaRowRound`, `salsaDoubleRound`: the functions
  of the specification.
* `salsaCoreRef`, `hsalsaRef`, `chachaNRef`: the reference functions.
* `salsaRoundHash`, `hsalsaRoundHash`, `chachaNRoundHash`: the records.
* `arrayFnVals`: a function from an array to an array, on source values.

## Main results

* `salsaDoubleRound_eq_foldl`: a double round is eight quarter-rounds at the positions
  `salsaQuad`.
* `salsaRoundHash_ref`, `hsalsaRoundHash_ref`, `chachaNRoundHash_ref`: the reference functions
  of the records.
* `salsaRoundHash_body_value`, `hsalsaRoundHash_body_value`, `chachaNRoundHash_body_value`: the
  programs return them.
* `salsaRoundHash_kernelAbi_correct`, `hsalsaRoundHash_kernelAbi_correct`,
  `chachaNRoundHash_kernelAbi_correct`: an accepted record gives a linked kernel of its
  reference function.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.Jasmin.ChaCha20Block (doubleRound chachaBlock)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)

/-! ## 1. The reference functions -/

/-- **The quarter-round of Salsa20** (Salsa20 specification, section 3): the words `z0`, `z1`,
    `z2`, `z3` of the words `y0`, `y1`, `y2`, `y3`. -/
def salsaQuarterRound (y0 y1 y2 y3 : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let z1 := y1 ^^^ (y0 + y3).rotateLeft 7
  let z2 := y2 ^^^ (z1 + y0).rotateLeft 9
  let z3 := y3 ^^^ (z2 + z1).rotateLeft 13
  let z0 := y0 ^^^ (z3 + z2).rotateLeft 18
  (z0, z1, z2, z3)

/-- **The row round of Salsa20** (Salsa20 specification, section 4). -/
def salsaRowRound (y : Fin 16 → BitVec 32) : Fin 16 → BitVec 32 :=
  let a := salsaQuarterRound (y 0) (y 1) (y 2) (y 3)
  let b := salsaQuarterRound (y 5) (y 6) (y 7) (y 4)
  let c := salsaQuarterRound (y 10) (y 11) (y 8) (y 9)
  let d := salsaQuarterRound (y 15) (y 12) (y 13) (y 14)
  ![a.1, a.2.1, a.2.2.1, a.2.2.2, b.2.2.2, b.1, b.2.1, b.2.2.1,
    c.2.2.1, c.2.2.2, c.1, c.2.1, d.2.1, d.2.2.1, d.2.2.2, d.1]

/-- **The column round of Salsa20** (Salsa20 specification, section 5). -/
def salsaColumnRound (x : Fin 16 → BitVec 32) : Fin 16 → BitVec 32 :=
  let a := salsaQuarterRound (x 0) (x 4) (x 8) (x 12)
  let b := salsaQuarterRound (x 5) (x 9) (x 13) (x 1)
  let c := salsaQuarterRound (x 10) (x 14) (x 2) (x 6)
  let d := salsaQuarterRound (x 15) (x 3) (x 7) (x 11)
  ![a.1, b.2.2.2, c.2.2.1, d.2.1, a.2.1, b.1, c.2.2.2, d.2.2.1,
    a.2.2.1, b.2.1, c.1, d.2.2.2, a.2.2.2, b.2.2.1, c.2.1, d.1]

/-- **The double round of Salsa20** (Salsa20 specification, section 6): a column round, then a
    row round. -/
def salsaDoubleRound (x : Fin 16 → BitVec 32) : Fin 16 → BitVec 32 :=
  salsaRowRound (salsaColumnRound x)

/-- **The Salsa20 core** with `n` double rounds on the sixteen little-endian words `x` of its
    input (Salsa20 specification, section 8): the word-wise sum of `x` and the last state. -/
def salsaCoreRef (n : Nat) (x : Fin 16 → BitVec 32) : Fin 16 → BitVec 32 :=
  fun i => salsaDoubleRound^[n] x i + x i

/-- The indices of the output words of HSalsa20 in the last state. -/
def hsalsaIdx : Fin 8 → Fin 16 := ![0, 5, 10, 15, 6, 7, 8, 9]

/-- **HSalsa20** with `n` double rounds (D. J. Bernstein, *Extending the Salsa20 nonce*): the
    words `hsalsaIdx` of the last state. -/
def hsalsaRef (n : Nat) (x : Fin 16 → BitVec 32) : Fin 8 → BitVec 32 :=
  fun i => salsaDoubleRound^[n] x (hsalsaIdx i)

/-- **The ChaCha block function** with `n` double rounds; ChaCha20 has ten. -/
def chachaNRef (n : Nat) (x : Fin 16 → BitVec 32) : Fin 16 → BitVec 32 :=
  fun i => doubleRound^[n] x i + x i

/-- The positions of the eight quarter-rounds of a double round: the four columns, then the
    four rows. -/
def salsaQuad : Fin 8 → Fin 16 × Fin 16 × Fin 16 × Fin 16 :=
  ![(0, 4, 8, 12), (5, 9, 13, 1), (10, 14, 2, 6), (15, 3, 7, 11),
    (0, 1, 2, 3), (5, 6, 7, 4), (10, 11, 8, 9), (15, 12, 13, 14)]

/-- The quarter-round at the positions `a`, `b`, `c`, `d` of the state `v`. -/
def salsaQrUpd (v : Fin 16 → BitVec 32) (a b c d : Fin 16) : Fin 16 → BitVec 32 :=
  let r := salsaQuarterRound (v a) (v b) (v c) (v d)
  upd4 v a b c d r.1 r.2.1 r.2.2.1 r.2.2.2

/-- **A double round is the eight quarter-rounds at the positions `salsaQuad`.** -/
theorem salsaDoubleRound_eq_foldl (v : Fin 16 → BitVec 32) :
    salsaDoubleRound v = (List.finRange 8).foldl (fun v k => salsaQrUpd v (salsaQuad k).1
      (salsaQuad k).2.1 (salsaQuad k).2.2.1 (salsaQuad k).2.2.2) v := by
  funext i
  fin_cases i <;> rfl

/-! ## 2. The let-lists -/

/-- The word expression `x ^^^ (a + b).rotateRight r` on numbered words. -/
def salsaStepE (x a b r : Nat) : WExp 32 :=
  .bin .xor (.var x) (.rotr r (.bin .add (.var a) (.var b)))

/-- The quarter-round on the words numbered `st a`, `st b`, `st c`, `st d`: binds the four new
    words and returns the numbers of the new state. -/
def salsaQrLets (st : Fin 16 → Nat) (a b c d : Fin 16) (s : LetSt 32) :
    (Fin 16 → Nat) × LetSt 32 :=
  let (z1, s) := s.push (salsaStepE (st b) (st a) (st d) 25)
  let (z2, s) := s.push (salsaStepE (st c) z1 (st a) 23)
  let (z3, s) := s.push (salsaStepE (st d) z2 z1 19)
  let (z0, s) := s.push (salsaStepE (st a) z3 z2 14)
  (upd4 st a b c d z0 z1 z2 z3, s)

/-- The double round on the state numbered `q.1`. -/
def salsaDRLets (q : (Fin 16 → Nat) × LetSt 32) : (Fin 16 → Nat) × LetSt 32 :=
  (List.finRange 8).foldl (fun q k => salsaQrLets q.1 (salsaQuad k).1 (salsaQuad k).2.1
    (salsaQuad k).2.2.1 (salsaQuad k).2.2.2 q.2) q

/-- A left rotation by `r` of a 32-bit word is the right rotation by `32 - r`. -/
theorem rotateLeft_eq_rotateRight32 (x : BitVec 32) {r : Nat} (h0 : 0 < r) (h : r < 32) :
    x.rotateLeft r = x.rotateRight (32 - r) := by
  rw [BitVec.rotateLeft_def, BitVec.rotateRight_def, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (by omega : 32 - r < 32), Nat.sub_sub_self h.le, BitVec.or_comm]

/-- The value of a step expression. -/
theorem salsaStepE_eval (x a b r : Nat) (ρ : Nat → BitVec 32) :
    (salsaStepE x a b r).eval ρ = ρ x ^^^ (ρ a + ρ b).rotateRight r := by
  simp only [salsaStepE, WExp.eval, JasminBinOp.apply]

/-- One symbolic quarter-round evaluates to `salsaQrUpd`. -/
theorem salsaQrLets_stateInv (ρ : Nat → BitVec 32) (st : Fin 16 → Nat) (a b c d : Fin 16)
    (s : LetSt 32) (hs : s.Good 16) (hst : ∀ i, st i < s.next) :
    StateInv 16 ρ (salsaQrLets st a b c d s)
      (salsaQrUpd (fun i => s.val 16 ρ (st i)) a b c d) := by
  refine ⟨?_, ?_, ?_⟩
  · grind [LetSt.Good, salsaQrLets, LetSt.push]
  · intro i
    have := hst i
    simp only [salsaQrLets, LetSt.push, upd4]
    split_ifs <;> omega
  · simp only [salsaQrLets, LetSt.push]
    rw [show ∀ m (e₁ e₂ e₃ e₄ : WExp 32),
      (⟨m, e₁ :: e₂ :: e₃ :: e₄ :: s.rev⟩ : LetSt 32) = ⟨m, [e₁, e₂, e₃, e₄] ++ s.rev⟩ from
        fun _ _ _ _ _ => rfl, LetSt.val_extend ρ hs, upd4_comp]
    have hst' : ∀ i, st i ≠ s.next ∧ st i ≠ s.next + 1 ∧ st i ≠ s.next + 1 + 1 ∧
        st i ≠ s.next + 1 + 1 + 1 := fun i => by
      have := hst i
      omega
    unfold salsaQrUpd salsaQuarterRound
    congr 1
    · funext i
      simp [evalLets, hst']
    all_goals simp [evalLets, salsaStepE_eval, hst', Nat.add_assoc, rotateLeft_eq_rotateRight32]

/-- A symbolic double round evaluates to `salsaDoubleRound`. -/
theorem salsaDRLets_stateInv (ρ : Nat → BitVec 32) (q : (Fin 16 → Nat) × LetSt 32)
    (v : Fin 16 → BitVec 32) (hq : StateInv 16 ρ q v) :
    StateInv 16 ρ (salsaDRLets q) (salsaDoubleRound v) := by
  rw [salsaDoubleRound_eq_foldl]
  refine List.foldl_rel hq fun k _ q v hq => ?_
  obtain ⟨hg, hlt, rfl⟩ := hq
  exact salsaQrLets_stateInv ρ q.1 _ _ _ _ q.2 hg hlt

/-! ## 3. The records -/

/-- **The Salsa20 core with `n` double rounds as a round-based hash function**: the sixteen
    words of the input are the array words, there are no register words, and a round is a double
    round, the same at every index. The feed-forward is that of ChaCha20. -/
def salsaRoundHash (n : Nat) : RoundHash where
  w := 32
  nMem := 16
  nReg := 0
  nSt := 16
  nOut := 16
  rounds := n
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef _ _ v := salsaDoubleRound v
  feedRef I v i := v i + I i
  init := (fun i => i.val, ⟨16, []⟩)
  round _ q := salsaDRLets q
  feed q := (fun i => q.2.next + i.val, keccakTPushAll (List.ofFn (chachaFeedE q.1)) q.2)
  init_spec ρ := chachaInit_stateInv ρ
  round_spec _ ρ q v hq := salsaDRLets_stateInv ρ q v hq
  feed_spec ρ q v hq := funext fun i => chachaFeedLets_stateInv ρ q v hq i

/-- **HSalsa20 with `n` double rounds as a round-based hash function**: the rounds of
    `salsaRoundHash n`, and the output words `hsalsaIdx` of the last state. -/
def hsalsaRoundHash (n : Nat) : RoundHash where
  w := 32
  nMem := 16
  nReg := 0
  nSt := 16
  nOut := 8
  rounds := n
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef _ _ v := salsaDoubleRound v
  feedRef _ v i := v (hsalsaIdx i)
  init := (fun i => i.val, ⟨16, []⟩)
  round _ q := salsaDRLets q
  feed q := (fun i => q.1 (hsalsaIdx i), q.2)
  init_spec ρ := chachaInit_stateInv ρ
  round_spec _ ρ q v hq := salsaDRLets_stateInv ρ q v hq
  feed_spec _ _ _ hq := funext fun i => congrFun hq.2.2 (hsalsaIdx i)

/-- **The ChaCha block function with `n` double rounds as a round-based hash function**: the
    record `chachaRoundHash` at the round count `n`. -/
def chachaNRoundHash (n : Nat) : RoundHash := { chachaRoundHash with rounds := n }

/-- A fold over `List.range n` that ignores the index is the `n`-th iterate. -/
theorem foldl_range_const {α : Type} (f : α → α) (n : Nat) (x : α) :
    (List.range n).foldl (fun s _ => f s) x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => grind [List.range_succ, Function.iterate_succ_apply']

/-- **The reference function of the Salsa20 record is `salsaCoreRef`.** -/
theorem salsaRoundHash_ref (n : Nat) (S : Fin 16 → BitVec 32) (t : Fin 0 → BitVec 32) :
    (salsaRoundHash n).ref (Fin.append S t) = salsaCoreRef n S := by
  have hS : Fin.append S t = S := funext fun i => Fin.append_left S t i
  exact (congrArg (salsaRoundHash n).ref hS).trans (funext fun i =>
    congrArg (fun v : Fin 16 → BitVec 32 => v i + S i) (foldl_range_const salsaDoubleRound n S))

/-- **The reference function of the HSalsa20 record is `hsalsaRef`.** -/
theorem hsalsaRoundHash_ref (n : Nat) (S : Fin 16 → BitVec 32) (t : Fin 0 → BitVec 32) :
    (hsalsaRoundHash n).ref (Fin.append S t) = hsalsaRef n S := by
  have hS : Fin.append S t = S := funext fun i => Fin.append_left S t i
  exact (congrArg (hsalsaRoundHash n).ref hS).trans (funext fun i =>
    congrArg (fun v : Fin 16 → BitVec 32 => v (hsalsaIdx i))
      (foldl_range_const salsaDoubleRound n S))

/-- **The reference function of the ChaCha record with `n` double rounds is `chachaNRef`.** -/
theorem chachaNRoundHash_ref (n : Nat) (S : Fin 16 → BitVec 32) (t : Fin 0 → BitVec 32) :
    (chachaNRoundHash n).ref (Fin.append S t) = chachaNRef n S := by
  have hS : Fin.append S t = S := funext fun i => Fin.append_left S t i
  exact (congrArg (chachaNRoundHash n).ref hS).trans (funext fun i =>
    congrArg (fun v : Fin 16 → BitVec 32 => v i + S i) (foldl_range_const doubleRound n S))

/-- At ten double rounds `chachaNRef` is the ChaCha20 block function of RFC 8439. -/
theorem chachaNRef_ten (S : Fin 16 → BitVec 32) : chachaNRef 10 S = chachaBlock S :=
  (chachaNRoundHash_ref 10 S ![]).symm.trans (chachaRoundHash_ref S)

/-- **The value of the Salsa20 record**: at the input array `S` and any contents `O` of the
    output array, the program returns `salsaCoreRef n S`. -/
theorem salsaRoundHash_body_value (n : Nat) (S O : Fin 16 → BitVec 32) :
    (salsaRoundHash n).body.denote (.cons S (.cons O .nil)) = salsaCoreRef n S :=
  ((salsaRoundHash n).body_value S ![] O).trans (salsaRoundHash_ref n S ![])

/-- **The value of the HSalsa20 record**: at the input array `S` and any contents `O` of the
    output array, the program returns `hsalsaRef n S`. -/
theorem hsalsaRoundHash_body_value (n : Nat) (S : Fin 16 → BitVec 32) (O : Fin 8 → BitVec 32) :
    (hsalsaRoundHash n).body.denote (.cons S (.cons O .nil)) = hsalsaRef n S :=
  ((hsalsaRoundHash n).body_value S ![] O).trans (hsalsaRoundHash_ref n S ![])

/-- **The value of the ChaCha record with `n` double rounds**: at the input array `S` and any
    contents `O` of the output array, the program returns `chachaNRef n S`. -/
theorem chachaNRoundHash_body_value (n : Nat) (S O : Fin 16 → BitVec 32) :
    (chachaNRoundHash n).body.denote (.cons S (.cons O .nil)) = chachaNRef n S :=
  ((chachaNRoundHash n).body_value S ![] O).trans (chachaNRoundHash_ref n S ![])

/-! ## 4. The kernels -/

/-- **A function `g` from `a` words to `m` words on source values**: the output array `ov` and
    the input array `sv`. It is defined where the values decode as arrays of 64-bit words below
    `2 ^ w`. -/
def arrayFnVals (w a m : Nat) (g : (Fin a → BitVec w) → Fin m → BitVec w) (ov sv : Value) :
    Option (Fin m → BitVec w) :=
  (dec (.arr m (.word 64)) ov).bind fun o =>
  (dec (.arr a (.word 64)) sv).bind fun s =>
    if (∀ i : Fin m, BitVec.toNat (o i) < 2 ^ w) ∧ ∀ i : Fin a, BitVec.toNat (s i) < 2 ^ w then
      some (g (lowWords w s))
    else none

/-- **The reference function on source values of a record without register words** is
    `arrayFnVals` of the function `g` that the record computes. -/
theorem RoundHash.refVals_noReg (R : RoundHash) (h : R.nReg = 0)
    (g : (Fin R.nMem → BitVec R.w) → Fin R.nOut → BitVec R.w)
    (hg : ∀ A T, R.ref (Fin.append A T) = g A) (ov sv : Value) :
    R.refVals [ov, sv] = arrayFnVals R.w R.nMem R.nOut g ov sv := by
  have hd : ∀ n, n = 0 → ∃ t, decRegs n [ov, sv] = some t := by
    rintro _ rfl
    simp [decRegs]
  obtain ⟨t, ht⟩ := hd R.nReg h
  have hv : [ov, sv].getD (R.nReg + 1) (.int 0) = sv := by
    simp [h]
  have hT : ∀ i : Fin R.nReg, BitVec.toNat (t i) < 2 ^ R.w := by
    exact fun i => absurd i.isLt (by omega)
  unfold RoundHash.refVals arrayFnVals
  simp [h, ht, hg]

/-- The Salsa20 record has a narrow kernel. -/
theorem salsaRoundHash_fits (n : Nat) : (salsaRoundHash n).Fits :=
  ⟨(by decide : NarrowWords.wideW 32 = 64), (by decide : 0 ≤ 4), (by decide : 8 * 16 ≤ 2 ^ 64)⟩

/-- The HSalsa20 record has a narrow kernel. -/
theorem hsalsaRoundHash_fits (n : Nat) : (hsalsaRoundHash n).Fits :=
  ⟨(by decide : NarrowWords.wideW 32 = 64), (by decide : 0 ≤ 4), (by decide : 8 * 8 ≤ 2 ^ 64)⟩

/-- The ChaCha record with `n` double rounds has a narrow kernel. -/
theorem chachaNRoundHash_fits (n : Nat) : (chachaNRoundHash n).Fits :=
  ⟨(by decide : NarrowWords.wideW 32 = 64), (by decide : 0 ≤ 4), (by decide : 8 * 16 ≤ 2 ^ 64)⟩

/-- **An accepted Salsa20 record gives a linked kernel of the Salsa20 core** with `n` double
    rounds: the code meets its contract at the System V convention, the function is a linked
    kernel, and its meaning on an output array `ov` and an input array `sv` is
    `salsaCoreRef n`, its words zero extended to 64 bits. -/
theorem salsaRoundHash_kernelAbi_correct (n : Nat) {name : String}
    (h : (salsaRoundHash n).accepts name = true) :
    (RoundHash.kernelAbi (salsaRoundHash_fits n) h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi (salsaRoundHash_fits n) h) ∧
      ∀ ov sv, (RoundHash.kernelAbi (salsaRoundHash_fits n) h).sem [ov, sv] =
        (arrayFnVals 32 16 16 (salsaCoreRef n) ov sv).map fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun ov sv =>
    congrArg (Option.map _) ((salsaRoundHash n).refVals_noReg rfl (salsaCoreRef n)
      (salsaRoundHash_ref n) ov sv)⟩

/-- **An accepted HSalsa20 record gives a linked kernel of HSalsa20** with `n` double rounds,
    as `salsaRoundHash_kernelAbi_correct`, with the meaning `hsalsaRef n`. -/
theorem hsalsaRoundHash_kernelAbi_correct (n : Nat) {name : String}
    (h : (hsalsaRoundHash n).accepts name = true) :
    (RoundHash.kernelAbi (hsalsaRoundHash_fits n) h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi (hsalsaRoundHash_fits n) h) ∧
      ∀ ov sv, (RoundHash.kernelAbi (hsalsaRoundHash_fits n) h).sem [ov, sv] =
        (arrayFnVals 32 16 8 (hsalsaRef n) ov sv).map fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun ov sv =>
    congrArg (Option.map _) ((hsalsaRoundHash n).refVals_noReg rfl (hsalsaRef n)
      (hsalsaRoundHash_ref n) ov sv)⟩

/-- **An accepted ChaCha record gives a linked kernel of the ChaCha block function** with `n`
    double rounds, as `salsaRoundHash_kernelAbi_correct`, with the meaning `chachaNRef n`. -/
theorem chachaNRoundHash_kernelAbi_correct (n : Nat) {name : String}
    (h : (chachaNRoundHash n).accepts name = true) :
    (RoundHash.kernelAbi (chachaNRoundHash_fits n) h).Meets ∧
      LinkedKernel (RoundHash.kernelAbi (chachaNRoundHash_fits n) h) ∧
      ∀ ov sv, (RoundHash.kernelAbi (chachaNRoundHash_fits n) h).sem [ov, sv] =
        (arrayFnVals 32 16 16 (chachaNRef n) ov sv).map fun r => arrVal (widenWords r) :=
  ⟨RoundHash.kernelAbi_meets _ h, RoundHash.kernelAbi_linked _ h, fun ov sv =>
    congrArg (Option.map _) ((chachaNRoundHash n).refVals_noReg rfl (chachaNRef n)
      (chachaNRoundHash_ref n) ov sv)⟩

end CatCrypt.Crypto.SecureCompilation.HashTemplate
