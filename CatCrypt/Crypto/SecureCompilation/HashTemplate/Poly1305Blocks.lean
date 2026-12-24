/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Ref

/-!
# The padded blocks of a Poly1305 message, byte by byte

A loop that reads a message one byte at a time forms the words of a block from the padded byte at
each index: the message byte before the end of the message, `1` at the end, and `0` after it. This
module relates the sums of these bytes to the block numbers `blockToNat` of RFC 8439, and writes
the iterated step `polyMac` as a fold over the block index.

## Main definitions

* `padByteAt`: the padded byte at an index.
* `padSum`: the little-endian number of `k` padded bytes from an index.
* `polyIter`: the step iterated over the first `b` blocks of a message.

## Main results

* `blockToNat_padSum`: the number of block `b` is the sum of its 16 padded bytes, plus `2 ^ 128`
  when the block is full.
* `chunkMessage_eq`: the blocks of a message, by index.
* `polyMac_eq_iter`: `polyMac` is `polyIter` at the number of blocks.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.Primitives.Poly1305

/-- The padded byte at the index `p`: the message byte, `1` at the end of the message, and `0`
    after it. -/
def padByteAt (msg : List UInt8) (p : Nat) : Nat :=
  if p < msg.length then (msg.getD p 0).toNat else if p = msg.length then 1 else 0

/-- The little-endian number of the `k` padded bytes from the index `a`. -/
def padSum (msg : List UInt8) (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => padSum msg a k + padByteAt msg (a + k) * 2 ^ (8 * k)

/-- A padded byte is below `256`. -/
theorem padByteAt_lt (msg : List UInt8) (p : Nat) : padByteAt msg p < 256 := by
  unfold padByteAt
  split
  · exact UInt8.toNat_lt _
  · split <;> decide

/-- The number of `k` padded bytes is below `2 ^ (8 k)`. -/
theorem padSum_lt (msg : List UInt8) (a k : Nat) : padSum msg a k < 2 ^ (8 * k) := by
  induction k with
  | zero => simp [padSum]
  | succ k ih =>
      have hb := padByteAt_lt msg (a + k)
      have h : padByteAt msg (a + k) * 2 ^ (8 * k) ≤ 255 * 2 ^ (8 * k) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [padSum, show 8 * (k + 1) = 8 * k + 8 by ring, pow_add]
      omega

/-- The number of 16 padded bytes from the numbers of its two halves. -/
theorem padSum_split (msg : List UInt8) (a : Nat) :
    padSum msg a 16 = padSum msg a 8 + 2 ^ 64 * padSum msg (a + 8) 8 := by
  simp only [padSum, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul]
  ring

/-- The number of `k` padded bytes from `a` is the number of the message bytes there, plus the pad
    `1` after them when the message ends among them. -/
theorem padSum_take (msg : List UInt8) (a k : Nat) (ha : a ≤ msg.length) :
    padSum msg a k = bytesToNat ((msg.drop a).take k) +
      if msg.length - a < k then 2 ^ (8 * (msg.length - a)) else 0 := by
  induction k with
  | zero => simp [padSum, bytesToNat_nil]
  | succ k ih =>
      rw [padSum, ih]
      rcases Nat.lt_trichotomy (a + k) msg.length with h | h | h
      · have ht : (msg.drop a).take (k + 1) = (msg.drop a).take k ++ [msg.getD (a + k) 0] := by
          rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem h,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
          rfl
        have hl : ((msg.drop a).take k).length = k := by simp; omega
        rw [ht, bytesToNat_append, bytesToNat_cons, bytesToNat_nil, hl, padByteAt,
          ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · have ht : (msg.drop a).take (k + 1) = (msg.drop a).take k := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        rw [ht, padByteAt, ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
          ite_eq_left (by omega), show msg.length - a = k by omega]
        ring
      · have ht : (msg.drop a).take (k + 1) = (msg.drop a).take k := by
          rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
        have hp : padByteAt msg (a + k) = 0 := by
          rw [padByteAt, ite_eq_right (by omega), ite_eq_right (by omega)]
        have h1 : msg.length - a < k := by omega
        have h2 : msg.length - a < k + 1 := by omega
        rw [ht, hp, ite_eq_left h1, ite_eq_left h2]
        ring

/-- **The number of a block** is the sum of its 16 padded bytes, plus `2 ^ 128` when the block is
    full. -/
theorem blockToNat_padSum (msg : List UInt8) (b : Nat) (hb : 16 * b < msg.length) :
    blockToNat ((msg.drop (16 * b)).take 16) = padSum msg (16 * b) 16 +
      2 ^ 128 * if 16 * b + 16 ≤ msg.length then 1 else 0 := by
  rw [padSum_take msg _ _ hb.le, blockToNat]
  have hl : ((msg.drop (16 * b)).take 16).length = min 16 (msg.length - 16 * b) := by simp
  rw [hl]
  by_cases h : 16 * b + 16 ≤ msg.length
  · rw [ite_eq_left h, ite_eq_right (by omega), Nat.min_eq_left (by omega)]
    norm_num
  · rw [ite_eq_right h, ite_eq_left (by omega), Nat.min_eq_right (by omega)]
    norm_num

/-- **The blocks of a message**, by index. -/
theorem chunkMessage_eq (msg : List UInt8) :
    chunkMessage msg = (List.range ((msg.length + 15) / 16)).map fun b =>
      (msg.drop (16 * b)).take 16 := by
  induction h : msg.length using Nat.strong_induction_on generalizing msg with
  | _ n ih =>
      cases msg with
      | nil =>
          subst h
          unfold chunkMessage
          rfl
      | cons c l =>
          have hn : (n + 15) / 16 = ((n - 16) + 15) / 16 + 1 := by
            rw [List.length_cons] at h
            omega
          have hd : ((c :: l).drop 16).length = n - 16 := by rw [List.length_drop, h]
          rw [hn, List.range_succ_eq_map, List.map_cons, List.map_map]
          unfold chunkMessage
          dsimp only
          rw [ih (n - 16) (by rw [List.length_cons] at h; omega) _ hd]
          congr 1
          refine List.map_congr_left fun b _ => ?_
          rw [Function.comp_apply, List.drop_drop]
          congr 2
          rw [Nat.succ_eq_add_one]
          ring

/-- **The step iterated over the first `b` blocks** of a message, from the accumulator `0`. -/
def polyIter (key msg : List UInt8) (b : Nat) : Fin 5 → BitVec 64 :=
  (List.range b).foldl (fun o b => polyStep (polySlots key o ((msg.drop (16 * b)).take 16)))
    (polyOut 0 (bytesToNat ((key.drop 16).take 16)))

/-- One more block. -/
theorem polyIter_succ (key msg : List UInt8) (b : Nat) :
    polyIter key msg (b + 1) =
      polyStep (polySlots key (polyIter key msg b) ((msg.drop (16 * b)).take 16)) := by
  rw [polyIter, List.range_succ, List.foldl_append]
  rfl

/-- The step iterated over all blocks of a message is `polyMac`. -/
theorem polyMac_eq_iter (key msg : List UInt8) :
    polyMac key msg = polyIter key msg ((msg.length + 15) / 16) := by
  rw [polyMac, chunkMessage_eq, List.foldl_map]
  rfl

end CatCrypt.Crypto.SecureCompilation.HashTemplate