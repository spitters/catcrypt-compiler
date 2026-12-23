/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafRecord

/-!
# The callee specification of a leaf kernel on arrays of words

The leaky run of a checked straight-line block meets the callee signature `recordSig` of the
record `leafRecord` when the words the block leaves at the result register are the value of the
meaning. The numbers of the word arrays of the arguments are read by `arrNat`.

## Main definitions and results

* `leafRecord_calleeSpec`: `CalleeSpec` of the record from the two checks and the value of the
  result words.
* `wordsNat`: the number of the `n` little-endian words at an address.
* `limbsOf_wordsNat`, `limbsDec_wordsAt`: the words at an address are the limbs of `wordsNat`,
  and `limbsDec` reads them as `wordsNat`.
* `arrNat`, `arrNat_wordsAt`: the number of an array value of `n` words.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec

open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafLink
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafRecord
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Haxc (wordsAt)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)
open _root_.Hax.FieldTag (limbsOf limbsDec limbsDec_limbsOf)

/-- **The callee specification of a leaf record.** The block `blk` followed by `ret` meets the
    signature of its record when the keep check and the constant-time check accept it, the
    result register is the register of a parameter, and, from every entry state whose pointer
    regions lie outside the frame, the value of the meaning is the array of the `n` words the
    block leaves at the result register. -/
theorem leafRecord_calleeSpec {name : String} {ps : List (String × String)} {po : String}
    {n G red : Nat} {clob : List String} {sem : List Value → Option Value}
    {sem_res : ∀ vals v, sem vals = some v → (dec (.arr n (.word 64)) v).isSome = true}
    {bytes : List (BitVec 8)} {blk : List (JInstr 64)}
    (hk : keepCheckAnyAtB (blk.map RInstr.op ++ [RInstr.ret]) (fun x => clob.contains x) G
      ⟨red, [(po, 0, 8 * n)]⟩ = true)
    (hct : bytesCTCheck .doitm [] (leafPub ps) (blk.map RInstr.op ++ [RInstr.ret]) = true)
    (hpo : po ∈ ps.map (·.2))
    (hpost : ∀ s, LeafSep (leafLayout ps po n G) G s → ∀ v,
      sem ((leafLayout ps po n G).args.map (·.read s)) = some v →
        v = .array (wordsAt (runBlockA s blk).mem (s.regs po) n)) :
    CalleeSpec (runOf .doitm (blk.map RInstr.op ++ [RInstr.ret]))
      (recordSig (leafRecord name ps po n G red clob sem sem_res bytes)) :=
  calleeSpec_of_block hk hct (fun _ _ h => h)
    (fun _ hs => hs.1.winSep (mem_leafLayout_regions hpo)) (fun _ _ h => h)
    (fun s hs => hpost s hs.1)

/-! ## The number of the words at an address -/

/-- The number of the `n` little-endian words at `p`. -/
def wordsNat (m : AMem) (p : BitVec 64) (n : Nat) : Nat :=
  ∑ j ∈ Finset.range n, 2 ^ (64 * j) * (read64 m (p + BitVec.ofNat 64 (8 * j))).toNat

/-- A number of little-endian words is its first word plus `2^64` times that of the others. -/
theorem sum_words_succ (f : Nat → Nat) (n : Nat) :
    ∑ j ∈ Finset.range (n + 1), 2 ^ (64 * j) * f j =
      f 0 + 2 ^ 64 * ∑ j ∈ Finset.range n, 2 ^ (64 * j) * f (j + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum, Nat.add_comm]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Nat.mul_succ, Nat.pow_add]
  ring

/-- The limbs of a number of little-endian words are the words. -/
theorem limbsOf_sum_words (n : Nat) (f : Nat → Nat) (hf : ∀ j, f j < 2 ^ 64) :
    limbsOf n (∑ j ∈ Finset.range n, 2 ^ (64 * j) * f j) =
      (List.range n).map fun j => Value.int (f j) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have h0 := hf 0
    rw [sum_words_succ, limbsOf, List.range_succ_eq_map, List.map_cons, List.map_map]
    have h1 : ∀ r, (f 0 + 2 ^ 64 * r) % 2 ^ 64 = f 0 := by omega
    have h2 : ∀ r, (f 0 + 2 ^ 64 * r) / 2 ^ 64 = r := by omega
    rw [h1, h2, ih (fun j => f (j + 1)) fun j => hf (j + 1)]
    rfl

/-- A number of `n` little-endian words is below `2^(64 n)`. -/
theorem sum_words_lt (n : Nat) (f : Nat → Nat) (hf : ∀ j, f j < 2 ^ 64) :
    ∑ j ∈ Finset.range n, 2 ^ (64 * j) * f j < 2 ^ (64 * n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h0 := hf 0
    have h1 := ih (fun j => f (j + 1)) fun j => hf (j + 1)
    rw [sum_words_succ, Nat.mul_succ, Nat.pow_add]
    omega

/-- The number of `n` words is below `2^(64 n)`. -/
theorem wordsNat_lt (m : AMem) (p : BitVec 64) (n : Nat) : wordsNat m p n < 2 ^ (64 * n) :=
  sum_words_lt n _ fun _ => BitVec.isLt _

/-- **The words at an address are the limbs of their number.** -/
theorem limbsOf_wordsNat (m : AMem) (p : BitVec 64) (n : Nat) :
    limbsOf n (wordsNat m p n) = wordsAt m p n :=
  limbsOf_sum_words n (fun j => (read64 m (p + BitVec.ofNat 64 (8 * j))).toNat)
    fun _ => BitVec.isLt _

/-- **The words at an address decode as their number.** -/
theorem limbsDec_wordsAt (m : AMem) (p : BitVec 64) (n : Nat) :
    limbsDec (wordsAt m p n) = some (wordsNat m p n) := by
  rw [← limbsOf_wordsNat, limbsDec_limbsOf, Nat.mod_eq_of_lt (wordsNat_lt m p n)]

/-- The number of an array value of `n` words, undefined at every other value. -/
def arrNat (n : Nat) : Value → Option Nat
  | .array vs => if vs.length = n then limbsDec vs else none
  | _ => none

/-- The array of the words at an address has the number of the words. -/
theorem arrNat_wordsAt (m : AMem) (p : BitVec 64) (n : Nat) :
    arrNat n (.array (wordsAt m p n)) = some (wordsNat m p n) := by
  have h : (wordsAt m p n).length = n := by simp [wordsAt]
  simp only [arrNat, h, ite_true, limbsDec_wordsAt]

end CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec
