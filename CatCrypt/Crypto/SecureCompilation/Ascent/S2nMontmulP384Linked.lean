/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec
public import CatCrypt.Crypto.SecureCompilation.Ascent.Demos.S2nMontmulP384Framed
public import CatCrypt.Crypto.SecureCompilation.Ascent.Demos.S2nMontmulP384Addr

/-!
# The imported `bignum_montmul_p384` as a linked function

The record `Hax.LinkedFn` of the s2n-bignum block `s2nMontmulP384FramedBlock` followed by
`ret`, on arrays of six words, and its callee specification.

## Main definitions and results

* `montmulP384Sem`: the meaning, the Montgomery product modulo `p384`.
* `montmulP384Kernel`: the record.
* `montmulP384_keep`, `montmulP384_ct`, `montmulP384_decode`: the checks on the code.
* `montmulP384_post`: the words the block leaves at `%rdi` are the value of the meaning.
* `montmulP384_calleeSpec`: the leaky run of the block meets the signature of the record.
-/

@[expose] public section

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CatCrypt.Crypto.SecureCompilation.Ascent.S2nMontmulP384Linked

open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.X86Backend.LeafFrame
open CatCrypt.Crypto.SecureCompilation.X86Backend.Callee
open CatCrypt.Crypto.SecureCompilation.X86Backend.ScalarEncoder
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafRecord
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.Ascent.Demos.S2nMontmulP384
open CatCrypt.Crypto.SecureCompilation.Ascent.Demos.S2nMontmulP384Addr
open CatCrypt.Crypto.SecureCompilation.Haxc (wordsAt)
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.Hax.ImpToNF (dec)
open _root_.Hax (Value)
open _root_.Hax.FieldTag (limbsOf)

/-! ## The meaning -/

/-- The parameters of the kernel with their registers: the output and the two inputs. -/
def montmulP384Params : List (String × String) := [("z", "%rdi"), ("x", "%rsi"), ("y", "%rdx")]

/-- The registers the kernel may change: every general-purpose register but `%rsp`. -/
def montmulP384Clob : List String :=
  ["%rax", "%rbx", "%rcx", "%rdx", "%rsi", "%rdi", "%rbp", "%r8", "%r9", "%r10", "%r11",
    "%r12", "%r13", "%r14", "%r15"]

/-- **The meaning of the Montgomery multiplication**: on three arrays of six words, the first
    the output buffer and the others of numbers `x` and `y`, the six limbs of
    `x · y · (2^384)⁻¹` modulo `p384`, defined when `x · y ≤ 2^384 · p384`. -/
def montmulP384Sem (vals : List Value) : Option Value :=
  match vals with
  | [zv, xv, yv] =>
      (arrNat 6 zv).bind fun _ => (arrNat 6 xv).bind fun x => (arrNat 6 yv).bind fun y =>
        if x * y ≤ 2 ^ 384 * p384 then
          some (.array (limbsOf 6
            ((x : ZMod p384) * (y : ZMod p384) * ((2 ^ 384 : Nat) : ZMod p384)⁻¹).val))
        else none
  | _ => none

/-- A defined meaning is an array of six words. -/
theorem montmulP384Sem_res : ∀ vals v, montmulP384Sem vals = some v →
    (dec (.arr 6 (.word 64)) v).isSome = true := by
  intro vals v h
  unfold montmulP384Sem at h
  have := dec_limbsOf_isSome 6
  grind [Option.bind_eq_some_iff]

/-- The code of the kernel: the encoded framed block followed by `ret` (`0xc3`). -/
def montmulP384Bytes : List (BitVec 8) := encodeJBlock s2nAlloc s2nMontmulP384FramedBlock ++ [0xc3]

/-- **The record of `bignum_montmul_p384`** with a frame and a red zone of `48` bytes. -/
def montmulP384Kernel : LinkedFn :=
  leafRecord "bignum_montmul_p384" montmulP384Params "%rdi" 6 48 48 montmulP384Clob
    montmulP384Sem montmulP384Sem_res montmulP384Bytes

/-! ## The checks on the code -/

/-- The framed block passes the keep check with a room of `48` bytes. -/
theorem montmulP384_keep : keepCheckAnyAtB (s2nMontmulP384FramedBlock.map RInstr.op ++ [RInstr.ret])
    (fun x => montmulP384Clob.contains x) 48 ⟨48, [("%rdi", 0, 8 * 6)]⟩ = true := by
  decide +kernel

/-- The framed block passes the constant-time decision at its public data. -/
theorem montmulP384_ct : bytesCTCheck .doitm [] (leafPub montmulP384Params)
    (s2nMontmulP384FramedBlock.map RInstr.op ++ [RInstr.ret]) = true := by
  decide +kernel

/-- The code decodes to the framed block followed by `ret`. -/
theorem montmulP384_decode : decodeLprog montmulP384Bytes =
    some (s2nMontmulP384FramedBlock.map RInstr.op ++ [RInstr.ret]) :=
  decode_eq_of_tags (by decide +kernel)

/-! ## The value -/

/-- The value of six words is their number. -/
theorem limbs6_eq_wordsNat (m : AMem) (p : BitVec 64) : limbs6 m p = wordsNat m p 6 := by
  simp [limbs6, wordsNat, Finset.sum_range_succ]

/-- Equal words at an address have equal numbers. -/
theorem wordsNat_congr {m m' : AMem} {p : BitVec 64} {n : Nat}
    (h : wordsAt m' p n = wordsAt m p n) : wordsNat m' p n = wordsNat m p n :=
  Option.some.inj (by rw [← limbsDec_wordsAt, h, limbsDec_wordsAt])

/-- The number of an array argument is the same after the prologue. -/
theorem limbs6_framePrologue {s : AState} {r : String}
    (hs : LeafSep (leafLayout montmulP384Params "%rdi" 6 48) 48 s)
    (hr : r ∈ montmulP384Params.map (·.2)) :
    limbs6 (runBlockA s framePrologue).mem (s.regs r) = wordsNat s.mem (s.regs r) 6 :=
  (limbs6_eq_wordsNat _ _).trans
    (wordsNat_congr (wordsAt_framePrologue hs le_rfl (mem_leafLayout_regions hr)))

/-- **The block computes its meaning**: from an entry state whose arrays lie outside the frame,
    the six words at `%rdi` after the run are the value of the meaning. -/
theorem montmulP384_post (s : AState)
    (hs : LeafSep (leafLayout montmulP384Params "%rdi" 6 48) 48 s) (v : Value)
    (hv : montmulP384Sem ((leafLayout montmulP384Params "%rdi" 6 48).args.map (·.read s)) =
      some v) :
    v = .array (wordsAt (runBlockA s s2nMontmulP384FramedBlock).mem (s.regs "%rdi") 6) := by
  have hr := (runBlockA_framePrologue s).1
  have hx := limbs6_framePrologue hs (r := "%rsi") (by decide)
  have hy := limbs6_framePrologue hs (r := "%rdx") (by decide)
  change montmulP384Sem [.array (wordsAt s.mem (s.regs "%rdi") 6),
    .array (wordsAt s.mem (s.regs "%rsi") 6), .array (wordsAt s.mem (s.regs "%rdx") 6)] = _ at hv
  simp only [montmulP384Sem, arrNat_wordsAt, Option.bind_some] at hv
  split at hv
  · rename_i hg
    obtain ⟨hlt, he⟩ := s2nMontmulP384_correct_addr (runBlockA s framePrologue) _ _ _
      (congrFun hr _) (congrFun hr _) (congrFun hr _) (by rw [hx, hy]; exact hg)
    rw [hx, hy] at he
    rw [← Option.some.inj hv, ← he, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, limbs6_eq_wordsNat,
      limbsOf_wordsNat, s2nMontmulP384FramedBlock, runBlockA_framed_mem]
  · grind

/-- **The leaky run of the framed block followed by `ret` meets the signature of the record.** -/
theorem montmulP384_calleeSpec :
    CalleeSpec (runOf .doitm (s2nMontmulP384FramedBlock.map RInstr.op ++ [RInstr.ret]))
      (recordSig montmulP384Kernel) :=
  leafRecord_calleeSpec montmulP384_keep montmulP384_ct (by decide) montmulP384_post

end CatCrypt.Crypto.SecureCompilation.Ascent.S2nMontmulP384Linked
