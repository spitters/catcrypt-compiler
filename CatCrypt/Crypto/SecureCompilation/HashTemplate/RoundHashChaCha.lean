/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.RoundHash
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaCha

/-!
# The ChaCha20 block function as a round-based hash function

`chachaRoundHash` is the ChaCha20 block function of RFC 8439 §2.3 as a `RoundHash` with ten
rounds, the double rounds, from the let-lists of `HashTemplate.ChaCha`.

## Main results

* `chachaRoundHash_ref`: its reference function is `ChaCha20Block.chachaBlock`.
* `chachaRoundHash_body_value`: its program returns `ChaCha20Block.chachaBlock`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.Jasmin.ChaCha20Block (doubleRound chachaCore chachaBlock)

/-- The input words, numbered from `0`, are the initial state of ChaCha20. -/
theorem chachaInit_stateInv (ρ : Nat → BitVec 32) :
    StateInv 16 ρ ((fun i => i.val, ⟨16, []⟩) : (Fin 16 → Nat) × LetSt 32) fun i => ρ i.val :=
  ⟨rfl, fun i => i.isLt, rfl⟩

/-- The feed-forward of ChaCha20 on a state holding the values `v`. -/
theorem chachaFeedLets_stateInv (ρ : Nat → BitVec 32) (q : (Fin 16 → Nat) × LetSt 32)
    (v : Fin 16 → BitVec 32) (hq : StateInv 16 ρ q v) (i : Fin 16) :
    (keccakTPushAll (List.ofFn (chachaFeedE q.1)) q.2).val 16 ρ (q.2.next + i.val) =
      v i + ρ i.val := by
  obtain ⟨hg, hlt, rfl⟩ := hq
  have h16 : 16 ≤ q.2.next := by unfold LetSt.Good at hg; omega
  obtain ⟨-, -, -, hf⟩ := keccakTPushOfFn_spec (chachaFeedE q.1) q.2 hg
    (fun j => ⟨hlt j, by have := j.isLt; simp only [keccakTVarsLt]; omega⟩) ρ
  have hi : q.2.val 16 ρ i.val = ρ i.val := evalLets_of_lt _ _ _ _ i.isLt
  rw [hf i]
  simp only [chachaFeedE, WExp.eval, JasminBinOp.apply, hi]

/-- **The ChaCha20 block function as a round-based hash function**: the sixteen words of the
    input state are the array words, there are no register words, and a round is a double
    round, the same at every index. -/
def chachaRoundHash : RoundHash where
  w := 32
  nMem := 16
  nReg := 0
  nSt := 16
  nOut := 16
  rounds := 10
  nMem_le := by decide
  nOut_le := by decide
  initRef I := I
  roundRef _ _ v := doubleRound v
  feedRef I v i := v i + I i
  init := (fun i => i.val, ⟨16, []⟩)
  round _ q := chachaDRLets q
  feed q := (fun i => q.2.next + i.val, keccakTPushAll (List.ofFn (chachaFeedE q.1)) q.2)
  init_spec ρ := chachaInit_stateInv ρ
  round_spec _ ρ q v hq := chachaDRLets_spec ρ q v hq
  feed_spec ρ q v hq := funext fun i => chachaFeedLets_stateInv ρ q v hq i

/-- **The reference function of the ChaCha20 instance is `ChaCha20Block.chachaBlock`.** -/
theorem chachaRoundHash_ref (S : Fin 16 → BitVec 32) :
    chachaRoundHash.ref (Fin.append S ![]) = chachaBlock S := by
  have hS : Fin.append S (![] : Fin 0 → BitVec 32) = S := by
    funext i
    exact Fin.append_left S ![] i
  have hc : (List.range 10).foldl (fun s _ => doubleRound s) S = chachaCore S := by
    rfl
  have h : chachaRoundHash.ref S = chachaBlock S := by
    funext i
    exact congrArg (fun v : Fin 16 → BitVec 32 => v i + S i) hc
  exact (congrArg chachaRoundHash.ref hS).trans h

/-- **The value of the ChaCha20 instance**: at the input array `S` of the sixteen state words
    and any contents `O` of the output array, the program of the record returns
    `ChaCha20Block.chachaBlock S`. -/
theorem chachaRoundHash_body_value (S O : Fin 16 → BitVec 32) :
    chachaRoundHash.body.denote (.cons S (.cons O .nil)) = chachaBlock S :=
  (chachaRoundHash.body_value S ![] O).trans (chachaRoundHash_ref S)

end CatCrypt.Crypto.SecureCompilation.HashTemplate
