/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.StraightLine

/-!
# Round-based hash functions as `jasminDialect` templates

A `RoundHash` is a hash function given by an initial state, a number of rounds and output
words over machine words, each with a let-list of word expressions that computes it. Its
program loads the input array, runs the compiled let-list on the array words and the register
words, and stores the output words into a separate array at register indices, the form
`compileRegion` accepts. The proofs go by one invariant per round and do not depend on the
round count.

## Main definitions

* `RoundHash`: the record of a round-based hash function.
* `RoundHash.ref`, `RoundHash.body`: its reference function and its program.

## Main results

* `RoundHash.body_value`: the program returns the reference function.
* `RoundHash.body_events`: the program has fixed events.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.ModArithLimbTemplate (LeakFixed)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open Ctxt (Var Valuation)

/-! ## 1. Register inputs -/

/-- The context `Γ` extended by `n` registers of width `w` in front. -/
abbrev regsCtxt (w n : Nat) (Γ : Ctxt jasminDialect) : Ctxt jasminDialect :=
  List.replicate n (JasminTy.reg w) ++ Γ

/-- The variable of the `i`-th of the `n` registers in front of `Γ`. -/
def regsVar {w : Nat} {Γ : Ctxt jasminDialect} :
    (n : Nat) → Fin n → Var (regsCtxt w n Γ) (.reg w)
  | _ + 1, ⟨0, _⟩ => .here
  | n + 1, ⟨i + 1, h⟩ => (regsVar n ⟨i, Nat.lt_of_succ_lt_succ h⟩).there

/-- The variable `v` of `Γ` behind `n` registers. -/
def regsSkip {w : Nat} {Γ : Ctxt jasminDialect} {t : JasminTy} (v : Var Γ t) :
    (n : Nat) → Var (regsCtxt w n Γ) t
  | 0 => v
  | n + 1 => (regsSkip v n).there

/-- The valuation with the values `T` of the `n` registers in front of `V`. -/
def regsVal {w : Nat} {Γ : Ctxt jasminDialect} (V : Valuation Γ) :
    (n : Nat) → (Fin n → BitVec w) → Valuation (regsCtxt w n Γ)
  | 0, _ => V
  | n + 1, T => .cons (T 0) (regsVal V n fun i => T i.succ)

theorem regsVar_lookup {w : Nat} {Γ : Ctxt jasminDialect} (V : Valuation Γ) :
    ∀ (n : Nat) (T : Fin n → BitVec w) (i : Fin n), (regsVar n i).lookup (regsVal V n T) = T i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | n + 1, T, ⟨i + 1, h⟩ => regsVar_lookup V n (fun i => T i.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem regsSkip_lookup {w : Nat} {Γ : Ctxt jasminDialect} {t : JasminTy} (V : Valuation Γ)
    (v : Var Γ t) : ∀ (n : Nat) (T : Fin n → BitVec w),
      (regsSkip v n).lookup (regsVal V n T) = v.lookup V
  | 0, _ => rfl
  | n + 1, T => regsSkip_lookup V v n fun i => T i.succ

/-! ## 2. The record -/

/-- The state numbered `q.1` in the let-list `q.2`, whose first binding is the word numbered
    `b`, holds the values `v` at the values `ρ` of the input words. -/
def StateInv {w n : Nat} (b : Nat) (ρ : Nat → BitVec w) (q : (Fin n → Nat) × LetSt w)
    (v : Fin n → BitVec w) : Prop :=
  q.2.Good b ∧ (∀ i, q.1 i < q.2.next) ∧ (fun i => q.2.val b ρ (q.1 i)) = v

/-- **A round-based hash function over machine words**: reference functions for the initial
    state, a round and the output words, let-lists that compute them, and the correctness of
    each let-list. The inputs are `nMem` words of a stack array, numbered from `0`, and `nReg`
    register words, numbered from `nMem`; the bound words are numbered from `nMem + nReg`. A
    message schedule is part of the state. -/
structure RoundHash where
  /-- The word width. -/
  w : Nat
  /-- The number of input words in the input array. -/
  nMem : Nat
  /-- The number of input words in registers. -/
  nReg : Nat
  /-- The number of state words. -/
  nSt : Nat
  /-- The number of output words. -/
  nOut : Nat
  /-- The number of rounds. -/
  rounds : Nat
  /-- The input array has indices of 64 bits. -/
  nMem_le : nMem ≤ 2 ^ 64
  /-- The output array has indices of 64 bits. -/
  nOut_le : nOut ≤ 2 ^ 64
  /-- The initial state of the input words. -/
  initRef : (Fin (nMem + nReg) → BitVec w) → Fin nSt → BitVec w
  /-- The round `r` on the input words and the state. -/
  roundRef : Nat → (Fin (nMem + nReg) → BitVec w) → (Fin nSt → BitVec w) → Fin nSt → BitVec w
  /-- The output words of the input words and the last state. -/
  feedRef : (Fin (nMem + nReg) → BitVec w) → (Fin nSt → BitVec w) → Fin nOut → BitVec w
  /-- The word numbers of the initial state and its let-list. -/
  init : (Fin nSt → Nat) × LetSt w
  /-- The round `r` on the word numbers of the state. -/
  round : Nat → (Fin nSt → Nat) × LetSt w → (Fin nSt → Nat) × LetSt w
  /-- The word numbers of the output words. -/
  feed : (Fin nSt → Nat) × LetSt w → (Fin nOut → Nat) × LetSt w
  /-- The let-list of the initial state computes `initRef`. -/
  init_spec : ∀ ρ : Nat → BitVec w,
    StateInv (nMem + nReg) ρ init (initRef fun j => ρ j.val)
  /-- The let-list of a round computes `roundRef`. -/
  round_spec : ∀ (r : Nat) (ρ : Nat → BitVec w) (q : (Fin nSt → Nat) × LetSt w)
    (v : Fin nSt → BitVec w), StateInv (nMem + nReg) ρ q v →
      StateInv (nMem + nReg) ρ (round r q) (roundRef r (fun j => ρ j.val) v)
  /-- The let-list of the output words computes `feedRef`. -/
  feed_spec : ∀ (ρ : Nat → BitVec w) (q : (Fin nSt → Nat) × LetSt w)
    (v : Fin nSt → BitVec w), StateInv (nMem + nReg) ρ q v →
      (fun i => (feed q).2.val (nMem + nReg) ρ ((feed q).1 i)) = feedRef (fun j => ρ j.val) v

/-- The word numbered `i` of `a` array words `mem` followed by `n` register words `regs`. -/
def inputWord {α : Type} (a n : Nat) (regs : Fin n → α) (mem : Nat → α) (i : Nat) : α :=
  if h : a ≤ i ∧ i - a < n then regs ⟨i - a, h.2⟩ else mem i

namespace RoundHash

/-- **The reference function**: the rounds over the initial state, then the output words. -/
def ref (R : RoundHash) (I : Fin (R.nMem + R.nReg) → BitVec R.w) : Fin R.nOut → BitVec R.w :=
  R.feedRef I ((List.range R.rounds).foldl (fun s r => R.roundRef r I s) (R.initRef I))

/-- The word numbers of the output words and the let-list of the whole function. -/
def lets (R : RoundHash) : (Fin R.nOut → Nat) × LetSt R.w :=
  R.feed ((List.range R.rounds).foldl (fun q r => R.round r q) R.init)

/-- The input context: the input array, the input registers and the output array. -/
abbrev inCtxt (R : RoundHash) : Ctxt jasminDialect :=
  .stackArr R.w R.nMem :: regsCtxt R.w R.nReg [.stackArr R.w R.nOut]

/-- **The hash function as a `jasminDialect` program**: the loads of the input array, the
    compiled let-list, and the stores of the output words into the output array at register
    indices. The program does not read the output array. -/
def body (R : RoundHash) : Com jasminDialect R.inCtxt (.stackArr R.w R.nOut) :=
  genLoad Var.here 0 fun ρ0 v0 =>
  genLoads (List.range' 1 (R.nMem - 1)) (ρ0 _ .here) 1 (fun _ => v0) fun ρ1 env1 =>
  genLetsR R.lets.2.rev.reverse (R.nMem + R.nReg)
    (inputWord R.nMem R.nReg (fun i => ρ1 _ (ρ0 _ (regsVar R.nReg i).there)) env1) fun ρ2 env2 =>
  genStoresIdx ((List.finRange R.nOut).map fun i => (i.val, R.lets.1 i))
    (ρ2 _ (ρ1 _ (ρ0 _ (regsSkip .here R.nReg).there))) env2

/-- The let-list of the whole function computes the reference function. -/
theorem lets_spec (R : RoundHash) (ρ : Nat → BitVec R.w) :
    (fun i => R.lets.2.val (R.nMem + R.nReg) ρ (R.lets.1 i)) = R.ref fun j => ρ j.val :=
  R.feed_spec ρ _ _ (List.foldl_rel (r := StateInv (R.nMem + R.nReg) ρ) (R.init_spec ρ)
    fun r _ q v hq => R.round_spec r ρ q v hq)

/-- **The events of the program are fixed** at leakage parameters with no variable-time
    operation. -/
theorem body_events (R : RoundHash) (Pj : JLeakParams) (hV : ∀ op, Pj.opVT op = none) :
    LeakFixed (jLeakModel Pj) R.body := by
  unfold body
  exact genLoad_fixed Pj hV _ _ _ fun _ _ => genLoads_fixed Pj hV _ _ _ _ _ fun _ _ =>
    genLetsR_fixed Pj hV _ _ _ _ fun _ _ => genStoresIdx_fixed Pj hV _ _ _

end RoundHash

/-- Stores of the words `g j` at the indices `j` of a list write `g j` at each listed index. -/
theorem foldl_storesFin {w m : Nat} (l : List (Fin m)) (g : Fin m → Nat) (ρv : Nat → BitVec w)
    (A : Fin m → BitVec w) :
    (l.map fun j => (j.val, g j)).foldl (fun A p => stackSet A p.1 (ρv p.2)) A =
      fun i => if i ∈ l then ρv (g i) else A i := by
  have hset : ∀ (A : Fin m → BitVec w) (j : Fin m) (v : BitVec w),
      stackSet A j.val v = fun i => if i = j then v else A i := by
    intro A j v
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := j.isLt; omega⟩
    funext i
    simp [stackSet, Nat.mod_eq_of_lt j.isLt]
  induction l generalizing A with
  | nil => funext i; simp
  | cons j l ih =>
      simp only [List.map_cons, List.foldl_cons, ih, hset]
      funext i
      by_cases hi : i ∈ l <;> by_cases hij : i = j <;> simp_all

/-- The input words after the loads are the array words followed by the register words. -/
theorem inputWord_loadVals {w a n : Nat} (ha : a ≤ 2 ^ 64) (A : Fin a → BitVec w)
    (T : Fin n → BitVec w) :
    (fun j : Fin (a + n) => inputWord a n T (loadVals A
      (fun _ => stackGet A (BitVec.ofNat 64 0).toNat) 1 (List.range' 1 (a - 1))) j.val) =
      Fin.append A T := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hi := i.isLt
    have hget : stackGet A (BitVec.ofNat 64 i.val).toNat = A i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact stackGet_id A i
    rw [Fin.append_left, ← hget, inputWord, dite_eq_right (by simp), loadVals_apply]
    by_cases h0 : i.val = 0
    · simp [h0]
    · rw [ite_eq_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_range', Fin.val_castAdd, show 1 + 1 * (i.val - 1) = i.val by omega]
  · rw [Fin.append_right]
    simp [inputWord]

/-- **The value of the program**: at the array words `A`, the register words `T` and any
    contents `O` of the output array, the program returns the reference function. -/
theorem RoundHash.body_value (R : RoundHash) (A : Fin R.nMem → BitVec R.w)
    (T : Fin R.nReg → BitVec R.w) (O : Fin R.nOut → BitVec R.w) :
    R.body.denote (.cons A
        (regsVal (Γ := [.stackArr R.w R.nOut]) (.cons O .nil) R.nReg T)) =
      R.ref (Fin.append A T) := by
  unfold RoundHash.body
  refine genLoad_denote _ 0 _ _ A rfl _ fun ρ0 V0 v0 hρ0 hv0 => ?_
  refine genLoads_denote _ _ 1 _ _ V0 A (hρ0 _ _)
    (fun _ => stackGet A (BitVec.ofNat 64 0).toNat) (fun _ => hv0) _
    fun ρ1 V1 env1 hρ1 henv1 => ?_
  refine genLetsR_denote _ _ _ _ V1 (inputWord R.nMem R.nReg T (loadVals A
    (fun _ => stackGet A (BitVec.ofNat 64 0).toNat) 1 (List.range' 1 (R.nMem - 1)))) ?_ _
    fun ρ2 V2 env2 hρ2 henv2 => ?_
  · intro i
    unfold inputWord
    split_ifs with h
    · exact ((hρ1 _ _).trans (hρ0 _ _)).trans (regsVar_lookup _ _ T _)
    · exact henv1 i
  refine (genStoresIdx_denote _ _ env2 V2 O (((hρ2 _ _).trans ((hρ1 _ _).trans
    (hρ0 _ _))).trans (regsSkip_lookup _ _ _ T)) _ henv2 ?_).trans ?_
  · intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    exact lt_of_lt_of_le j.isLt R.nOut_le
  · rw [foldl_storesFin, ← inputWord_loadVals R.nMem_le A T]
    refine Eq.trans ?_ (R.lets_spec _)
    funext i
    simp [LetSt.val]

end CatCrypt.Crypto.SecureCompilation.HashTemplate
