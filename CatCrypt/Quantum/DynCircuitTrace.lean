/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitVar

/-!
# Gate traces and counted loops of dynamic circuits

A dynamic circuit without measurement and reset, run from a concrete classical register,
performs a fixed list of gates: the classical part (assignments, case splits on bits, loops on
bits) is determined by the register. `DCircuit.trace k c s` computes that list together with
the final register, giving each loop at most `k` tests of its guard; it returns `none` at a
measurement, a reset, or a loop that needs more tests. When the trace exists, the weakest
precondition of the circuit is the conjugation of the postcondition at the final register by
the matrix of the gate list (`DCircuit.wp_of_trace`), so checkers for gate lists apply to the
circuit.

The counted loop `DCircuit.forVar b x N body` runs `body 0, …, body (N - 1)` with the
counter in the variable `x` and the guard `x < N` in the scratch bit `b`. For a body that
neither reads nor writes `x` and `b`, and `N < 2 ^ w` (the counter does not overflow), its
weakest precondition at a postcondition that ignores `x` and `b` is that of the
straight-line unrolling (`DCircuit.wp_forVar`).

## Main definitions

* `DCircuit.iterTrace`, `DCircuit.trace`: the gate trace of a loop and of a circuit.
* `DCircuit.forVar`, `DCircuit.unrollFrom`: the counted loop and its unrolling.

## Main results

* `DCircuit.wp_of_trace`: a circuit with a gate trace acts as the gate list of the trace.
* `DCircuit.wp_forVar`: the counted loop has the weakest precondition of its unrolling.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons listMatrix_append)
open CatCrypt.Quantum.QHL (Effect)

noncomputable section

namespace CatCrypt.Quantum

namespace IVar

variable {m w : ℕ}

/-- Updating a position outside the variable does not change its value. -/
@[simp, grind =]
theorem get_update_of_not_mem (x : IVar m w) (s : CReg m) (j : Fin m) (r : Bool)
    (h : ∀ i, x.bit i ≠ j) : x.get (Function.update s j r) = x.get s := by
  unfold get
  congr 1
  funext i
  exact Function.update_of_ne (h i) _ _

end IVar

namespace DCircuit

variable {n m w : ℕ}

/-! ## Gate traces -/

/-- The gate trace of a loop on the bit `b` whose body has the trace `step`, with at most
`k` tests of the guard: the traces of the passes, concatenated, and the register at the exit;
`none` when the body has no trace or the loop needs more tests. -/
def iterTrace (step : CReg m → Option (CReg m × List (Gate n))) (b : Fin m) :
    ℕ → CReg m → Option (CReg m × List (Gate n))
  | 0, _ => none
  | k + 1, s =>
    if s b then (step s).bind fun p => (iterTrace step b k p.1).map fun q => (q.1, p.2 ++ q.2)
    else some (s, [])

/-- The gate trace of a circuit from the register `s`: the final register and the list of
gates performed, head gate first, with at most `k` guard tests per loop; `none` at a
measurement or a reset. -/
def trace (k : ℕ) : DCircuit n m → CReg m → Option (CReg m × List (Gate n))
  | .skip, s => some (s, [])
  | .gate g, s => some (s, [g])
  | .seq c₁ c₂, s =>
    (trace k c₁ s).bind fun p => (trace k c₂ p.1).map fun q => (q.1, p.2 ++ q.2)
  | .measure _ _, _ => none
  | .reset _, _ => none
  | .ifBit b c₁ c₂, s => if s b then trace k c₁ s else trace k c₂ s
  | .whileBit b body, s => iterTrace (trace k body) b k s
  | .assign f, s => some (f s, [])

/-- A loop whose body acts as the gate list of its trace acts as the gate list of the loop's
trace. -/
theorem wp_whileBit_of_iterTrace (b : Fin m) (body : DCircuit n m)
    (step : CReg m → Option (CReg m × List (Gate n)))
    (hstep : ∀ (s t : CReg m) (gs : List (Gate n)), step s = some (t, gs) →
      ∀ Q : CReg m → Effect (2 ^ n),
        (wp body Q s).val = (listMatrix gs)ᴴ * (Q t).val * listMatrix gs) :
    ∀ (k : ℕ) (s t : CReg m) (gs : List (Gate n)), iterTrace step b k s = some (t, gs) →
      ∀ Q : CReg m → Effect (2 ^ n),
        (wp (.whileBit b body) Q s).val = (listMatrix gs)ᴴ * (Q t).val * listMatrix gs
  | 0, s, t, gs, h, Q => by simp [iterTrace] at h
  | k + 1, s, t, gs, h, Q => by
    rw [wp_whileBit_unfold]
    by_cases hb : s b
    · rcases h₁ : step s with _ | ⟨s₁, g₁⟩
      · simp [iterTrace, hb, h₁] at h
      rcases h₂ : iterTrace step b k s₁ with _ | ⟨s₂, g₂⟩
      · simp [iterTrace, hb, h₁, h₂] at h
      simp only [iterTrace, hb, h₁, h₂, ite_true, Option.bind_some, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [hb, ↓reduceIte]
      rw [hstep s s₁ g₁ h₁, wp_whileBit_of_iterTrace b body step hstep k s₁ _ g₂ h₂,
        listMatrix_append, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · simp only [iterTrace, hb, Bool.false_eq_true, ite_false, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hb, listMatrix_nil]

/-- **Gate traces.** A circuit with a gate trace from `s` acts as the gate list of the trace:
its weakest precondition at `s` is the conjugation of the postcondition at the final register
by the matrix of the list. -/
theorem wp_of_trace (k : ℕ) (c : DCircuit n m) :
    ∀ (s t : CReg m) (gs : List (Gate n)), trace k c s = some (t, gs) →
      ∀ Q : CReg m → Effect (2 ^ n),
        (wp c Q s).val = (listMatrix gs)ᴴ * (Q t).val * listMatrix gs := by
  induction c with
  | skip =>
    intro s t gs h Q
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [wp, listMatrix_nil]
  | gate g =>
    intro s t gs h Q
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact wp_gates_val [g] Q s
  | seq c₁ c₂ ih₁ ih₂ =>
    intro s t gs h Q
    rcases h₁ : trace k c₁ s with _ | ⟨s₁, g₁⟩
    · simp [trace, h₁] at h
    rcases h₂ : trace k c₂ s₁ with _ | ⟨s₂, g₂⟩
    · simp [trace, h₁, h₂] at h
    simp only [trace, h₁, h₂, Option.bind_some, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [wp_seq, ih₁ s s₁ g₁ h₁, ih₂ s₁ _ g₂ h₂, listMatrix_append, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  | measure i b => intro s t gs h; simp [trace] at h
  | reset i => intro s t gs h; simp [trace] at h
  | ifBit b c₁ c₂ ih₁ ih₂ =>
    intro s t gs h Q
    simp only [wp]
    by_cases hb : s b
    · simp only [trace, hb, ite_true] at h
      simpa [hb] using ih₁ s t gs h Q
    · simp only [trace, hb, Bool.false_eq_true, ite_false] at h
      simpa [hb] using ih₂ s t gs h Q
  | whileBit b body ih => exact wp_whileBit_of_iterTrace b body _ ih k
  | assign f =>
    intro s t gs h Q
    simp only [trace, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [listMatrix_nil]

/-! ## Counted loops -/

/-- The counted loop `x := 0; while x < N { body x; x := x + 1 }`, its guard held in the
scratch bit `b`. -/
def forVar (b : Fin m) (x : IVar m w) (N : ℕ) (body : ℕ → DCircuit n m) : DCircuit n m :=
  .seq (setVar x fun _ => 0)
    (whileE b (fun s => decide (x.get s < N))
      (.seq (caseVar x body) (setVar x fun s => x.get s + 1)))

/-- The straight-line unrolling `body k; body (k + 1); …; body (k + j - 1)` of a counted loop. -/
def unrollFrom (body : ℕ → DCircuit n m) : ℕ → ℕ → DCircuit n m
  | _, 0 => .skip
  | k, j + 1 => .seq (body k) (unrollFrom body (k + 1) j)

/-- The computed-guard loop does not read its scratch bit on entry, when the guard does not
read it. -/
theorem wp_whileE_update (b : Fin m) (e : CReg m → Bool) (body : DCircuit n m)
    (Q : CReg m → Effect (2 ^ n)) (s : CReg m) (r : Bool)
    (he : e (Function.update s b r) = e s) :
    wp (whileE b e body) Q (Function.update s b r) = wp (whileE b e body) Q s := by
  simp only [whileE, wp_seq, wp_setBit, Function.update_idem, he]

/-- The loop of `forVar` from the counter value `k` with `j = N - k` passes left acts as
the unrolling from `k` of length `j`. -/
theorem wp_forVar_loop (b : Fin m) (x : IVar m w) (N : ℕ) (hN : N < 2 ^ w)
    (hb : ∀ i, x.bit i ≠ b) (body : ℕ → DCircuit n m)
    (hbody : ∀ k (Q : CReg m → Effect (2 ^ n)) (s : CReg m) v r,
      wp (body k) Q (Function.update (x.set v s) b r) =
        wp (body k) (fun t => Q (Function.update (x.set v t) b r)) s)
    (Q : CReg m → Effect (2 ^ n)) (hQ : ∀ s v r, Q (Function.update (x.set v s) b r) = Q s) :
    ∀ (j k : ℕ) (s : CReg m), k + j = N →
      wp (whileE b (fun s => decide (x.get s < N))
          (.seq (caseVar x body) (setVar x fun s => x.get s + 1))) Q (x.set k s) =
        wp (unrollFrom body k j) Q s := by
  intro j
  induction j with
  | zero =>
    intro k s hk
    obtain rfl : k = N := by omega
    rw [wp_whileE_unfold]
    have hk' : x.get (x.set k s) = k := by
      rw [IVar.get_set, Nat.mod_eq_of_lt hN]
    simp only [hk', lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, hQ]
    rfl
  | succ j ih =>
    intro k s hk
    rw [wp_whileE_unfold]
    have hk' : x.get (x.set k s) = k := by
      rw [IVar.get_set, Nat.mod_eq_of_lt (by omega)]
    have hlt : decide (x.get (x.set k s) < N) = true := by
      rw [hk']
      exact decide_eq_true (by omega)
    simp only [hlt, ↓reduceIte]
    rw [wp_seq, wp_caseVar, IVar.get_update_of_not_mem x _ b true hb, hk', hbody,
      unrollFrom, wp_seq]
    congr 1
    funext t
    rw [wp_setVar, IVar.get_update_of_not_mem x _ b true hb, IVar.get_set,
      Nat.mod_eq_of_lt (by omega), IVar.set_update_comm x _ _ b true hb, IVar.set_set,
      wp_whileE_update _ _ _ _ _ _ (by simp [IVar.get_update_of_not_mem x _ b _ hb])]
    exact ih (k + 1) t (by omega)

/-- **Counted loops.** For a body that commutes with writes of the counter `x` and the guard
bit `b`, a bound `N < 2 ^ w`, and a postcondition that ignores `x` and `b`, the counted
loop has the weakest precondition of its straight-line unrolling. -/
theorem wp_forVar (b : Fin m) (x : IVar m w) (N : ℕ) (hN : N < 2 ^ w)
    (hb : ∀ i, x.bit i ≠ b) (body : ℕ → DCircuit n m)
    (hbody : ∀ k (Q : CReg m → Effect (2 ^ n)) (s : CReg m) v r,
      wp (body k) Q (Function.update (x.set v s) b r) =
        wp (body k) (fun t => Q (Function.update (x.set v t) b r)) s)
    (Q : CReg m → Effect (2 ^ n)) (hQ : ∀ s v r, Q (Function.update (x.set v s) b r) = Q s)
    (s : CReg m) :
    wp (forVar b x N body) Q s = wp (unrollFrom body 0 N) Q s := by
  rw [forVar, wp_seq, wp_setVar]
  exact wp_forVar_loop b x N hN hb body hbody Q hQ N 0 s (by omega)

end DCircuit

end CatCrypt.Quantum
