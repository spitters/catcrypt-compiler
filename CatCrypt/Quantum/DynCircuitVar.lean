/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitCheck
public import CatCrypt.Quantum.Optimization.DynRefinesWP

/-!
# Classical bits and bounded integer variables of dynamic circuits

Derived forms of the classical assignment `DCircuit.assign`. A bit written from a Boolean
expression of the register (`DCircuit.setBit`) gives the loop with a computed guard
`DCircuit.whileE b e body`: the guard `e` is evaluated into the scratch bit `b` before the
loop and after each pass, and the loop runs on that bit. Its weakest precondition unfolds as the
loop on `e` (`DCircuit.wp_whileE_unfold`), and it has a loop rule of partial correctness from an
invariant (`DCircuit.le_wlp_whileE`).

A `w`-bit unsigned variable `IVar m w` is an injective choice of `w` bit positions of the
register, least significant first. Its value is the number its bits encode (`IVar.get`), and
`IVar.set v` writes `v mod 2 ^ w` into its bits and leaves the other bits alone
(`IVar.get_set`, `IVar.set_of_not_mem`); this is the fixed-width reading of OpenQASM 3
`uint[w]` (Cross et al., ACM TQC 2022). The assignment `x := e` is `DCircuit.setVar`, and the
circuit chosen by the value of `x` is the case split on the bits of `x` (`DCircuit.caseVar`).

## Main definitions

* `DCircuit.setBit b e`, `DCircuit.whileE b e body`: bit assignment and the loop with a
  computed guard.
* `IVar m w`, `IVar.get`, `IVar.set`, `IVar.bits`: bounded unsigned variables in the register.
* `DCircuit.setVar x e`, `DCircuit.caseVar x f`: variable assignment and the case split on a
  variable.

## Main results

* `DCircuit.wp_whileE_unfold`: the fixed-point equation of the computed-guard loop.
* `DCircuit.le_wlp_whileE`: the loop rule of partial correctness for the computed-guard loop.
* `IVar.get_set`, `IVar.get_set_of_disjoint`, `IVar.set_set`, `IVar.set_update_comm`.
* `DCircuit.wp_setVar`, `DCircuit.wp_caseVar`: the weakest preconditions of the variable forms.
* `DRefines.assign`, `DRefines.whileE`: refinement is a congruence for the derived forms.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QHLTotal
open CatCrypt.Quantum.QHL (Effect)

noncomputable section

namespace CatCrypt.Quantum

namespace DCircuit

variable {n m : ℕ}

/-! ## Sequencing and assignment -/

/-- Unfolding lemma of `wp` at a sequence: the composition of the transformers. -/
@[simp, grind =]
theorem wp_seq (c₁ c₂ : DCircuit n m) (Q : CReg m → Effect (2 ^ n)) :
    wp (.seq c₁ c₂) Q = wp c₁ (wp c₂ Q) := rfl

/-- The weakest liberal precondition of a sequence is the composition of the transformers. -/
@[simp, grind =]
theorem wlp_seq (c₁ c₂ : DCircuit n m) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wlp (.seq c₁ c₂) Q s = wlp c₁ (wlp c₂ Q) s := by
  simp only [wlp, denoteCP, CPComp.toQComp_qbind, wpQCompPartial_qbind]
  rfl

/-- The weakest liberal precondition of an assignment substitutes in the postcondition. -/
@[simp, grind =]
theorem wlp_assign (f : CReg m → CReg m) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wlp (.assign f : DCircuit n m) Q s = Q (f s) := by
  simp only [wlp, denoteCP, CPComp.toQComp_qpure, wpQCompPartial_qpure]

/-! ## Bit assignment and the loop with a computed guard -/

/-- Write bit `b` with the value of the Boolean expression `e` at the register. -/
def setBit (b : Fin m) (e : CReg m → Bool) : DCircuit n m :=
  .assign fun s => Function.update s b (e s)

/-- The weakest liberal precondition of a bit assignment. -/
@[simp, grind =]
theorem wlp_setBit (b : Fin m) (e : CReg m → Bool) (Q : CReg m → Effect (2 ^ n)) :
    wlp (setBit b e : DCircuit n m) Q = fun s => Q (Function.update s b (e s)) :=
  funext fun s => wlp_assign _ Q s

/-- Unfolding lemma of `wp` at a bit assignment. -/
@[simp, grind =]
theorem wp_setBit (b : Fin m) (e : CReg m → Bool) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp (setBit b e : DCircuit n m) Q s = Q (Function.update s b (e s)) := rfl

/-- The loop with the computed guard `e`, held in the scratch bit `b`:
`b := e; while b { body; b := e }`. -/
def whileE (b : Fin m) (e : CReg m → Bool) (body : DCircuit n m) : DCircuit n m :=
  .seq (setBit b e) (.whileBit b (.seq body (setBit b e)))

/-- The fixed-point equation of the computed-guard loop. -/
theorem wp_whileE_unfold (b : Fin m) (e : CReg m → Bool) (body : DCircuit n m)
    (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp (whileE b e body) Q s =
      if e s then wp body (wp (whileE b e body) Q) (Function.update s b true)
      else Q (Function.update s b false) := by
  simp only [whileE, wp_seq, wp_setBit]
  rw [wp_whileBit_unfold, Function.update_self, wp_seq]
  cases e s <;> rfl

/-- **Loop rule** of partial correctness for the computed-guard loop. The guard `e` does not
read the scratch bit `b`; the invariant `I` is required at the registers whose bit `b` holds
the value of the guard. -/
theorem le_wlp_whileE (b : Fin m) (e : CReg m → Bool) (body : DCircuit n m)
    (I Q : CReg m → Effect (2 ^ n)) (he : ∀ s r, e (Function.update s b r) = e s)
    (hbody : ∀ s, s b = e s → e s = true →
      I s ≤ wlp body (fun t => I (Function.update t b (e t))) s)
    (hexit : ∀ s, s b = e s → e s = false → I s ≤ Q s) (s : CReg m) :
    I (Function.update s b (e s)) ≤ wlp (whileE b e body) Q s := by
  have hJ : ∀ t, (if Function.update t b (e t) b = e (Function.update t b (e t))
      then I (Function.update t b (e t)) else ⊥) = I (Function.update t b (e t)) := by
    intro t
    simp only [Function.update_self, he, ite_true]
  have hloop := le_wlp_whileBit b (.seq body (setBit b e))
    (fun t => if t b = e t then I t else ⊥) Q ?_ ?_ (Function.update s b (e s))
  · rw [whileE, wlp_seq, wlp_setBit]
    simpa only [hJ] using hloop
  · intro t ht
    by_cases hte : t b = e t
    · simp only [hte, ↓reduceIte]
      rw [wlp_seq, wlp_setBit]
      simp only [hJ]
      exact hbody t hte (hte ▸ ht)
    · simp only [hte, ↓reduceIte]
      exact bot_le
  · intro t ht
    by_cases hte : t b = e t
    · simp only [hte, ↓reduceIte]
      exact hexit t hte (hte ▸ ht)
    · simp only [hte, ↓reduceIte]
      exact bot_le

end DCircuit

/-! ## Bounded unsigned variables -/

/-- A `w`-bit unsigned variable: its bit positions in the register, least significant first. -/
structure IVar (m w : ℕ) where
  /-- The register position of each bit of the variable. -/
  bit : Fin w → Fin m
  /-- Distinct bits of the variable sit at distinct positions. -/
  inj : Function.Injective bit

namespace IVar

variable {m w : ℕ}

/-- The value of the variable in a register. -/
def get (x : IVar m w) (s : CReg m) : ℕ := Nat.ofBits fun i => s (x.bit i)

/-- The register with the variable set to `v mod 2 ^ w`. -/
def set (x : IVar m w) (v : ℕ) (s : CReg m) : CReg m := fun j =>
  match (List.finRange w).find? fun i => x.bit i = j with
  | some i => v.testBit i
  | none => s j

/-- The bit positions of the variable as a list. -/
def bits (x : IVar m w) : List (Fin m) := List.ofFn x.bit

/-- The value of a `w`-bit variable is below `2 ^ w`. -/
theorem get_lt (x : IVar m w) (s : CReg m) : x.get s < 2 ^ w := by
  unfold get
  exact Nat.ofBits_lt_two_pow _

/-- Bit `i` of the variable after `set v` is bit `i` of `v`. -/
@[simp, grind =]
theorem set_bit (x : IVar m w) (v : ℕ) (s : CReg m) (i : Fin w) :
    x.set v s (x.bit i) = v.testBit i := by
  unfold set
  split
  · next i' h =>
    have := List.find?_some h
    grind [x.inj]
  · next h =>
    exact absurd (by simp) (List.find?_eq_none.mp h i (List.mem_finRange i))

/-- `set` leaves the positions outside the variable alone. -/
theorem set_of_not_mem (x : IVar m w) (v : ℕ) (s : CReg m) (j : Fin m)
    (h : ∀ i, x.bit i ≠ j) : x.set v s j = s j := by
  unfold set
  split
  · next i' h' =>
    have := List.find?_some h'
    grind
  · rfl

/-- The variable reads back the stored value modulo `2 ^ w`. -/
@[simp, grind =]
theorem get_set (x : IVar m w) (v : ℕ) (s : CReg m) : x.get (x.set v s) = v % 2 ^ w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [get, Nat.testBit_ofBits, Nat.testBit_mod_two_pow, set_bit]
  grind

/-- Setting a variable does not change a variable on disjoint bits. -/
theorem get_set_of_disjoint {w' : ℕ} (x : IVar m w) (y : IVar m w') (v : ℕ) (s : CReg m)
    (h : ∀ i i', x.bit i ≠ y.bit i') : y.get (x.set v s) = y.get s := by
  unfold get
  congr 1
  funext i
  exact set_of_not_mem x v s _ fun i' => h i' i

/-- The second write of a variable overwrites the first. -/
@[simp, grind =]
theorem set_set (x : IVar m w) (v v' : ℕ) (s : CReg m) : x.set v (x.set v' s) = x.set v s := by
  funext j
  unfold set
  split <;> grind

/-- Setting a variable commutes with the update of a position outside the variable. -/
theorem set_update_comm (x : IVar m w) (v : ℕ) (s : CReg m) (j : Fin m) (r : Bool)
    (h : ∀ i, x.bit i ≠ j) :
    x.set v (Function.update s j r) = Function.update (x.set v s) j r := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [set_of_not_mem x v _ k h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk]
    unfold set
    split
    · rfl
    · exact Function.update_of_ne hk _ _

/-- The value of the variable is determined by the restriction of the register to its bits. -/
theorem get_restrict (x : IVar m w) (s : CReg m) :
    x.get (fun i => if i ∈ x.bits then s i else false) = x.get s := by
  unfold get
  congr 1
  funext i
  simp [bits]

end IVar

namespace DCircuit

variable {n m w : ℕ}

/-- The assignment `x := e` of a variable. -/
def setVar (x : IVar m w) (e : CReg m → ℕ) : DCircuit n m := .assign fun s => x.set (e s) s

/-- Unfolding lemma of `wp` at a variable assignment. -/
@[simp, grind =]
theorem wp_setVar (x : IVar m w) (e : CReg m → ℕ) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp (setVar x e : DCircuit n m) Q s = Q (x.set (e s) s) := rfl

/-- The circuit chosen by the value of `x`: the case split on the bits of `x`. -/
def caseVar (x : IVar m w) (f : ℕ → DCircuit n m) : DCircuit n m :=
  caseReg x.bits fun t => f (x.get t)

/-- The case split on a variable runs the circuit of its value. -/
@[simp, grind =]
theorem wp_caseVar (x : IVar m w) (f : ℕ → DCircuit n m) (Q : CReg m → Effect (2 ^ n))
    (s : CReg m) : wp (caseVar x f) Q s = wp (f (x.get s)) Q s := by
  unfold caseVar
  rw [wp_caseReg, IVar.get_restrict]

end DCircuit

namespace Optimization.DynRefinesWP

variable {n m : ℕ}

/-- An assignment refines itself. -/
theorem DRefines.assign (f : CReg m → CReg m) :
    DRefines (.assign f : DCircuit n m) (.assign f) := fun _ _ => le_rfl

/-- Refinement is a congruence for the computed-guard loop. -/
theorem DRefines.whileE (b : Fin m) (e : CReg m → Bool) {c a : DCircuit n m}
    (h : DRefines c a) : DRefines (DCircuit.whileE b e c) (DCircuit.whileE b e a) :=
  DRefines.seq (DRefines.assign _)
    (DRefines.whileBit b (DRefines.seq h (DRefines.assign _)))

end Optimization.DynRefinesWP

end CatCrypt.Quantum
