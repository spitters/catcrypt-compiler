/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.RelationalWRP

/-!
# The compilation lemmas of the relational compilers as registered refinements

`RelationalWRP` states the judgements of `RelationalCompile` and `RelationalCompileHigh` as
refinements `RefinementWP.Refines`. This module registers the atomic compilation lemmas for
`wrp_step` and gives a structural step for the sequencing of fragments.

* The atomic fragments of the jasmin engine (`emitOp`, `cp`, `emitRotr`) are instances of
  `RefinesCall`, each obtained from the compilation lemma `Refines.arith`, `.copy`, `.leafRotr`
  through `refines_iff_wrp`. The field engine's `bindOp` is registered in `RelationalWRP`.
* `refines_frag_seq` and `refines_ffrag_seq` are the sequencing rules of the two engines: the
  refinement of `Frag.seq f₁ f₂` by `stepPT s₁ >>= fun _ => A` follows from the refinement of
  `f₁` by `s₁` and of `f₂` by `A`. The `wrp_leaf` arm below applies them at a goal whose
  concrete program is a `Frag.seq` or `FFrag.seq`, so `wrp_steps` decomposes a sequenced
  fragment.
* `bindOp_compile` registers the field operation for `wrp_compile`. The jasmin fragments have no
  `CompileCall` instance: the result type `s` of `Frag w s` is not determined by the abstract
  step.

## Main definitions

* `FFrag.seq`: the sequence of two field fragments.

## Main results

* `refines_frag_seq`, `refines_ffrag_seq`: sequencing of fragments.
* `emitSigma_wrp`, `emitSigma_refines_of_wrp`: the big-sigma leaf of SHA-2 by `wrp_steps` and the
  statement of `RelationalCompile.Refines` derived from it.
* `dotFrag_wrp`, `dotFrag_frefines_of_wrp`: the dot-product kernel by `wrp_steps` and the
  statement of `FRefines` derived from it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.RelationalWRP

open RefinementWP Std.WP Lean.Order
open CatCrypt.Crypto.SecureCompilation.VIR

/-! ## Atomic fragments over `jasminDialect` -/

section Jasmin

open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.Sha2Emit
open CatCrypt.Crypto.SecureCompilation.RelationalCompile

variable {w : Nat} {s : JasminTy}

/-- The compilation lemma of a scalar operation, registered for `wrp_step`. -/
instance arith_call (op : JasminBinOp) (dst : Nat) (a b : Src) :
    RefinesCall (fragPT (s := s) (fun {Γ} (e : Env w Γ) k => emitOp e op dst a b k))
      (stepPT (arithStep (w := w) op dst a b))
      (Concretization.ofStateRel (viewRel w)) (fun _ : Unit => (bot : Unit)) True
      (fun _ _ _ => True) :=
  ⟨fun _ => (refines_iff_wrp _ _).1 (Refines.arith op dst a b)⟩

/-- The compilation lemma of a slot copy, registered for `wrp_step`. -/
instance copy_call (dst src : Nat) :
    RefinesCall (fragPT (s := s) (fun {Γ} (e : Env w Γ) k => cp e dst src k))
      (stepPT (copyStep (w := w) dst src))
      (Concretization.ofStateRel (viewRel w)) (fun _ : Unit => (bot : Unit)) True
      (fun _ _ _ => True) :=
  ⟨fun _ => (refines_iff_wrp _ _).1 (Refines.copy dst src)⟩

/-- The compilation lemma of a rotate leaf, registered for `wrp_step`. -/
instance leafRotr_call (out src n scA scB : Nat) :
    RefinesCall (fragPT (s := s) (fun {Γ} (e : Env w Γ) k => emitRotr e out src n scA scB k))
      (stepPT (rotrStep (w := w) out src n scA scB))
      (Concretization.ofStateRel (viewRel w)) (fun _ : Unit => (bot : Unit)) True
      (fun _ _ _ => True) :=
  ⟨fun _ => (refines_iff_wrp _ _).1 (Refines.leafRotr out src n scA scB)⟩

/-- Sequencing of fragments: the refinement of the first fragment by the first step and of the
    second fragment by the rest of the abstract program gives the refinement of the sequence by
    the sequence of the abstract program. -/
theorem refines_frag_seq {spec₁ : StateStep w} {A : MonoPT (View w) Unit}
    (f₁ f₂ : Frag w s)
    (h₁ : RefinementWP.Refines top (Concretization.ofStateRel (viewRel w))
      (fun _ : Unit => (bot : Unit)) (fragPT f₁) (stepPT spec₁) (fun _ _ _ => True))
    (h₂ : RefinementWP.Refines top (Concretization.ofStateRel (viewRel w))
      (fun _ : Unit => (bot : Unit)) (fragPT f₂) A (fun _ _ _ => True)) :
    RefinementWP.Refines top (Concretization.ofStateRel (viewRel w))
      (fun _ : Unit => (bot : Unit)) (fragPT (Frag.seq f₁ f₂))
      (stepPT spec₁ >>= fun _ => A) (fun _ _ _ => True) :=
  Refines.of_wp_le (fragPT_seq f₁ f₂)
    (RefinementWP.Refines.seq _ h₁ fun _ _ =>
      h₂.mono (le_top _) fun _ _ => PartialOrder.rel_refl)

end Jasmin

/-! ## Sequencing of field fragments -/

section Field

open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.RelationalCompileHigh

variable {Γ Δ Δ₂ : Ctxt fieldDialect}

/-- The sequence of two field fragments: the second is applied to the continuation of the
    first. -/
abbrev FFrag.seq (f₁ : FFrag Γ Δ) (f₂ : FFrag Δ Δ₂) : FFrag Γ Δ₂ :=
  fun {_} k => f₁ (f₂ k)

/-- Sequencing of field fragments: the refinement of the first fragment by the first step and of
    the second fragment by the rest of the abstract program gives the refinement of the sequence
    by the sequence of the abstract program. -/
theorem refines_ffrag_seq {spec₁ : FStateStep Γ Δ} {A : MonoPT FState Unit}
    (f₁ : FFrag Γ Δ) (f₂ : FFrag Δ Δ₂)
    (h₁ : RefinementWP.Refines top (Concretization.id (APred := FState → Prop))
      (fun e : Unit => e) (ffragPT f₁) (fstepPT spec₁) (fun _ _ _ => True))
    (h₂ : RefinementWP.Refines top (Concretization.id (APred := FState → Prop))
      (fun e : Unit => e) (ffragPT f₂) A (fun _ _ _ => True)) :
    RefinementWP.Refines top (Concretization.id (APred := FState → Prop))
      (fun e : Unit => e) (ffragPT (FFrag.seq f₁ f₂))
      (fstepPT spec₁ >>= fun _ => A) (fun _ _ _ => True) :=
  Refines.of_wp_le (ffragPT_seq f₁ f₂)
    (RefinementWP.Refines.seq _ h₁ fun _ _ =>
      h₂.mono (le_top _) fun _ _ => PartialOrder.rel_refl)

end Field

end CatCrypt.Crypto.SecureCompilation.RelationalWRP

end

/-! ## The `wrp_leaf` arm for sequenced fragments -/

public meta section

namespace RefinementWP

/-- The arm of `wrp_leaf` for a concrete program that is the sequence of two fragments: it splits
    the goal by `refines_frag_seq` or `refines_ffrag_seq` and runs `wrp_steps` on both parts. -/
macro_rules
  | `(tactic| wrp_leaf) =>
    `(tactic| first
      | (refine CatCrypt.Crypto.SecureCompilation.RelationalWRP.refines_frag_seq _ _ ?_ ?_
         <;> wrp_steps)
      | (refine CatCrypt.Crypto.SecureCompilation.RelationalWRP.refines_ffrag_seq _ _ ?_ ?_
         <;> wrp_steps))

end RefinementWP

end

/-! ## Replays -/

@[expose] public section

namespace CatCrypt.Crypto.SecureCompilation.RelationalWRP

open RefinementWP Std.WP Lean.Order
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.Sha2Emit
open CatCrypt.Crypto.SecureCompilation.RelationalCompile

/-- The big-sigma leaf `emitSigma` refines the sequence of its five steps, by the registered
    rotate and xor calls and sequencing. -/
theorem emitSigma_wrp (w out src r1 r2 r3 scA scB scC : Nat) :
    RefinementWP.Refines top (Concretization.ofStateRel (viewRel w))
      (fun _ : Unit => (bot : Unit))
      (fragPT (s := Rw w) (fun {Γ} (e : Env w Γ) k =>
        emitSigma e out src r1 r2 r3 false scA scB scC k))
      (stepPT (rotrStep (w := w) out src r1 scA scB) >>= fun _ =>
        stepPT (rotrStep (w := w) scC src r2 scA scB) >>= fun _ =>
        stepPT (arithStep (w := w) .xor out (.sl out) (.sl scC)) >>= fun _ =>
        stepPT (rotrStep (w := w) scC src r3 scA scB) >>= fun _ =>
        stepPT (arithStep (w := w) .xor out (.sl out) (.sl scC)))
      (fun _ _ _ => True) := by
  refine refines_frag_seq (s := Rw w)
    (fun {Γ} (e : Env w Γ) k => emitRotr e out src r1 scA scB k)
    (Frag.seq (fun {Γ} (e : Env w Γ) k => emitRotr e scC src r2 scA scB k)
      (Frag.seq (fun {Γ} (e : Env w Γ) k => emitOp e .xor out (.sl out) (.sl scC) k)
        (Frag.seq (fun {Γ} (e : Env w Γ) k => emitRotr e scC src r3 scA scB k)
          (fun {Γ} (e : Env w Γ) k => emitOp e .xor out (.sl out) (.sl scC) k)))) ?_ ?_
  all_goals wrp_steps

/-- `RelationalCompile.Refines` of the big-sigma leaf, from its refinement by `wrp_steps`. -/
theorem emitSigma_refines_of_wrp (w out src r1 r2 r3 scA scB scC : Nat) :
    Refines (s := Rw w)
      (fun vw =>
        arithStep (w := w) .xor out (.sl out) (.sl scC)
          (rotrStep (w := w) scC src r3 scA scB
            (arithStep (w := w) .xor out (.sl out) (.sl scC)
              (rotrStep (w := w) scC src r2 scA scB
                (rotrStep (w := w) out src r1 scA scB vw)))))
      (fun {Γ} (e : Env w Γ) k => emitSigma e out src r1 r2 r3 false scA scB scC k) :=
  (refines_iff_wrp _ _).2 (emitSigma_wrp w out src r1 r2 r3 scA scB scC)

open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.RelationalCompileHigh
open CatCrypt.Crypto.SecureCompilation.RelationalCompileHigh.Demo

/-- The dot-product kernel refines the sequence of its three steps by the registered `bindOp`
    calls and sequencing. -/
theorem dotFrag_wrp (p : Nat) :
    RefinementWP.Refines top (Concretization.id (APred := FState → Prop)) (fun e : Unit => e)
      (ffragPT (dotFrag p))
      (fstepPT (fOpStep (.fMul p) (.cons (va (p := p)) (.cons vb .nil))) >>= fun _ =>
        fstepPT (Γ := FieldTy.fp p :: Γ₀ p)
          (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil))) >>= fun _ =>
        fstepPT (Γ := FieldTy.fp p :: FieldTy.fp p :: Γ₀ p)
          (fOpStep (.fAdd p) (.cons (.there .here) (.cons .here .nil))))
      (fun _ _ _ => True) := by
  refine refines_ffrag_seq (Γ := Γ₀ p)
    (bindOp (.fMul p) (.cons (va (p := p)) (.cons vb .nil)))
    (FFrag.seq (Γ := FieldTy.fp p :: Γ₀ p)
      (bindOp (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil)))
      (bindOp (.fAdd p) (.cons (.there .here) (.cons .here .nil)))) ?_ ?_
  all_goals wrp_steps

/-- `RelationalCompileHigh.Demo.dotFrag_refines` from the refinement by `wrp_steps`. -/
theorem dotFrag_frefines_of_wrp (p : Nat) : FRefines (dotStep p) (dotFrag p) := by
  rw [frefines_iff_wrp]
  refine Refines.of_abs_wp_le ?_ (dotFrag_wrp p)
  intro Q E st H
  refine MonoPT.mono (fstepPT (fOpStep (.fMul p) (.cons (va (p := p)) (.cons vb .nil)))) _ _
    (fun _ st' => wp_fstepPT_seq (Γ := FieldTy.fp p :: Γ₀ p)
      (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil)))
      (fOpStep (.fAdd p) (.cons (.there .here) (.cons .here .nil))) Q E st') st ?_
  exact wp_fstepPT_seq (Γ := Γ₀ p) (fOpStep (.fMul p) (.cons (va (p := p)) (.cons vb .nil)))
    (fun V => fOpStep (.fAdd p) (.cons (.there .here) (.cons .here .nil))
      (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil)) V)) Q E st H

/-! ## Compilation by `wrp_compile` -/

/-- The compilation of a field operation: the abstract step compiles to the one-op fragment. -/
instance bindOp_compile (op : FieldOp) {Γ : Ctxt fieldDialect}
    (args : HVector (fun ty => Ctxt.Var Γ ty) (DialectSignature.sig (d := fieldDialect) op)) :
    CompileCall (fstepPT (fOpStep op args)) (ffragPT (bindOp op args))
      (Concretization.id (APred := FState → Prop)) (fun e : Unit => e) True
      (fun _ _ _ => True) :=
  ⟨fun _ => (frefines_iff_wrp _ _).1 (FRefines.fieldOp op args)⟩

/-- `wrp_compile` finds the concrete program of a two-step abstract program. -/
example (p : Nat) :
    ∃ c : MonoPT FState Unit,
      RefinementWP.Refines top (Concretization.id (APred := FState → Prop)) (fun e : Unit => e) c
        (fstepPT (fOpStep (.fMul p) (.cons (va (p := p)) (.cons vb .nil))) >>= fun _ =>
          fstepPT (Γ := FieldTy.fp p :: Γ₀ p)
            (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil))))
        (fun _ _ _ => True) := by
  wrp_compile

end CatCrypt.Crypto.SecureCompilation.RelationalWRP

end
