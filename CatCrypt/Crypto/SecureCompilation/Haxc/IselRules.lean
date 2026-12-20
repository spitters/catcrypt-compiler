/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFChainCall
public import CatCrypt.Crypto.SecureCompilation.Dialects.ArithIselSoundness

/-!
# Instruction-selection rules for the e-graph pass on structured programs

The idioms of the instruction-selection passes on `Com jasminDialect` (`AndnSelect`,
`RorImmSelect`, `IselGeneralAndn`, `IselPipelineGeneral`) as rules of an e-graph rule set
`iselRules` over the definition table of the traversal:

* `andnRule`: `a &&& b` with `b` bound to `x ^^^ m` (or `m ^^^ x`) and `m` bound to all
  ones is `andn x a`, by `ArithIselSoundness.andn_eq_andnot`;
* `rorRule`: `hi ||| lo` with `hi` bound to `shrImm w n x` and `lo` to `shlImm w (w - n) x`
  (in either order), `0 < n < w`, is `rorImm w n x`, by `ArithIselSoundness.rorImm_eq_shiftOr`.

Both rules fire at the widths `32` and `64` only. In `iselRules` the native operations
`andn` and `rorImm` cost `0`, so extraction takes the native form over the idiom; no operation
is merged by value numbering, and the rules give no alternative at any other expression.
The constant-time certificate of the step, `iselCTStep`, is in `Haxc/ExtChainCT.lean`.

## Main results

* `andnAlts_sound`, `rorAlts_sound`: every alternative of a rule denotes the value of the
  expression it rewrites.
* `iselRules`, `iselStep_sound`: the rule set and the soundness of its e-graph step at every
  call environment, in the form of a pass on structured programs.
* `regArith_quiet_of_opVT`, `iselRules_indep`: register arithmetic is quiet, and the events
  of every alternative do not depend on the valuation, at leakage parameters with no
  variable-time operation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc

open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel jKind)

/-- Register arithmetic is quiet at leakage parameters of `jasminDialect` with no
    variable-time operation. -/
theorem regArith_quiet_of_opVT {Pj : JLeakParams} (hV : ∀ op, Pj.opVT op = none)
    (bop : JasminBinOp) (w : Nat) : (jLeakModel Pj).kind (.regArith bop w) = .quiet := by
  simp only [jLeakModel, jKind, hV]

end CatCrypt.Crypto.SecureCompilation.Haxc

namespace CatCrypt.Crypto.SecureCompilation.Haxc.IselStep

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.Optimizer.Rewrite.AegraphGeneric
open CatCrypt.Crypto.Optimizer.Rewrite.TraitRules (rulesIndep_of_forall)
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgPasses (aegraphStep)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel jKind)
open CatCrypt.Crypto.Optimizer.Rewrite.Aegraph (Defs constOf constOf_sound defOf defOf_sound
  binE_ctLeak)
open CatCrypt.Crypto.SecureCompilation.VIR.ComLevelCheck (opLeak)
open CatCrypt.Crypto.Optimizer.Rewrite.Egraph (opCost binE binE_denote)
open CatCrypt.Crypto.SecureCompilation.Dialects.ArithIselSoundness
  (andn_eq_andnot rorImm_eq_shiftOr)

/-- The widths at which the selection rules fire. -/
def iselWidth (w : Nat) : Bool := w == 32 || w == 64

section Andn

variable {Δ : Ctxt jasminDialect} {w : Nat}

/-- The variable `m` holds all ones, read from the definition table. -/
def isOnes (D : Defs) (m : Ctxt.Var Δ (.reg w)) : Bool :=
  match constOf D m with
  | some n => BitVec.ofNat w n == BitVec.allOnes w
  | none => false

theorem isOnes_sound {D : Defs} {V : Ctxt.Valuation Δ} (hD : DSound V D)
    {m : Ctxt.Var Δ (.reg w)} (h : isOnes D m = true) : m.lookup V = BitVec.allOnes w := by
  unfold isOnes at h
  split at h
  · grind [constOf_sound]
  · simp at h

/-- The variable whose complement `a` holds: `x` for `a` bound to `x ^^^ m` or `m ^^^ x`
    with `m` holding all ones. -/
def notOf (D : Defs) (a : Ctxt.Var Δ (.reg w)) : Option (Ctxt.Var Δ (.reg w)) :=
  match defOf D a with
  | some (.xor, x, m) => if isOnes D m then some x else if isOnes D x then some m else none
  | _ => none

theorem notOf_sound {D : Defs} {V : Ctxt.Valuation Δ} (hD : DSound V D)
    {a x : Ctxt.Var Δ (.reg w)} (h : notOf D a = some x) :
    a.lookup V = JasminBinOp.xor.apply (x.lookup V) (BitVec.allOnes w) := by
  unfold notOf at h
  split at h
  · rename_i x' m hdef
    rw [defOf_sound hD hdef]
    split at h
    · grind [isOnes_sound, JasminBinOp.apply]
    · split at h
      · grind [isOnes_sound, BitVec.xor_comm, JasminBinOp.apply]
      · simp at h
  · simp at h

end Andn

section Andn2

variable {Δ : Ctxt jasminDialect} {w : Nat}

/-- The alternatives of `a &&& b` with one operand the complement of a variable `x`:
    `andn x` of the other operand. Only at the widths of `iselWidth`. -/
def andnTerms (D : Defs) (a b : Ctxt.Var Δ (.reg w)) : List (Alt Δ (.reg w)) :=
  if iselWidth w then
    match notOf D b with
    | some x => [.one (binE .andn x a)]
    | none =>
      match notOf D a with
      | some x => [.one (binE .andn x b)]
      | none => []
  else []

theorem andnTerms_sound {D : Defs} {V : Ctxt.Valuation Δ} (hD : DSound V D)
    (a b : Ctxt.Var Δ (.reg w)) (alt : Alt Δ (.reg w)) (h : alt ∈ andnTerms D a b) :
    alt.denote V = JasminBinOp.and.apply (a.lookup V) (b.lookup V) := by
  unfold andnTerms at h
  split at h
  · split at h
    · rename_i x hx
      obtain rfl := List.mem_singleton.mp h
      have hb := notOf_sound hD hx
      change (binE .andn x a).denote V = _
      rw [binE_denote, hb]
      grind [andn_eq_andnot, JasminBinOp.apply, BitVec.xor_allOnes]
    · split at h
      · rename_i x hx
        obtain rfl := List.mem_singleton.mp h
        have ha := notOf_sound hD hx
        change (binE .andn x b).denote V = _
        rw [binE_denote, ha]
        grind [andn_eq_andnot, JasminBinOp.apply, BitVec.xor_allOnes, BitVec.and_comm]
      · cases h
  · cases h

/-- The alternatives of an `and` node: `andnTerms`; for every other expression, none. -/
def andnAlts (D : Defs) {s : JasminTy} (e : Expr jasminDialect Δ s) : List (Alt Δ s) :=
  match e with
  | ⟨.regArith .and w, hop, args⟩ =>
      let a : Ctxt.Var Δ (.reg w) := args.head
      let b : Ctxt.Var Δ (.reg w) := args.tail.head
      hop ▸ andnTerms D a b
  | _ => []

theorem andnAlts_sound {D : Defs} {s : JasminTy} (e : Expr jasminDialect Δ s)
    {V : Ctxt.Valuation Δ} (hD : DSound V D) :
    ∀ alt ∈ andnAlts D e, alt.denote V = e.denote V := by
  intro alt halt
  unfold andnAlts at halt
  split at halt
  · rename_i w' hop args
    subst hop
    match args, (rfl : args = args) with
    | .cons a (.cons b .nil), _ =>
      simp only [HVector.head, HVector.tail] at halt
      exact andnTerms_sound hD a b alt halt
  · cases halt

end Andn2

section Ror

variable {Δ : Ctxt jasminDialect} {w : Nat}

/-- The shift a variable of type `reg w` is bound to: `(true, n, x)` for `shrImm w n x`,
    `(false, n, x)` for `shlImm w n x`, with `n < w`. -/
def shOf (D : Defs) (a : Ctxt.Var Δ (.reg w)) : Option (Bool × Nat × Ctxt.Var Δ (.reg w)) :=
  match D[varLvl a]? with
  | some (.shrImm w' n, [l]) =>
      if w' = w ∧ n < w then (varOfLvl? Δ (.reg w) l).map fun x => (true, n, x) else none
  | some (.shlImm w' n, [l]) =>
      if w' = w ∧ n < w then (varOfLvl? Δ (.reg w) l).map fun x => (false, n, x) else none
  | _ => none

theorem shOf_sound {D : Defs} {V : Ctxt.Valuation Δ} (hD : DSound V D)
    {a x : Ctxt.Var Δ (.reg w)} {b : Bool} {n : Nat} (h : shOf D a = some (b, n, x)) :
    n < w ∧ a.lookup V =
      (if b then BitVec.ushiftRight (x.lookup V) n else BitVec.shiftLeft (x.lookup V) n) := by
  unfold shOf at h
  split at h
  · rename_i w' n' l hl
    split at h
    · rename_i hc
      obtain ⟨rfl, hn⟩ := hc
      cases hv : varOfLvl? Δ (.reg w') l with
      | none => simp [hv] at h
      | some b1 =>
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx, rfl, hnn⟩ := h
        subst hx hnn
        refine ⟨hn, ?_⟩
        obtain ⟨y, h1, h2⟩ := hD _ _ hl
        rw [getLvl_var] at h2
        have e1 := varOfLvl?_lookup hv V
        have h1' : evalKey V (.shrImm w' n') [l] =
            some ⟨.reg w', BitVec.ushiftRight (b1.lookup V) (shiftMask w' n')⟩ := by
          have hg : gatherArgs V [.reg w'] [l] = some (.cons (b1.lookup V) .nil) := by
            simp [gatherArgs, e1, castTo?_mk (d := jasminDialect)]
          unfold evalKey
          rw [show gatherArgs V (DialectSignature.sig (d := jasminDialect)
              (JasminOp.shrImm w' n')) [l] = some (.cons (b1.lookup V) .nil) from hg]
          rfl
        rw [h1'] at h1
        rw [← h1] at h2
        have h3 := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h2)).2
        simp [h3, shiftMask_of_lt hn]
    · cases h
  · rename_i w' n' l hl
    split at h
    · rename_i hc
      obtain ⟨rfl, hn⟩ := hc
      cases hv : varOfLvl? Δ (.reg w') l with
      | none => simp [hv] at h
      | some b1 =>
        simp only [hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hx, rfl, hnn⟩ := h
        subst hx hnn
        refine ⟨hn, ?_⟩
        obtain ⟨y, h1, h2⟩ := hD _ _ hl
        rw [getLvl_var] at h2
        have e1 := varOfLvl?_lookup hv V
        have h1' : evalKey V (.shlImm w' n') [l] =
            some ⟨.reg w', BitVec.shiftLeft (b1.lookup V) (shiftMask w' n')⟩ := by
          have hg : gatherArgs V [.reg w'] [l] = some (.cons (b1.lookup V) .nil) := by
            simp [gatherArgs, e1, castTo?_mk (d := jasminDialect)]
          unfold evalKey
          rw [show gatherArgs V (DialectSignature.sig (d := jasminDialect)
              (JasminOp.shlImm w' n')) [l] = some (.cons (b1.lookup V) .nil) from hg]
          rfl
        rw [h1'] at h1
        rw [← h1] at h2
        have h3 := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h2)).2
        simp [h3, shiftMask_of_lt hn]
    · cases h
  · cases h

/-- The rotate `rorImm w n x`. -/
def rorE (w n : Nat) (x : Ctxt.Var Δ (.reg w)) : Expr jasminDialect Δ (.reg w) :=
  { op := .rorImm w n, retTy_eq := rfl, args := .cons x .nil }

/-- The rotate of `x` by `n` for the pair `x >>> n`, `y <<< m` with `x = y`, `m = w - n`,
    `0 < n`. -/
def rorOf (n m : Nat) (x y : Ctxt.Var Δ (.reg w)) : List (Alt Δ (.reg w)) :=
  if varEq x y && m == w - n && decide (0 < n) then [.one (rorE w n x)] else []

/-- The alternatives of `a ||| b` with `a`, `b` the two shifts of a rotate, in either
    order. Only at the widths of `iselWidth`. -/
def rorTerms (D : Defs) (a b : Ctxt.Var Δ (.reg w)) : List (Alt Δ (.reg w)) :=
  if iselWidth w then
    match shOf D a, shOf D b with
    | some (true, n, x), some (false, m, y) => rorOf n m x y
    | some (false, m, y), some (true, n, x) => rorOf n m x y
    | _, _ => []
  else []

theorem rorOf_sound {V : Ctxt.Valuation Δ} {n m : Nat} {x y : Ctxt.Var Δ (.reg w)}
    (alt : Alt Δ (.reg w)) (h : alt ∈ rorOf n m x y) (hn : n < w) :
    alt.denote V =
      BitVec.ushiftRight (x.lookup V) n ||| BitVec.shiftLeft (y.lookup V) m := by
  unfold rorOf at h
  split at h
  · obtain rfl := List.mem_singleton.mp h
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hxy, hm⟩, -⟩ := hc
    rw [← varEq_sound _ _ hxy, hm]
    exact rorImm_eq_shiftOr w n hn _
  · simp at h

theorem rorTerms_sound {D : Defs} {V : Ctxt.Valuation Δ} (hD : DSound V D)
    (a b : Ctxt.Var Δ (.reg w)) (alt : Alt Δ (.reg w)) (h : alt ∈ rorTerms D a b) :
    alt.denote V = JasminBinOp.or.apply (a.lookup V) (b.lookup V) := by
  unfold rorTerms at h
  split at h
  · split at h
    · rename_i n x m y ha hb
      obtain ⟨hn, ha'⟩ := shOf_sound hD ha
      obtain ⟨-, hb'⟩ := shOf_sound hD hb
      simp only [↓reduceIte, Bool.false_eq_true] at ha' hb'
      rw [rorOf_sound alt h hn, ha', hb']
      rfl
    · rename_i m y n x ha hb
      obtain ⟨-, ha'⟩ := shOf_sound hD ha
      obtain ⟨hn, hb'⟩ := shOf_sound hD hb
      simp only [↓reduceIte, Bool.false_eq_true] at ha' hb'
      rw [rorOf_sound alt h hn, ha', hb', BitVec.or_comm]
      rfl
    · cases h
  · cases h

/-- The alternatives of an `or` node: `rorTerms`; for every other expression, none. -/
def rorAlts (D : Defs) {s : JasminTy} (e : Expr jasminDialect Δ s) : List (Alt Δ s) :=
  match e with
  | ⟨.regArith .or w, hop, args⟩ =>
      let a : Ctxt.Var Δ (.reg w) := args.head
      let b : Ctxt.Var Δ (.reg w) := args.tail.head
      hop ▸ rorTerms D a b
  | _ => []

theorem rorAlts_sound {D : Defs} {s : JasminTy} (e : Expr jasminDialect Δ s)
    {V : Ctxt.Valuation Δ} (hD : DSound V D) :
    ∀ alt ∈ rorAlts D e, alt.denote V = e.denote V := by
  intro alt halt
  unfold rorAlts at halt
  split at halt
  · rename_i w' hop args
    subst hop
    match args, (rfl : args = args) with
    | .cons a (.cons b .nil), _ =>
      simp only [HVector.head, HVector.tail] at halt
      exact rorTerms_sound hD a b alt halt
  · cases halt

end Ror

section Rules

/-- **The andn rule**: `a &&& ~~~x` is `andn x a` (`andnAlts`), sound by `andnAlts_sound`. -/
def andnRule : Rule jasminDialect where
  apply D _ _ e := andnAlts D e
  sound _ _ _ hD _ e := andnAlts_sound e hD

/-- **The rotate rule**: the shift-or pair of a rotate is `rorImm` (`rorAlts`), sound by
    `rorAlts_sound`. -/
def rorRule : Rule jasminDialect where
  apply D _ _ e := rorAlts D e
  sound _ _ _ hD _ e := rorAlts_sound e hD

/-- The cost of the selection step: the native `andn` and `rorImm` cost nothing, every
    other operation `opCost`. -/
def iselCost : JasminOp → Nat
  | .regArith .andn _ => 0
  | .rorImm _ _ => 0
  | op => opCost op

/-- **The instruction-selection rule set**: the rules `andnRule` and `rorRule` over the
    traits of `jasminTraits` with cost `iselCost` and no operation merged by value
    numbering, so extraction takes the native form wherever a rule fires. -/
def iselRules : RuleSet jasminDialect where
  toOpTraits := { jasminTraits with pure := fun _ => false, cost := iselCost }
  rules := [andnRule, rorRule]

end Rules

section Soundness

/-- **Soundness of the instruction-selection step**: the e-graph pass at `iselRules` keeps
    every successful run of its input at every call environment and fuel. -/
theorem iselStep_sound {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    {p q : NFProg jasminDialect Γ ts} (E : CallEnv jasminDialect) (fuel : Nat)
    {V : Ctxt.Valuation Γ} {v : Ctxt.Valuation (d := jasminDialect) ts}
    (hf : (aegraphStep iselRules Γ ts).run p = some q) (hd : p.denoteAt E fuel V = some v) :
    q.denoteAt E fuel V = some v := by
  obtain ⟨o', ho', rfl⟩ := (aegraphEnvCert E iselRules fuel Γ ts).sound hf rfl hd
  exact ho'

end Soundness

section Indep

variable {Pj : JLeakParams}

/-- Rotates are quiet at leakage parameters with no variable-time operation. -/
theorem rorImm_quiet_of_opVT (hV : ∀ op, Pj.opVT op = none) (w n : Nat) :
    (jLeakModel Pj).kind (.rorImm w n) = .quiet := by
  simp only [jLeakModel, jKind, hV]

variable {Δ : Ctxt jasminDialect}

/-- The alternatives of `andnAlts` bind one `andn`, which emits no event under a leakage model
    whose `regArith` operations are quiet. -/
theorem andnAlts_indep (hq : ∀ bop w, (jLeakModel Pj).kind (.regArith bop w) = .quiet)
    (D : Defs) {s : JasminTy} (e : Expr jasminDialect Δ s) :
    ∀ alt ∈ andnAlts D e, alt.Indep (jLeakModel Pj) := by
  intro alt halt
  unfold andnAlts at halt
  split at halt
  · rename_i w' hop args
    subst hop
    simp only [andnTerms] at halt
    split at halt
    · split at halt
      · obtain rfl := List.mem_singleton.mp halt
        exact fun V₁ V₂ => by rw [binE_ctLeak hq, binE_ctLeak hq]
      · split at halt
        · obtain rfl := List.mem_singleton.mp halt
          exact fun V₁ V₂ => by rw [binE_ctLeak hq, binE_ctLeak hq]
        · cases halt
    · cases halt
  · cases halt

/-- The alternatives of `rorAlts` bind one `rorImm`, which emits no event under a leakage model
    whose rotates are quiet. -/
theorem rorAlts_indep (hr : ∀ w n, (jLeakModel Pj).kind (.rorImm w n) = .quiet)
    (D : Defs) {s : JasminTy} (e : Expr jasminDialect Δ s) :
    ∀ alt ∈ rorAlts D e, alt.Indep (jLeakModel Pj) := by
  have hm : ∀ {w : Nat} (n m : Nat) (x y : Ctxt.Var Δ (.reg w)), ∀ alt ∈ rorOf n m x y,
      alt.Indep (jLeakModel Pj) := by
    intro w n m x y alt ha
    unfold rorOf at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact fun V₁ V₂ => by
        change opLeak (jLeakModel Pj) (JasminOp.rorImm w n) _ =
          opLeak (jLeakModel Pj) (JasminOp.rorImm w n) _
        unfold opLeak
        rw [hr]
    · cases ha
  intro alt halt
  unfold rorAlts at halt
  split at halt
  · rename_i w' hop args
    subst hop
    simp only [rorTerms] at halt
    split at halt
    · split at halt
      · exact hm _ _ _ _ alt halt
      · exact hm _ _ _ _ alt halt
      · cases halt
    · cases halt
  · cases halt

/-- Under leakage parameters with no variable-time operation, the events of every alternative
    of `iselRules` do not depend on the valuation. -/
theorem iselRules_indep (hV : ∀ op, Pj.opVT op = none) :
    RulesIndep (jLeakModel Pj) iselRules := by
  refine rulesIndep_of_forall fun r hr => ?_
  simp only [iselRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact fun D _ _ e alt ha => andnAlts_indep (regArith_quiet_of_opVT hV) D e alt ha
  · exact fun D _ _ e alt ha => rorAlts_indep (rorImm_quiet_of_opVT hV) D e alt ha

end Indep

end CatCrypt.Crypto.SecureCompilation.Haxc.IselStep
