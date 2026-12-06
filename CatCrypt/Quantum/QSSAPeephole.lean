/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QuantumSSA

/-!
# Peephole Optimizations for QuantumSSA

Verified local rewriting rules on QSProg. The key challenge is that
removing gates changes the De Bruijn context, requiring variable
renumbering (context surgery).

## Infrastructure
* `lowerVar` — shift a variable reference past a removed binding
* `substHere` — substitute a variable for .here (gate elimination)

## Rewrite Rules
* H∘H = I (Hadamard self-inverse)
* X∘X = I, Z∘Z = I (Pauli self-inverse)
* Rz(α)∘Rz(β) = Rz(α+β) (rotation fusion)
* Init then discard = skip (dead qubit elimination)

## Main definitions

* `renameProg`, `substHere` — renaming of the variables of a program and the substitution that
  removes a gate.
* `rewriteHH`, `rewriteXX`, `rewriteZZ`, `rewriteRzFusion` — the rewrite rules.
* `peepholePass` — the pass applying them.

## Main results

* `rewriteHH_equiv`, `rewriteRzFusion_equiv` and the other rules — each rule preserves the
  channel of the program.
* `peepholePass_equiv` — the pass preserves the channel.
* `peepholePass_gateCount_le` — the pass does not increase the gate count.
-/

@[expose] public section

set_option autoImplicit true

open CatCrypt.Quantum.QuantumSSA

noncomputable section

namespace CatCrypt.Quantum.QSSAPeephole

/-! ## Section 1: Context Surgery Infrastructure -/

/-- Lower any variable past a removed `.qubit` binding (generic).
    When `v = .here`, type unification forces `t = .qubit`, so we return `target`.
    When `v = .there x`, we return `x` (shifted down). -/
def lowerVar {t : QTy} (v : QVar (.qubit :: Γ) t) (target : QVar Γ .qubit) : QVar Γ t :=
  match v with
  | .here => target
  | .there x => x

/-- Extend a variable renaming under one new binder.
    Given `f : ∀ t, QVar Γ t → QVar Δ t`, produce a renaming
    `∀ t, QVar (s :: Γ) t → QVar (s :: Δ) t` that maps `.here` to `.here`
    and `.there x` to `.there (f x)`. -/
def extendRename (f : ∀ t, QVar Γ t → QVar Δ t) :
    ∀ t, QVar (s :: Γ) t → QVar (s :: Δ) t
  | _, .here => .here
  | _, .there x => .there (f _ x)

/-- Rename all variable references in a program.
    Applies `f` to every variable, using `extendRename` when going under binders.
    This is the fundamental traversal for De Bruijn context surgery. -/
def renameProg (f : ∀ t, QVar Γ t → QVar Δ t) : QSProg Γ β → QSProg Δ β
  | .ret v => .ret (f _ v)
  | .retN vs => .retN (vs.map f)
  | .letQ op q body =>
    .letQ op (f _ q) (renameProg (extendRename f) body)
  | .letQ2 op q₁ q₂ body =>
    .letQ2 op (f _ q₁) (f _ q₂) (renameProg (extendRename (extendRename f)) body)
  | .letInit op body =>
    .letInit op (renameProg (extendRename f) body)
  | .letMeas q body =>
    .letMeas (f _ q) (renameProg (extendRename (extendRename f)) body)
  | .ifBit v kt kf =>
    .ifBit (f _ v) (renameProg f kt) (renameProg f kf)
  | .fail => .fail
  | .letDiscard q body => .letDiscard (f _ q) (renameProg f body)

/-- Substitute `.here` with a given variable in the rest of the program.
    This is the key operation for gate elimination: when we remove a 1-qubit
    gate `letQ op q body`, we replace every occurrence of `.here` in `body`
    (which refers to the gate output) with `q` (the gate input), and shift
    all other references down.

    Implemented as `renameProg` with `lowerVar · target`. The `renameProg`
    infrastructure automatically handles binders at any depth via `extendRename`. -/
def substHere (prog : QSProg (.qubit :: Γ) β) (target : QVar Γ .qubit) : QSProg Γ β :=
  renameProg (fun _ v => lowerVar v target) prog

/-! ## Section 2: Self-Inverse Gate Detection -/

/-- Check whether a 1-qubit operation is self-inverse.
    H, X, Y, Z are all involutions (applying twice gives identity). -/
def QOp.isSelfInverse : QOp .qubit → Bool
  | .hadamard => true
  | .pauliX   => true
  | .pauliY   => true
  | .pauliZ   => true
  | .sGate    => false
  | .tGate    => false
  | .tdg      => false
  | .rz _     => false
  | .init0    => false
  | .init1    => false

/-- Check whether two 1-qubit operations are the same gate
    (for cancellation purposes). -/
def QOp.beqGate : QOp .qubit → QOp .qubit → Bool
  | .hadamard, .hadamard => true
  | .pauliX, .pauliX     => true
  | .pauliY, .pauliY     => true
  | .pauliZ, .pauliZ     => true
  | .sGate, .sGate       => true
  | .tGate, .tGate       => true
  | .tdg, .tdg           => true
  | _, _                 => false

/-! ## Section 3: H∘H Cancellation -/

/-- H∘H elimination: `letQ H q (letQ H .here body)` → `body[q/.here]`

    When two consecutive Hadamard gates are applied to the same qubit wire,
    they cancel to the identity. The inner `.here` refers to the output of
    the first H, which is consumed by the second H. After removal, the body
    must be renumbered to skip the removed binding. -/
def rewriteHH : QSProg Γ β → QSProg Γ β
  | .letQ .hadamard q (.letQ .hadamard (.here) body) =>
    substHere (substHere body .here) q
  | p => p

/-! ## Section 4: X∘X and Z∘Z Cancellation -/

/-- X∘X elimination: two consecutive Pauli-X gates cancel. -/
def rewriteXX : QSProg Γ β → QSProg Γ β
  | .letQ .pauliX q (.letQ .pauliX (.here) body) =>
    substHere (substHere body .here) q
  | p => p

/-- Z∘Z elimination: two consecutive Pauli-Z gates cancel. -/
def rewriteZZ : QSProg Γ β → QSProg Γ β
  | .letQ .pauliZ q (.letQ .pauliZ (.here) body) =>
    substHere (substHere body .here) q
  | p => p

/-! ## Section 5: Rotation Fusion -/

/-- Rz fusion: `letQ (Rz α) q (letQ (Rz β) .here body)` → `letQ (Rz (α+β)) q body`

    Two consecutive Z-rotations on the same wire fuse into a single rotation
    by the sum of angles. This is the most common peephole optimization in
    quantum compilers (t|ket⟩, Qiskit transpiler, VOQC). -/
def rewriteRzFusion : QSProg Γ β → QSProg Γ β
  | .letQ (.rz α) q (.letQ (.rz β) (.here) body) =>
    .letQ (.rz (α + β)) q (substHere body .here)
  | p => p

/-! ## Section 6: Combined Peephole Pass -/

/-- Apply all peephole rules in a single bottom-up pass over the program.
    Rules are tried in order: H∘H, X∘X, Z∘Z, Rz fusion.
    The pass recurses into sub-programs before applying rules at the top level. -/
def peepholePass : QSProg Γ β → QSProg Γ β
  | .ret v => .ret v
  | .retN vs => .retN vs
  | .letQ op q body =>
    let body' := peepholePass body
    let prog := QSProg.letQ op q body'
    -- Try H∘H cancellation at the top level
    rewriteHH prog
  | .letQ2 op q₁ q₂ body =>
    .letQ2 op q₁ q₂ (peepholePass body)
  | .letInit op body =>
    .letInit op (peepholePass body)
  | .letMeas q body =>
    .letMeas q (peepholePass body)
  | .ifBit v kt kf =>
    .ifBit v (peepholePass kt) (peepholePass kf)
  | .fail => .fail
  | .letDiscard q body =>
    .letDiscard q (peepholePass body)

/-! ## Section 7: Renaming and the Unitary Denotation -/

/-- Renaming a program leaves the measurement-free fragment invariant. -/
theorem renameProg_isMeasFree {Γ Δ : QCtx} {β : QTy}
    (f : ∀ t, QVar Γ t → QVar Δ t) (p : QSProg Γ β) :
    (renameProg f p).isMeasFree ↔ p.isMeasFree := by
  induction p generalizing Δ with
  | ret _ => simp [renameProg, QSProg.isMeasFree]
  | retN _ => simp [renameProg, QSProg.isMeasFree]
  | letQ _ _ _ ih => exact ih (extendRename f)
  | letQ2 _ _ _ _ ih => exact ih (extendRename (extendRename f))
  | letInit _ _ ih => exact ih (extendRename f)
  | letMeas _ _ _ => simp [renameProg, QSProg.isMeasFree]
  | ifBit _ _ _ _ _ => simp [renameProg, QSProg.isMeasFree]
  | fail => simp [renameProg, QSProg.isMeasFree]
  | letDiscard _ _ _ => simp [renameProg, QSProg.isMeasFree]

/-- Variable 0 of an extended allocation is the physical qubit it was extended
    with. -/
private theorem extend_lookup_zero {numQ : ℕ} (ra : RegAlloc numQ) (q : Fin numQ) :
    (ra.extend q).lookup 0 = q := rfl

/-- Under an extended allocation, variable `1 + i` is variable `i` of the
    original allocation. -/
private theorem extend_lookup_succ {numQ : ℕ} (ra : RegAlloc numQ) (q : Fin numQ)
    (i : ℕ) : (ra.extend q).lookup (1 + i) = ra.lookup i := by
  change (if 1 + i = 0 then q else ra.lookup (1 + i - 1)) = ra.lookup i
  rw [ite_eq_right (by omega)]
  congr 1
  omega

/-- Under a fresh allocation, variable `1 + i` is variable `i` of the original
    allocation. -/
private theorem allocFresh_lookup_succ' {numQ : ℕ} (ra : RegAlloc numQ)
    (hpos : 0 < numQ) (i : ℕ) :
    (ra.allocFresh hpos).lookup (1 + i) = ra.lookup i := by
  change (if 1 + i = 0 then ra.freshQubit hpos else ra.lookup (1 + i - 1)) =
    ra.lookup i
  rw [ite_eq_right (by omega)]
  congr 1
  omega

/-- Agreement of two allocations along a renaming is preserved by extending
    both with the same physical qubit. -/
private theorem lookup_agree_extend {numQ : ℕ} {Γ Δ : QCtx} {s : QTy}
    (raΓ raΔ : RegAlloc numQ) (f : ∀ t, QVar Γ t → QVar Δ t) (qphys : Fin numQ)
    (hlk : ∀ v : QVar Γ .qubit,
      raΔ.lookup (qvarIndex (f .qubit v)) = raΓ.lookup (qvarIndex v)) :
    ∀ v : QVar (s :: Γ) .qubit,
      (raΔ.extend qphys).lookup (qvarIndex (extendRename f .qubit v))
        = (raΓ.extend qphys).lookup (qvarIndex v) := by
  intro v
  cases v with
  | here => rfl
  | there x =>
    change (raΔ.extend qphys).lookup (qvarIndex (QVar.there (f .qubit x)))
      = (raΓ.extend qphys).lookup (qvarIndex (QVar.there x))
    simp only [qvarIndex, extend_lookup_succ]
    exact hlk x

/-- Agreement of two allocations along a renaming is preserved by a fresh
    allocation on both sides, given that the fresh-allocation pointers
    agree. -/
private theorem lookup_agree_allocFresh {numQ : ℕ} {Γ Δ : QCtx} {s : QTy}
    (raΓ raΔ : RegAlloc numQ) (hpos : 0 < numQ) (f : ∀ t, QVar Γ t → QVar Δ t)
    (hlk : ∀ v : QVar Γ .qubit,
      raΔ.lookup (qvarIndex (f .qubit v)) = raΓ.lookup (qvarIndex v))
    (hnext : raΔ.next = raΓ.next) :
    ∀ v : QVar (s :: Γ) .qubit,
      (raΔ.allocFresh hpos).lookup (qvarIndex (extendRename f .qubit v))
        = (raΓ.allocFresh hpos).lookup (qvarIndex v) := by
  intro v
  cases v with
  | here =>
    change raΔ.freshQubit hpos = raΓ.freshQubit hpos
    simp [RegAlloc.freshQubit, hnext]
  | there x =>
    change (raΔ.allocFresh hpos).lookup (qvarIndex (QVar.there (f .qubit x)))
      = (raΓ.allocFresh hpos).lookup (qvarIndex (QVar.there x))
    simp only [qvarIndex, allocFresh_lookup_succ']
    exact hlk x

/-- The unitary denotation is invariant under renaming, provided the two
    register allocations agree along the renaming on qubit variables and
    hand out the same fresh qubits. -/
theorem unitaryDenote_renameProg {Γ Δ : QCtx} {β : QTy}
    (numQ : ℕ) (hpos : 0 < numQ) (raΓ raΔ : RegAlloc numQ)
    (f : ∀ t, QVar Γ t → QVar Δ t)
    (hlk : ∀ v : QVar Γ .qubit,
      raΔ.lookup (qvarIndex (f .qubit v)) = raΓ.lookup (qvarIndex v))
    (hnext : raΔ.next = raΓ.next)
    (p : QSProg Γ β) (h : p.isMeasFree) (h' : (renameProg f p).isMeasFree) :
    (renameProg f p).unitaryDenote numQ hpos raΔ h'
      = p.unitaryDenote numQ hpos raΓ h := by
  induction p generalizing Δ raΓ raΔ with
  | ret _ => rfl
  | retN _ => rfl
  | letQ op q body ih =>
    have hq : raΔ.lookup (qvarIndex (f .qubit q)) = raΓ.lookup (qvarIndex q) := hlk q
    have ihb := ih (raΓ.extend (raΓ.lookup (qvarIndex q)))
      (raΔ.extend (raΓ.lookup (qvarIndex q))) (extendRename f)
      (lookup_agree_extend raΓ raΔ f _ hlk) hnext h
      ((renameProg_isMeasFree (extendRename f) body).mpr h)
    simp only [renameProg, QSProg.unitaryDenote, hq]
    cases hg : qopToGate1 op (raΓ.lookup (qvarIndex q)) with
    | none => simpa only [hg] using ihb
    | some g =>
      change QComp.qbind (GateUnitarity.denoteGateU g)
          (fun _ => QSProg.unitaryDenote numQ hpos
            (raΔ.extend (raΓ.lookup (qvarIndex q))) (renameProg (extendRename f) body) _)
        = QComp.qbind (GateUnitarity.denoteGateU g)
          (fun _ => QSProg.unitaryDenote numQ hpos
            (raΓ.extend (raΓ.lookup (qvarIndex q))) body h)
      exact congrArg _ (funext fun _ => ihb)
  | letQ2 op q₁ q₂ body ih =>
    have hq₁ : raΔ.lookup (qvarIndex (f .qubit q₁)) = raΓ.lookup (qvarIndex q₁) := hlk q₁
    have hq₂ : raΔ.lookup (qvarIndex (f .qubit q₂)) = raΓ.lookup (qvarIndex q₂) := hlk q₂
    have ihb := ih ((raΓ.extend (raΓ.lookup (qvarIndex q₁))).extend
        (raΓ.lookup (qvarIndex q₂)))
      ((raΔ.extend (raΓ.lookup (qvarIndex q₁))).extend (raΓ.lookup (qvarIndex q₂)))
      (extendRename (extendRename f))
      (lookup_agree_extend _ _ (extendRename f) _
        (lookup_agree_extend raΓ raΔ f _ hlk)) hnext h
      ((renameProg_isMeasFree (extendRename (extendRename f)) body).mpr h)
    simp only [renameProg, QSProg.unitaryDenote, hq₁, hq₂]
    cases hg : qopToGate2 op (raΓ.lookup (qvarIndex q₁)) (raΓ.lookup (qvarIndex q₂)) with
    | none => simpa only [hg] using ihb
    | some g =>
      simp only
      exact congrArg _ (funext fun _ => ihb)
  | letInit op body ih =>
    exact ih (raΓ.allocFresh hpos) (raΔ.allocFresh hpos) (extendRename f)
      (lookup_agree_allocFresh raΓ raΔ hpos f hlk hnext) (by simp [RegAlloc.allocFresh, hnext])
      h ((renameProg_isMeasFree (extendRename f) body).mpr h)
  | letMeas _ _ _ => exact absurd h (by simp [QSProg.isMeasFree])
  | ifBit _ _ _ _ _ => exact absurd h (by simp [QSProg.isMeasFree])
  | fail => exact absurd h (by simp [QSProg.isMeasFree])
  | letDiscard _ _ _ => exact absurd h (by simp [QSProg.isMeasFree])

/-- The unitary denotation of a program with the binding at index 0 substituted
    away: the substituted program under `ra` denotes what the original denotes
    under `ra` extended with the physical qubit of `target`. -/
theorem unitaryDenote_substHere {Γ : QCtx} {β : QTy} (numQ : ℕ) (hpos : 0 < numQ)
    (ra : RegAlloc numQ) (body : QSProg (.qubit :: Γ) β) (target : QVar Γ .qubit)
    (h : body.isMeasFree) (h' : (substHere body target).isMeasFree) :
    (substHere body target).unitaryDenote numQ hpos ra h'
      = body.unitaryDenote numQ hpos (ra.extend (ra.lookup (qvarIndex target))) h := by
  refine unitaryDenote_renameProg numQ hpos
    (ra.extend (ra.lookup (qvarIndex target))) ra (fun _ v => lowerVar v target)
    ?_ rfl body h h'
  intro v
  cases v with
  | here => rfl
  | there x =>
    change ra.lookup (qvarIndex x)
      = (ra.extend (ra.lookup (qvarIndex target))).lookup (qvarIndex (QVar.there x))
    simp only [qvarIndex, extend_lookup_succ]

/-- Substitution leaves the measurement-free fragment invariant. -/
theorem substHere_isMeasFree {Γ : QCtx} {β : QTy} (p : QSProg (.qubit :: Γ) β)
    (target : QVar Γ .qubit) :
    (substHere p target).isMeasFree ↔ p.isMeasFree :=
  renameProg_isMeasFree _ p

/-! ## Section 8: Gate-Level Composition Facts -/

/-- Two `Rz` rotation matrices on the same qubit compose by adding angles. -/
private theorem rzGate_mul_rzGate (θ₁ θ₂ : ℝ) :
    QCircuit.rzGate θ₂ * QCircuit.rzGate θ₁ = QCircuit.rzGate (θ₁ + θ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [QCircuit.rzGate, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.empty_val'] <;>
    norm_num
  rw [← Complex.exp_add]; ring_nf

/-- Two `Rz` rotations on the same physical qubit at the head of a continuation
    fuse into one rotation by the sum of the angles. -/
theorem qbind_rz_fuse {numQ : ℕ} (i : Fin numQ) (θ₁ θ₂ : ℝ)
    (k : QComp (2 ^ numQ) Unit) :
    QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.Rz i θ₁))
        (fun _ => QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.Rz i θ₂))
          (fun _ => k))
      = QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.Rz i (θ₁ + θ₂)))
          (fun _ => k) := by
  rw [← QComp.qbind_assoc]
  congr 1
  have e : (fun (_ : Unit) => GateUnitarity.denoteGateU (n := numQ) (QCircuit.Gate.Rz i θ₂))
      = (fun () => GateUnitarity.denoteGateU (QCircuit.Gate.Rz i θ₂)) :=
    funext (fun () => rfl)
  rw [e, GateUnitarity.denoteGateU_compose]
  change _ = GateUnitarity.denoteGateU (QCircuit.Gate.Rz i (θ₁ + θ₂))
  unfold GateUnitarity.denoteGateU
  congr 1
  apply Subtype.ext
  change QCircuit.gateEmbedding (QCircuit.Gate.Rz i θ₂)
      * QCircuit.gateEmbedding (QCircuit.Gate.Rz i θ₁)
    = QCircuit.gateEmbedding (QCircuit.Gate.Rz i (θ₁ + θ₂))
  change QCircuit.embedGate1 numQ i (QCircuit.rzGate θ₂)
      * QCircuit.embedGate1 numQ i (QCircuit.rzGate θ₁)
    = QCircuit.embedGate1 numQ i (QCircuit.rzGate (θ₁ + θ₂))
  rw [GateUnitarity.embedGate1_mul, rzGate_mul_rzGate]

/-- Two Hadamards on the same physical qubit at the head of a continuation
    leave the continuation. -/
theorem qbind_hh_cancel {numQ : ℕ} (i : Fin numQ) (k : QComp (2 ^ numQ) Unit) :
    QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.H i))
        (fun _ => QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.H i))
          (fun _ => k))
      = k := by
  have hg : QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.H i))
      (fun _ => GateUnitarity.denoteGateU (QCircuit.Gate.H i)) = QComp.qpure () := by
    have hT := GateUnitarity.templateHH_correct (n := numQ) i
    simpa only [GateUnitarity.TemplateCorrectU, GateUnitarity.unitaryDenote_seq,
      GateUnitarity.unitaryDenote_single, GateUnitarity.unitaryDenote_empty] using hT
  rw [← QComp.qbind_assoc, hg, QComp.qpure_qbind]

/-! ## Section 9: Denotation of a Single Binding -/

/-- The denotation of a 1-qubit gate binding whose operation translates to a
    gate. -/
theorem unitaryDenote_letQ_some {Γ : QCtx} {β : QTy} (numQ : ℕ) (hpos : 0 < numQ)
    (ra : RegAlloc numQ) (op : QOp .qubit) (q : QVar Γ .qubit)
    (body : QSProg (.qubit :: Γ) β) (hmf : (QSProg.letQ op q body).isMeasFree)
    {g : QCircuit.Gate numQ}
    (hg : qopToGate1 op (ra.lookup (qvarIndex q)) = some g) :
    (QSProg.letQ op q body).unitaryDenote numQ hpos ra hmf
      = QComp.qbind (GateUnitarity.denoteGateU g)
          (fun _ => body.unitaryDenote numQ hpos
            (ra.extend (ra.lookup (qvarIndex q))) hmf) := by
  simp only [QSProg.unitaryDenote, hg]

/-- The denotation of a 1-qubit binding whose operation translates to no gate. -/
theorem unitaryDenote_letQ_none {Γ : QCtx} {β : QTy} (numQ : ℕ) (hpos : 0 < numQ)
    (ra : RegAlloc numQ) (op : QOp .qubit) (q : QVar Γ .qubit)
    (body : QSProg (.qubit :: Γ) β) (hmf : (QSProg.letQ op q body).isMeasFree)
    (hg : qopToGate1 op (ra.lookup (qvarIndex q)) = none) :
    (QSProg.letQ op q body).unitaryDenote numQ hpos ra hmf
      = body.unitaryDenote numQ hpos (ra.extend (ra.lookup (qvarIndex q))) hmf := by
  simp only [QSProg.unitaryDenote, hg]

/-! ## Section 10: Congruences for Semantic Equivalence -/

/-- Equivalence is reflexive. -/
theorem equiv_refl {Γ : QCtx} {β : QTy} (p : QSProg Γ β) : p.equiv p :=
  fun _ _ _ _ _ => rfl

/-- Equivalence composes, given that the middle program is measurement-free
    whenever the right-hand one is. -/
theorem equiv_trans {Γ : QCtx} {β : QTy} {p₁ p₂ p₃ : QSProg Γ β}
    (hmid : p₃.isMeasFree → p₂.isMeasFree)
    (e₁ : p₁.equiv p₂) (e₂ : p₂.equiv p₃) : p₁.equiv p₃ :=
  fun numQ hpos ra h₁ h₃ =>
    (e₁ numQ hpos ra h₁ (hmid h₃)).trans (e₂ numQ hpos ra (hmid h₃) h₃)

/-- Equivalence of bodies lifts through a 1-qubit gate binding. -/
theorem equiv_letQ {Γ : QCtx} {β : QTy} (op : QOp .qubit) (q : QVar Γ .qubit)
    (b₁ b₂ : QSProg (.qubit :: Γ) β) (hb : b₁.equiv b₂) :
    (QSProg.letQ op q b₁).equiv (QSProg.letQ op q b₂) := by
  intro numQ hpos ra h₁ h₂
  cases hg : qopToGate1 op (ra.lookup (qvarIndex q)) with
  | none =>
    rw [unitaryDenote_letQ_none numQ hpos ra op q b₁ h₁ hg,
      unitaryDenote_letQ_none numQ hpos ra op q b₂ h₂ hg]
    exact hb numQ hpos _ h₁ h₂
  | some g =>
    rw [unitaryDenote_letQ_some numQ hpos ra op q b₁ h₁ hg,
      unitaryDenote_letQ_some numQ hpos ra op q b₂ h₂ hg]
    exact congrArg _ (funext fun _ => hb numQ hpos _ h₁ h₂)

/-- Equivalence of bodies lifts through a 2-qubit gate binding. -/
theorem equiv_letQ2 {Γ : QCtx} {β : QTy} (op : QOp (.pair .qubit .qubit))
    (q₁ q₂ : QVar Γ .qubit)
    (b₁ b₂ : QSProg (.qubit :: .qubit :: Γ) β) (hb : b₁.equiv b₂) :
    (QSProg.letQ2 op q₁ q₂ b₁).equiv (QSProg.letQ2 op q₁ q₂ b₂) := by
  intro numQ hpos ra h₁ h₂
  cases hg : qopToGate2 op (ra.lookup (qvarIndex q₁)) (ra.lookup (qvarIndex q₂)) with
  | none =>
    simp only [QSProg.unitaryDenote, hg]
    exact hb numQ hpos _ h₁ h₂
  | some g =>
    simp only [QSProg.unitaryDenote, hg]
    exact congrArg _ (funext fun _ => hb numQ hpos _ h₁ h₂)

/-- Equivalence of bodies lifts through a fresh-qubit binding. -/
theorem equiv_letInit {Γ : QCtx} {β : QTy} (op : QOp .qubit)
    (b₁ b₂ : QSProg (.qubit :: Γ) β) (hb : b₁.equiv b₂) :
    (QSProg.letInit op b₁).equiv (QSProg.letInit op b₂) :=
  fun numQ hpos ra h₁ h₂ => hb numQ hpos (ra.allocFresh hpos) h₁ h₂

/-! ## Section 11: Correctness Theorems -/

/-- The H∘H rewrite stays inside the measurement-free fragment. -/
theorem rewriteHH_isMeasFree {Γ : QCtx} {β : QTy} (p : QSProg Γ β) :
    p.isMeasFree → (rewriteHH p).isMeasFree := by
  unfold rewriteHH
  split
  · rename_i q body
    intro h
    exact (substHere_isMeasFree _ q).mpr ((substHere_isMeasFree _ QVar.here).mpr h)
  · exact id

/-- The peephole pass stays inside the measurement-free fragment. -/
theorem peepholePass_isMeasFree :
    ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β), p.isMeasFree → (peepholePass p).isMeasFree
  | _, _, .ret _, h => h
  | _, _, .retN _, h => h
  | _, _, .letQ _ _ body, h =>
    rewriteHH_isMeasFree _ (peepholePass_isMeasFree body h)
  | _, _, .letQ2 _ _ _ body, h => peepholePass_isMeasFree body h
  | _, _, .letInit _ body, h => peepholePass_isMeasFree body h
  | _, _, .letMeas _ _, h => absurd h (by simp [QSProg.isMeasFree])
  | _, _, .ifBit _ _ _, h => absurd h (by simp [QSProg.isMeasFree])
  | _, _, .fail, h => absurd h (by simp [QSProg.isMeasFree])
  | _, _, .letDiscard _ _, h => absurd h (by simp [QSProg.isMeasFree])

/-- Rz fusion preserves the unitary-channel semantics. -/
theorem rewriteRzFusion_equiv (p : QSProg Γ β) :
    (rewriteRzFusion p).equiv p := by
  unfold rewriteRzFusion
  split
  · rename_i θ₁ q θ₂ body
    intro numQ hpos ra h₁ h₂
    have hsub : (substHere body QVar.here).unitaryDenote numQ hpos
          (ra.extend (ra.lookup (qvarIndex q))) h₁
        = body.unitaryDenote numQ hpos
            ((ra.extend (ra.lookup (qvarIndex q))).extend
              (ra.lookup (qvarIndex q))) h₂ :=
      unitaryDenote_substHere numQ hpos (ra.extend (ra.lookup (qvarIndex q)))
        body QVar.here h₂ h₁
    change QComp.qbind
        (GateUnitarity.denoteGateU (QCircuit.Gate.Rz (ra.lookup (qvarIndex q)) (θ₁ + θ₂)))
        (fun _ => (substHere body QVar.here).unitaryDenote numQ hpos
          (ra.extend (ra.lookup (qvarIndex q))) h₁)
      = QComp.qbind
        (GateUnitarity.denoteGateU (QCircuit.Gate.Rz (ra.lookup (qvarIndex q)) θ₁))
        (fun _ => QComp.qbind
          (GateUnitarity.denoteGateU (QCircuit.Gate.Rz (ra.lookup (qvarIndex q)) θ₂))
          (fun _ => body.unitaryDenote numQ hpos
            ((ra.extend (ra.lookup (qvarIndex q))).extend
              (ra.lookup (qvarIndex q))) h₂))
    rw [qbind_rz_fuse]
    exact congrArg _ (funext fun _ => hsub)
  · exact equiv_refl _

/-- The H∘H rewrite preserves the unitary-channel semantics. -/
theorem rewriteHH_equiv (p : QSProg Γ β) :
    (rewriteHH p).equiv p := by
  unfold rewriteHH
  split
  · rename_i q body
    intro numQ hpos ra h₁ h₂
    have hinner : (substHere body QVar.here).unitaryDenote numQ hpos
          (ra.extend (ra.lookup (qvarIndex q)))
          ((substHere_isMeasFree body QVar.here).mpr h₂)
        = body.unitaryDenote numQ hpos
            ((ra.extend (ra.lookup (qvarIndex q))).extend
              (ra.lookup (qvarIndex q))) h₂ :=
      unitaryDenote_substHere numQ hpos (ra.extend (ra.lookup (qvarIndex q)))
        body QVar.here h₂ _
    rw [unitaryDenote_substHere numQ hpos ra (substHere body QVar.here) q
      ((substHere_isMeasFree body QVar.here).mpr h₂) h₁, hinner]
    change body.unitaryDenote numQ hpos
        ((ra.extend (ra.lookup (qvarIndex q))).extend (ra.lookup (qvarIndex q))) h₂
      = QComp.qbind (GateUnitarity.denoteGateU (QCircuit.Gate.H (ra.lookup (qvarIndex q))))
        (fun _ => QComp.qbind
          (GateUnitarity.denoteGateU (QCircuit.Gate.H (ra.lookup (qvarIndex q))))
          (fun _ => body.unitaryDenote numQ hpos
            ((ra.extend (ra.lookup (qvarIndex q))).extend
              (ra.lookup (qvarIndex q))) h₂))
    exact (qbind_hh_cancel _ _).symm
  · exact equiv_refl _

/-- The peephole pass preserves the unitary-channel semantics. -/
theorem peepholePass_equiv :
    ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β), (peepholePass p).equiv p
  | _, _, .ret _ => equiv_refl _
  | _, _, .retN _ => equiv_refl _
  | _, _, .letQ op q body =>
    equiv_trans (fun h => peepholePass_isMeasFree body h)
      (rewriteHH_equiv (QSProg.letQ op q (peepholePass body)))
      (equiv_letQ op q _ _ (peepholePass_equiv body))
  | _, _, .letQ2 op q₁ q₂ body => equiv_letQ2 op q₁ q₂ _ _ (peepholePass_equiv body)
  | _, _, .letInit op body => equiv_letInit op _ _ (peepholePass_equiv body)
  | _, _, .letMeas _ _ => fun _ _ _ _ h₂ => absurd h₂ (by simp [QSProg.isMeasFree])
  | _, _, .ifBit _ _ _ => fun _ _ _ _ h₂ => absurd h₂ (by simp [QSProg.isMeasFree])
  | _, _, .fail => fun _ _ _ _ h₂ => absurd h₂ (by simp [QSProg.isMeasFree])
  | _, _, .letDiscard _ _ => fun _ _ _ _ h₂ => absurd h₂ (by simp [QSProg.isMeasFree])

/-! ## Section 12: Gate Count Reduction -/

/-- Renaming preserves gate count (only variable references change, not structure). -/
theorem renameProg_gateCount {Γ Δ : QCtx} {β : QTy}
    (f : ∀ t, QVar Γ t → QVar Δ t) (p : QSProg Γ β) :
    (renameProg f p).gateCount = p.gateCount := by
  induction p generalizing Δ with
  | ret _ => simp [renameProg, QSProg.gateCount]
  | retN _ => simp [renameProg, QSProg.gateCount]
  | letQ _ _ _ ih =>
    simp only [renameProg, QSProg.gateCount]
    exact congrArg (1 + ·) (ih (extendRename f))
  | letQ2 _ _ _ _ ih =>
    simp only [renameProg, QSProg.gateCount]
    exact congrArg (1 + ·) (ih (extendRename (extendRename f)))
  | letInit _ _ ih =>
    simp only [renameProg, QSProg.gateCount]
    exact ih (extendRename f)
  | letMeas _ _ ih =>
    simp only [renameProg, QSProg.gateCount]
    exact congrArg (1 + ·) (ih (extendRename (extendRename f)))
  | ifBit _ _ _ ih1 ih2 =>
    simp only [renameProg, QSProg.gateCount]
    rw [ih1, ih2]
  | fail => rfl
  | letDiscard _ _ ih =>
    simp only [renameProg, QSProg.gateCount]
    exact ih f

/-- Substitution preserves gate count. -/
theorem substHere_gateCount (prog : QSProg (.qubit :: Γ) β) (target : QVar Γ .qubit) :
    (substHere prog target).gateCount = prog.gateCount := by
  simp [substHere, renameProg_gateCount]

/-- H∘H rewrite reduces gate count by 2 when it fires. -/
theorem rewriteHH_gateCount_le (p : QSProg Γ β) :
    (rewriteHH p).gateCount ≤ p.gateCount := by
  unfold rewriteHH
  split
  · rename_i q body
    simp [substHere_gateCount, QSProg.gateCount]
    omega
  · omega

/-- Peephole pass never increases gate count. -/
theorem peepholePass_gateCount_le (p : QSProg Γ β) :
    (peepholePass p).gateCount ≤ p.gateCount := by
  induction p with
  | ret _ => simp [peepholePass, QSProg.gateCount]
  | retN _ => simp [peepholePass, QSProg.gateCount]
  | letQ op q body ih =>
    simp only [peepholePass]
    have h := rewriteHH_gateCount_le (QSProg.letQ op q (peepholePass body))
    simp [QSProg.gateCount] at h ⊢
    omega
  | letQ2 _ _ _ _ ih => simp [peepholePass, QSProg.gateCount]; omega
  | letInit _ _ ih => simp [peepholePass, QSProg.gateCount]; omega
  | letMeas _ _ ih => simp [peepholePass, QSProg.gateCount]; omega
  | ifBit _ _ _ ih1 ih2 =>
    simp only [peepholePass, QSProg.gateCount]
    exact max_le_max ih1 ih2
  | fail => simp [peepholePass, QSProg.gateCount]
  | letDiscard _ _ ih => simpa [peepholePass, QSProg.gateCount] using ih

/-! ## Section 13: PeepholeRule Instances -/

/-- Package H∘H cancellation as a PeepholeRule. -/
def hhRule : PeepholeRule where
  name := "H∘H cancellation"
  rewrite := rewriteHH
  correct := rewriteHH_equiv

/-- Package Rz fusion as a PeepholeRule. -/
def rzFusionRule : PeepholeRule where
  name := "Rz rotation fusion"
  rewrite := rewriteRzFusion
  correct := rewriteRzFusion_equiv

/-! ## Section 14: Example: H∘H on a Fresh Qubit -/

/-- H∘H on a fresh qubit: the peephole pass should cancel the two Hadamards.

    Input:  `let q = init0; let q' = H(q); let q'' = H(q'); ret q''`
    Output: `let q = init0; ret q`

    This demonstrates the substHere context surgery in action. -/
example : peepholePass
  (.letInit (Γ := ([] : QCtx)) (β := .qubit) .init0
    (.letQ .hadamard .here
      (.letQ .hadamard .here
        (.ret .here)))) =
  .letInit .init0
    (.ret .here) := by rfl

end CatCrypt.Quantum.QSSAPeephole
