/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.WinReplace
public import CatCrypt.Quantum.Synthesis.GateBall
public import CatCrypt.Quantum.QRegister

/-!
# A ball checker for windows on a few wires

`checkLocal k gs rs φ` bounds `‖listMatrix rs - e^{iφ} • listMatrix gs‖` for two gate lists on
`n` qubits that together act on at most `k` wires. It collects the wires of both lists as a
typed register `r : Reg n w` (`regOf`), relabels both lists onto the `w` register qubits
(`pullList`), encloses their `2^w × 2^w` matrices in ball arithmetic (`listBW`) and returns
the bound `bnorm` of the enclosure of the difference. The relabelled lists placed back on the
register are the input lists, the matrix of a placed list is the lift of its matrix
(`Reg.listMatrix_place`), and the lift is a unital star-algebra homomorphism (`Reg.liftHom`),
so it does not increase the `ℓ²` operator norm (`Reg.norm_lift_le`). The checker is therefore
sound (`checkSound_checkLocal`), and `WinReplace.winStage (checkLocal k)` keeps the stage
bound (`stageBound_winStage_checkLocal`).

## Main definitions

* `Reg.liftHom` — `Reg.lift` as a unital star-algebra homomorphism.
* `embed1B`, `embed2B`, `gateBW`, `listBW` — enclosures of gates and gate lists on `w`
  qubits.
* `pullGate`, `pullList` — gates on `n` qubits relabelled onto the qubits of a register.
* `checkW`, `checkReg`, `checkLocal` — the checkers.

## Main statements

* `Reg.norm_lift_le` — lifting is contractive in the `ℓ²` operator norm.
* `memM_listB` — soundness of the enclosure of a gate list.
* `norm_sub_le_checkReg`, `checkSound_checkLocal` — soundness of the checkers.
* `stageBound_winStage_checkLocal` — the window pass at `checkLocal` keeps the stage bound.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator
open Complex
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons mapGate)
open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.Optimization.MixedCommute
open CatCrypt.Quantum.Optimization.CommutationRules (targetQubits)
open CatCrypt.Quantum.Synthesis.ZYZPass (oneQ?)
open CatCrypt.Quantum.QRegister

namespace CatCrypt.Quantum.QRegister.Reg

variable {n w : ℕ} (r : Reg n w)

/-- Lifting is additive. -/
theorem lift_add (M N : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    r.lift (M + N) = r.lift M + r.lift N := by
  ext x y
  simp only [lift_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- Lifting commutes with scalars. -/
theorem lift_smul (c : ℂ) (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    r.lift (c • M) = c • r.lift M := by
  ext x y
  simp only [lift_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- The lift of the zero matrix is zero. -/
theorem lift_zero : r.lift 0 = 0 := by
  ext x y
  simp [lift_apply]

/-- Lifting commutes with the conjugate transpose. -/
theorem lift_conjTranspose (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    r.lift Mᴴ = (r.lift M)ᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, lift_apply]
  by_cases h : ∀ c : r.Rest, gbit n c.1 x.val = gbit n c.1 y.val
  · rw [ite_eq_left h, ite_eq_left fun c => (h c).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun c => (h' c).symm, star_zero]

/-- `Reg.lift r` as a unital star-algebra homomorphism. -/
noncomputable def liftHom :
    Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ →⋆ₐ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toFun := r.lift
  map_one' := r.lift_one
  map_mul' M N := (r.lift_mul M N).symm
  map_zero' := r.lift_zero
  map_add' := r.lift_add
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [r.lift_smul, r.lift_one]
  map_star' M := by
    simp only [Matrix.star_eq_conjTranspose]
    exact r.lift_conjTranspose M

/-- **Lifting is contractive** in the `ℓ²` operator norm. -/
theorem norm_lift_le (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) : ‖r.lift M‖ ≤ ‖M‖ :=
  NonUnitalStarAlgHom.norm_apply_le r.liftHom M

/-- Lifting commutes with `A - c • B`. -/
theorem lift_sub_smul (c : ℂ) (A B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    r.lift (A - c • B) = r.lift A - c • r.lift B :=
  (map_sub r.liftHom A (c • B)).trans (congrArg _ (map_smul r.liftHom c B))

end CatCrypt.Quantum.QRegister.Reg

namespace CatCrypt.Quantum.Synthesis.IntervalArith

open CBall BMat

variable {n w : ℕ}

/-! ## Enclosures on `w` qubits -/

/-- The matrix of balls of `embedGate1 w q A`, for a matrix of balls `A`. -/
def embed1B (q : Fin w) (A : BMat 2) : BMat (2 ^ w) :=
  ofFn fun x y => if ∀ k : Fin w, k ≠ q → gbit w k x.val = gbit w k y.val
    then A.get (gbit w q x.val) (gbit w q y.val) else CBall.zero

/-- The ball embedding encloses `embedGate1`. -/
theorem memM_embed1B (q : Fin w) {A : Matrix (Fin 2) (Fin 2) ℂ} {A' : BMat 2}
    (h : MemM A A') : MemM (embedGate1 w q A) (embed1B q A') := by
  intro x y
  by_cases hm : Match w q x.val y.val
  · have hm' := (match_iff_gbit q x y).mp hm
    rw [embed1B, get_ofFn, embedGate1_apply, ite_eq_left hm, ite_eq_left hm']
    exact h _ _
  · have hm' : ¬ ∀ k, k ≠ q → gbit w k x.val = gbit w k y.val :=
      fun h' => hm ((match_iff_gbit q x y).mpr h')
    simp [embed1B, embedGate1_apply, hm, hm', mem_zero]

/-- The matrix of balls of `embedGate2 w i j A hij`, for a matrix of balls `A`. -/
def embed2B (i j : Fin w) (A : BMat 4) : BMat (2 ^ w) :=
  ofFn fun x y => if ∀ k : Fin w, k ≠ i → k ≠ j → gbit w k x.val = gbit w k y.val
    then A.get (idx4 w i j x.val) (idx4 w i j y.val) else CBall.zero

/-- The ball embedding encloses `embedGate2`. -/
theorem memM_embed2B {i j : Fin w} (hij : i ≠ j) {A : Matrix (Fin 4) (Fin 4) ℂ} {A' : BMat 4}
    (h : MemM A A') : MemM (embedGate2 w i j A hij) (embed2B i j A') := by
  intro x y
  by_cases hm : Match2 w i j x.val y.val
  · have hm' := (match2_iff_gbit i j x y).mp hm
    rw [embed2B, get_ofFn, embedGate2_apply hij, ite_eq_left hm, ite_eq_left hm']
    exact h _ _
  · have hm' : ¬ ∀ k, k ≠ i → k ≠ j → gbit w k x.val = gbit w k y.val :=
      fun h' => hm ((match2_iff_gbit i j x y).mpr h')
    simp [embed2B, embedGate2_apply hij, hm, hm', mem_zero]

/-- The matrix of balls of the matrix of a gate on `w` qubits, the balls of `e^{iθ}` read from
`e`; `none` for a real-valued `Rz`. -/
def gateBW (e : PiLin → CBall) : Gate w → Option (BMat (2 ^ w))
  | .CNOT a b => some (if a = b then BMat.one else embed2B a b cnotB)
  | .CZ a b => some (if a = b then BMat.one else embed2B a b czB)
  | g => do
    let q ← oneQ? g
    let A ← gate1BW e g
    pure (embed1B q A)

/-- Soundness of the gate enclosure. -/
theorem memM_gateB {g : Gate w} {B : BMat (2 ^ w)} (h : gateBW expIBall g = some B) :
    MemM (gateEmbedding g) B := by
  cases g with
  | CNOT a b =>
    obtain rfl := Option.some.inj h
    by_cases hab : a = b
    · simp [gateEmbedding, hab, memM_one]
    · simp [gateEmbedding, hab, memM_embed2B hab memM_cnotB]
  | CZ a b =>
    obtain rfl := Option.some.inj h
    by_cases hab : a = b
    · simp [gateEmbedding, hab, memM_one]
    · simp [gateEmbedding, hab, memM_embed2B hab memM_czB]
  | _ =>
    simp only [gateBW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨q, hq, A, hA, rfl⟩ := h
    simpa [gateEmbedding_eq_embedGate1_mat1 hq] using memM_embed1B q (memM_gate1B hA)

/-- The matrix of balls of the matrix of a gate list on `w` qubits, the balls of `e^{iθ}` read
from `e`; `none` when a gate has no enclosure. -/
def listBW (e : PiLin → CBall) : List (Gate w) → Option (BMat (2 ^ w))
  | [] => some BMat.one
  | g :: l => do
    let B ← listBW e l
    let G ← gateBW e g
    pure (BMat.mul B G)

/-- Soundness of the enclosure of a gate list. -/
theorem memM_listB :
    ∀ {l : List (Gate w)} {B : BMat (2 ^ w)}, listBW expIBall l = some B →
      MemM (listMatrix l) B
  | [], B, h => by
    simp only [listBW, Option.some.injEq] at h
    simpa [← h, listMatrix_nil] using memM_one
  | g :: l, B, h => by
    simp only [listBW, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨B', hB', G, hG, rfl⟩ := h
    simpa [listMatrix_cons] using memM_mul (memM_listB hB') (memM_gateB hG)

/-- The distance checker on `w` qubits: the bound `bnorm` of the enclosure of
`listMatrix rs - e^{iφ} listMatrix gs`; `none` when a gate has no enclosure. -/
def checkW (gs rs : List (Gate w)) (φ : PiLin) : Option ℚ :=
  let c := ExpCache.ofAngles (φ :: anglesOf (gs ++ rs))
  do
  let G ← listBW c.lookup gs
  let R ← listBW c.lookup rs
  pure (bnorm (BMat.sub R (BMat.smul (c.lookup φ) G)))

/-- Soundness of the checker on `w` qubits. -/
theorem norm_sub_le_checkW {gs rs : List (Gate w)} {φ : PiLin} {ε : ℚ}
    (h : checkW gs rs φ = some ε) :
    ‖listMatrix rs - exp (I * (PiLin.toReal φ : ℂ)) • listMatrix gs‖ ≤ (ε : ℝ) := by
  simp only [checkW, ExpCache.lookup_eq_expIBall, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨G, hG, R, hR, rfl⟩ := h
  exact norm_le_bnorm (memM_sub (memM_listB hR) (memM_smul (mem_expIBall φ) (memM_listB hG)))

/-! ## Relabelling onto a register -/

/-- The position of the qubit `a` among the qubits `q`; `none` when `a` is not among them. -/
def pullQ (q : Fin w → Fin n) (a : Fin n) : Option (Fin w) :=
  (List.finRange w).find? fun i => q i = a

/-- The position found by `pullQ` carries the qubit. -/
theorem pullQ_spec {q : Fin w → Fin n} {a : Fin n} {i : Fin w} (h : pullQ q a = some i) :
    q i = a := by
  simpa using List.find?_some h

/-- The gate `g` on `n` qubits relabelled onto the positions of the qubits `q`; `none` when
`g` acts on a qubit outside `q`. -/
def pullGate (q : Fin w → Fin n) : Gate n → Option (Gate w)
  | .H a => (pullQ q a).map .H
  | .X a => (pullQ q a).map .X
  | .Y a => (pullQ q a).map .Y
  | .Z a => (pullQ q a).map .Z
  | .T a => (pullQ q a).map .T
  | .Tdg a => (pullQ q a).map .Tdg
  | .S a => (pullQ q a).map .S
  | .Rz a θ => (pullQ q a).map (Gate.Rz · θ)
  | .RzQ a t => (pullQ q a).map (Gate.RzQ · t)
  | .CNOT a b => do
    let i ← pullQ q a
    let j ← pullQ q b
    pure (.CNOT i j)
  | .CZ a b => do
    let i ← pullQ q a
    let j ← pullQ q b
    pure (.CZ i j)

/-- A pulled gate relabelled back is the original gate. -/
theorem mapGate_pullGate {q : Fin w → Fin n} {g : Gate n} {g' : Gate w}
    (h : pullGate q g = some g') : mapGate q g' = g := by
  cases g <;>
    simp only [pullGate, Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h <;>
    grind [pullQ_spec, mapGate]

/-- The gate list `l` relabelled onto the positions of the qubits `q`; `none` when a gate
acts on a qubit outside `q`. -/
def pullList (q : Fin w → Fin n) (l : List (Gate n)) : Option (List (Gate w)) :=
  l.mapM (pullGate q)

/-- A pulled gate list relabelled back is the original list. -/
theorem map_pullList {q : Fin w → Fin n} {l : List (Gate n)} {l' : List (Gate w)}
    (h : pullList q l = some l') : l'.map (mapGate q) = l := by
  induction l generalizing l' with
  | nil => simp_all [pullList]
  | cons g l ih =>
    simp only [pullList, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    grind [mapGate_pullGate, pullList]

/-! ## The checkers -/

/-- The distance checker on the register `r`: both gate lists relabelled onto the register,
then `checkW`; `none` when a gate acts outside the register. -/
def checkReg (r : Reg n w) (gs rs : List (Gate n)) (φ : PiLin) : Option ℚ := do
  let gs' ← pullList r.q gs
  let rs' ← pullList r.q rs
  checkW gs' rs' φ

/-- **Soundness of the register checker.** -/
theorem norm_sub_le_checkReg {r : Reg n w} {gs rs : List (Gate n)} {φ : PiLin} {ε : ℚ}
    (h : checkReg r gs rs φ = some ε) :
    ‖listMatrix rs - exp (I * (PiLin.toReal φ : ℂ)) • listMatrix gs‖ ≤ (ε : ℝ) := by
  simp only [checkReg, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨gs', hg, rs', hr, h⟩ := h
  obtain rfl : r.place gs' = gs := map_pullList hg
  obtain rfl : r.place rs' = rs := map_pullList hr
  rw [r.listMatrix_place, r.listMatrix_place, ← r.lift_sub_smul]
  exact (r.norm_lift_le _).trans (norm_sub_le_checkW h)

/-- The distinct wires of two gate lists. -/
def wires (gs rs : List (Gate n)) : List (Fin n) := ((gs ++ rs).flatMap targetQubits).dedup

/-- The register on a list of distinct qubits, position `i` the `i`-th qubit of the list. -/
def regOf (ws : List (Fin n)) (h : ws.Nodup) : Reg n ws.length :=
  ⟨ws.get, List.nodup_iff_injective_get.mp h⟩

/-- The distance checker for windows on at most `k` wires: `checkReg` on the register of the
wires of both lists; `none` when they act on more than `k` wires. -/
def checkLocal (k : ℕ) (gs rs : List (Gate n)) (φ : PiLin) : Option ℚ :=
  if (wires gs rs).length ≤ k then checkReg (regOf (wires gs rs) (List.nodup_dedup _)) gs rs φ
  else none

/-- **Soundness of the local checker.** -/
theorem checkSound_checkLocal (k : ℕ) :
    Optimization.WinReplace.CheckSound (n := n) (checkLocal k) := by
  intro gs rs φ ε h
  unfold checkLocal at h
  split at h
  · exact norm_sub_le_checkReg h
  · simp at h

/-- The window pass at `checkLocal` keeps the stage bound, for every candidate table. -/
theorem stageBound_winStage_checkLocal (k : ℕ)
    (cand : List (Gate n) → Option (List (Gate n) × PiLin)) (k' : ℕ)
    {stage : Circuit n → Optimization.ResynthLevel.Resynth n}
    (hS : QrunchRound.StageBound stage) :
    QrunchRound.StageBound (Optimization.WinReplace.winStage (checkLocal k) cand k' stage) :=
  Optimization.WinReplace.stageBound_winStage (checkSound_checkLocal k) cand k' hS

end CatCrypt.Quantum.Synthesis.IntervalArith
