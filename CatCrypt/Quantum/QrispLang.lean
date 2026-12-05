/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.XQPLGates
public import CatCrypt.Quantum.QRegister
public import CatCrypt.Quantum.Uncomputation
public import CatCrypt.Quantum.AndLadder

/-!
# A Qrisp-like language over XQPL: syntax, typing, denotation, elaboration

The syntax `QProg n` has the environments of a Qrisp-like language as
constructors over registers: `control`, `withEq` (`with r == v`), `invert`, `conjugate` and
`compute` (compute; use; uncompute). A program is typed against a pool `anc` of clean
qubits by the Boolean judgement `wt`; it denotes an exact matrix `den` and elaborates to
the gate list `elabGates`, hence to the XQPL program `toXQPL`.

## Main definitions

* `QProg n` — the syntax;
* `fp`, `perm`, `wt`, `WellTyped` — footprint, syntactic permeability, the typing judgement;
* `regDisjoint` — the part of the judgement that does not mention the pool: registers are
  disjoint from the bodies they guard;
* `den` — the denotation, with `compress` for the scratch qubit of `compute`;
* `elabGates`, `toXQPL` — the elaboration.

## Main results

* `elab_sound` — on a clean pool the elaboration of a well-typed program acts as its
  denotation, and the denotation is unitary;
* `unitary_toXQPL_sound` — the same for the XQPL program;
* `cleanProj_elab` — the pool is returned clean.

## References

* R. Seidel, N. Tcholtchev, S. Bock, M. Hauswirth, *Uncomputation in the Qrisp high-level
  Quantum Programming Framework*, arXiv 2307.11417: the environments, qfree and permeable.
* B. Bichsel, M. Baader, T. Gehr, M. Vechev, *Silq*, PLDI 2020: the qfree and unchanged-input
  conditions for safe uncomputation.
* A. Paradis, B. Bichsel, S. Steffen, M. Vechev, *Unqomp*, PLDI 2021: the correctness
  conditions on ancillae under uncomputation.
* R. Rand, J. Paykin, D.-H. Lee, S. Zdancewic, *ReQWIRE*, arXiv 1901.10118: ancillae that are
  clean by the shape compute, act, reverse.
* P. Selinger, *Towards a quantum programming language*, MSCS 2004: the style of the semantics
  of QPL, into which programs elaborate.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates CatCrypt.Quantum.AndAncilla CatCrypt.Quantum.AndLadder
open CatCrypt.Quantum.Uncomputation CatCrypt.Quantum.QRegister
open CatCrypt.Quantum.QPL
open CatCrypt.Quantum.GateUnitarity (embedGate1_mul embedGate1_conjTranspose embedGate1_map_zero)
open CatCrypt.Quantum.Optimization.DisjointCommute (gbit)
open CatCrypt.Quantum.Optimization.MixedCommute (IsDiagonal)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons listMatrix_append invGate
  invGates listMatrix_invGates)

namespace CatCrypt.Quantum.QrispLang

variable {n : ℕ}

/-! ## Syntax -/

/-- Programs of the language on `n` qubits. `control r p` runs `p` where every qubit of `r`
    is `1`; `withEq r v p` runs `p` where `r` reads `v`; `invert p` is the inverse;
    `conjugate u v` is `u`, `v`, the inverse of `u`; `compute a ins c u` computes a predicate
    of the register `ins` into the scratch qubit `a` by the atoms `c`, runs `u`, and
    uncomputes `a`. -/
inductive QProg (n : ℕ) : Type where
  | skip : QProg n
  | gate (g : Gate n) : QProg n
  | atom (o : RevOp n) : QProg n
  | seq (p q : QProg n) : QProg n
  | control {w : ℕ} (r : Reg n w) (p : QProg n) : QProg n
  | withEq {w : ℕ} (r : Reg n w) (v : Fin (2 ^ w)) (p : QProg n) : QProg n
  | invert (p : QProg n) : QProg n
  | conjugate (u v : QProg n) : QProg n
  | compute {w : ℕ} (a : Fin n) (ins : Reg n w) (c : List (RevOp n)) (u : QProg n) : QProg n

/-- The qubits of a register, in order. -/
def regQubits {w : ℕ} (r : Reg n w) : List (Fin n) := List.ofFn r.q

/-- The qubits an atom acts on. -/
def atomSupport : RevOp n → List (Fin n)
  | .gate g => g.support
  | .mcx cs t => t :: cs
  | .rtof c₁ c₂ t => [c₁, c₂, t]

/-! ## Typing -/

/-- The footprint: the qubits a program names, without the scratch qubits bound by
    `compute`. -/
def fp : QProg n → List (Fin n)
  | .skip => []
  | .gate g => g.support
  | .atom o => atomSupport o
  | .seq p q => fp p ++ fp q
  | .control r p => regQubits r ++ fp p
  | .withEq r _ p => regQubits r ++ fp p
  | .invert p => fp p
  | .conjugate u v => fp u ++ fp v
  | .compute a ins c u =>
    regQubits ins ++ (c.flatMap atomSupport ++ fp u).filter fun q => decide (q ≠ a)

/-- Syntactic permeability on the qubit `q`: a sufficient condition for the denotation to
    keep the bit at `q`. -/
def perm (q : Fin n) : QProg n → Bool
  | .skip => true
  | .gate g => g.permeable q
  | .atom o => o.permeable q
  | .seq p₁ p₂ => perm q p₁ && perm q p₂
  | .control r p => decide (q ∈ regQubits r) || perm q p
  | .withEq r _ p => decide (q ∈ regQubits r) || perm q p
  | .invert p => perm q p
  | .conjugate u v => perm q u && perm q v
  | .compute a _ c u => decide (q = a) || (c.all (fun o => o.permeable q) && perm q u)

/-- The typing judgement against a pool `anc` of clean qubits. Leaves avoid the pool;
    `control` and `withEq` take the head of the pool as their ancilla, and their register
    is disjoint from the body and the pool; `compute a ins c u` takes `a` from the pool, its
    compute block is qfree, within `a :: ins` and permeable on `ins`, and its use block is
    permeable on `a :: ins`. -/
def wt : QProg n → List (Fin n) → Bool
  | .skip, _ => true
  | .gate g, anc => g.support.all fun q => decide (q ∉ anc)
  | .atom o, anc => (atomSupport o).all fun q => decide (q ∉ anc)
  | .seq p q, anc => wt p anc && wt q anc
  | .control r p, anc =>
    match anc with
    | [] => false
    | a :: rest =>
      (regQubits r).all (fun q => decide (q ∉ fp p) && decide (q ∉ a :: rest))
        && decide (a ∉ fp p) && wt p rest
  | .withEq r _ p, anc =>
    match anc with
    | [] => false
    | a :: rest =>
      (regQubits r).all (fun q => decide (q ∉ fp p) && decide (q ∉ a :: rest))
        && decide (a ∉ fp p) && wt p rest
  | .invert p, anc => wt p anc
  | .conjugate u v, anc => wt u anc && wt v anc
  | .compute a ins c u, anc =>
    decide (a ∈ anc) && decide (a ∉ regQubits ins)
      && (regQubits ins).all (fun q => decide (q ∉ anc))
      && c.all RevOp.qfree && c.all (RevOp.within (a :: regQubits ins))
      && c.all (fun o => (regQubits ins).all fun q => o.permeable q)
      && (a :: regQubits ins).all (fun q => perm q u)
      && wt u (anc.erase a)

/-- A program is well typed against a pool of distinct clean qubits. -/
def WellTyped (anc : List (Fin n)) (p : QProg n) : Prop := anc.Nodup ∧ wt p anc = true

instance (anc : List (Fin n)) (p : QProg n) : Decidable (WellTyped anc p) := by
  unfold WellTyped; infer_instance

/-- Every register of a `control` or `withEq` in the program is disjoint from the footprint
    of its body. Each typing judgement implies it. -/
def regDisjoint : QProg n → Bool
  | .skip | .gate _ | .atom _ => true
  | .seq p q => regDisjoint p && regDisjoint q
  | .control r p => (regQubits r).all (fun q => decide (q ∉ fp p)) && regDisjoint p
  | .withEq r _ p => (regQubits r).all (fun q => decide (q ∉ fp p)) && regDisjoint p
  | .invert p => regDisjoint p
  | .conjugate u v => regDisjoint u && regDisjoint v
  | .compute _ _ _ u => regDisjoint u

/-- A program that passes the typing judgement has its registers disjoint from the bodies
    they guard. -/
theorem regDisjoint_of_wt :
    ∀ (p : QProg n) (anc : List (Fin n)), wt p anc = true → regDisjoint p = true := by
  intro p
  induction p with
  | skip | gate _ | atom _ => exact fun _ _ => rfl
  | seq p q ihp ihq | conjugate p q ihp ihq =>
    intro anc h
    simp only [wt, Bool.and_eq_true] at h
    simp only [regDisjoint, Bool.and_eq_true]
    exact ⟨ihp anc h.1, ihq anc h.2⟩
  | control r p ih | withEq r _ p ih =>
    intro anc h
    cases anc with
    | nil => exact absurd h (by simp [wt])
    | cons a rest =>
      simp only [wt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      simp only [regDisjoint, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨fun q hq => (h.1.1 q hq).1, ih rest h.2⟩
  | invert p ih => exact ih
  | compute a ins c u ih =>
    intro anc h
    simp only [wt, Bool.and_eq_true] at h
    exact ih _ h.2

/-! ## Elaboration -/

/-- The gate list of a program, with ancillae taken from the pool. -/
def elabGates : QProg n → List (Fin n) → List (Gate n)
  | .skip, _ => []
  | .gate g, _ => [g]
  | .atom o, _ => o.gates
  | .seq p q, anc => elabGates p anc ++ elabGates q anc
  | .control r p, anc =>
    match anc with
    | [] => []
    | a :: rest =>
      ancillaCtrlGates (mctrlGates (regQubits r) (Gate.X a)) a (elabGates p rest)
  | .withEq r v p, anc =>
    match anc with
    | [] => []
    | a :: rest => r.withEq v a (elabGates p rest)
  | .invert p, anc => invGates (elabGates p anc)
  | .conjugate u v, anc => elabGates u anc ++ elabGates v anc ++ invGates (elabGates u anc)
  | .compute a _ c u, anc =>
    revGates c ++ elabGates u (anc.erase a) ++ revGates (c.reverse.flatMap RevOp.inv)

/-- The elaboration to XQPL over any operation set. -/
def toXQPL {Ops : Type} (anc : List (Fin n)) (p : QProg n) : XQPL Ops n Unit :=
  XQPL.ofGates (elabGates p anc)

/-- The elaboration is measurement-free. -/
theorem isMeasFree_toXQPL {Ops : Type} (anc : List (Fin n)) (p : QProg n) :
    (toXQPL anc p : XQPL Ops n Unit).isMeasFree :=
  XQPL.isMeasFree_ofGates _

/-- The unitary of the elaboration is the matrix of its gate list. -/
theorem unitary_toXQPL {Ops : Type} [OpGateList Ops n] (anc : List (Fin n)) (p : QProg n) :
    (toXQPL anc p : XQPL Ops n Unit).unitary (isMeasFree_toXQPL anc p)
      = listMatrix (elabGates p anc) :=
  XQPL.unitary_ofGates _ _

noncomputable section

/-! ## Denotation -/

/-- The operator `⟨0|ₐ K |0⟩ₐ ⊗ 1ₐ`: the action of `K` on scratch qubit `a` in `|0⟩`,
    extended by the identity on `a`. -/
def compress (a : Fin n) (K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  embedGate1 n a proj0 * K * embedGate1 n a proj0
    + embedGate1 n a pauliX * (embedGate1 n a proj0 * K * embedGate1 n a proj0)
      * embedGate1 n a pauliX

/-- The projector onto the basis states where every qubit of `r` is `1`. -/
def ctrlProj {w : ℕ} (r : Reg n w) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ((regQubits r).map fun c => embedGate1 n c proj1).prod

/-- The denotation of a program: an exact matrix, the identity on pool qubits. -/
def den : QProg n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | .skip => 1
  | .gate g => gateEmbedding g
  | .atom o => listMatrix o.gates
  | .seq p q => den q * den p
  | .control r p => mctrlMatrix (regQubits r) (den p)
  | .withEq r v p => 1 + r.proj v * (den p - 1)
  | .invert p => (den p)ᴴ
  | .conjugate u v => (den u)ᴴ * den v * den u
  | .compute a _ c u =>
    compress a ((listMatrix (revGates c))ᴴ * den u * listMatrix (revGates c))

/-! ## Algebra of clean pools and scratch qubits -/

/-- The matrix of a gate list is unitary. -/
theorem listMatrix_unitary (l : List (Gate n)) :
    listMatrix l ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  induction l with
  | nil => simp [listMatrix_nil]
  | cons g l ih =>
    rw [listMatrix_cons]
    exact mul_mem ih (GateUnitarity.gateEmbedding_unitaryGroup g).2

/-- The clean projector of a pool with head `a`. -/
theorem cleanProj_cons (a : Fin n) (as : List (Fin n)) :
    cleanProj (a :: as) = embedGate1 n a proj0 * cleanProj as := by
  simp [cleanProj]

/-- The clean projector of a pool splits off any of its qubits. -/
theorem cleanProj_erase {a : Fin n} {anc : List (Fin n)} (ha : a ∈ anc) (hnd : anc.Nodup) :
    cleanProj anc = embedGate1 n a proj0 * cleanProj (anc.erase a) := by
  induction anc with
  | nil => exact absurd ha List.not_mem_nil
  | cons b as ih =>
    by_cases hab : b = a
    · subst hab
      rw [List.erase_cons_head, cleanProj_cons]
    · have ha' : a ∈ as := (List.mem_cons.mp ha).resolve_left (Ne.symm hab)
      have hc : embedGate1 n b proj0 * embedGate1 n a proj0
          = embedGate1 n a proj0 * embedGate1 n b proj0 :=
        commOn_embedGate1 (Ne.symm hab) proj0 proj0
      rw [List.erase_cons_tail (by simpa using hab), cleanProj_cons, cleanProj_cons,
        ih ha' (List.nodup_cons.mp hnd).2, ← mul_assoc, hc, mul_assoc]

/-- A matrix that commutes with the operators on every pool qubit commutes with the clean
    projector. -/
theorem commute_cleanProj {anc : List (Fin n)} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ a ∈ anc, CommOn a M) : Commute M (cleanProj anc) := by
  induction anc with
  | nil => rw [cleanProj_nil]; exact Commute.one_right M
  | cons a as ih =>
    rw [cleanProj_cons]
    exact (CommOn.commute (h a List.mem_cons_self) proj0).mul_right
      (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Soundness on a projector transfers to the adjoint, for unitaries. -/
theorem conjTranspose_mul_of_mul_eq {L D P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hL : L ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (hD : D ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hc : Commute D P) (h : L * P = D * P) : Lᴴ * P = Dᴴ * P := by
  have hL' : Lᴴ * L = 1 := Matrix.mem_unitaryGroup_iff'.mp hL
  have hD' : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD
  have hD'' : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD
  have hc' : Dᴴ * P = P * Dᴴ := by
    calc Dᴴ * P = Dᴴ * (P * D) * Dᴴ := by
          rw [mul_assoc, mul_assoc, hD'', mul_one]
      _ = P * Dᴴ := by rw [← hc.eq, ← mul_assoc, hD', one_mul]
  calc Lᴴ * P = Lᴴ * (P * D) * Dᴴ := by rw [mul_assoc, mul_assoc, hD'', mul_one]
    _ = Lᴴ * (L * P) * Dᴴ := by rw [← hc.eq, h]
    _ = Dᴴ * P := by rw [← mul_assoc Lᴴ, hL', one_mul, hc']

/-- The compression `P K P + X (P K P) X` commutes with `P` and with `X`, for a projector
    `P` and an involution `X` with `P X P = 0`. -/
theorem compress_commute_ring {R : Type*} [Ring R] {K P X : R} (hP : P * P = P) (hX : X * X = 1)
    (hPXP : P * X * P = 0) :
    Commute (P * K * P + X * (P * K * P) * X) P ∧
      Commute (P * K * P + X * (P * K * P) * X) X := by
  have h1 : X * (P * K * P) * X * P = 0 := by
    calc X * (P * K * P) * X * P = X * (P * K) * (P * X * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hPXP, mul_zero]
  have h2 : P * (X * (P * K * P) * X) = 0 := by
    calc P * (X * (P * K * P) * X) = (P * X * P) * (K * P * X) := by simp only [mul_assoc]
      _ = 0 := by rw [hPXP, zero_mul]
  have h3 : P * K * P * P = P * K * P := by rw [mul_assoc _ P P, hP]
  have h4 : P * (P * K * P) = P * K * P := by rw [← mul_assoc, ← mul_assoc, hP]
  constructor
  · change (_ + _) * P = P * (_ + _)
    rw [add_mul, mul_add, h1, h2, h3, h4]
  · change (_ + _) * X = X * (_ + _)
    have h5 : X * (P * K * P) * X * X = X * (P * K * P) := by rw [mul_assoc _ X X, hX, mul_one]
    have h6 : X * (X * (P * K * P) * X) = P * K * P * X := by
      rw [← mul_assoc, ← mul_assoc, hX, one_mul]
    rw [add_mul, mul_add, h5, h6, add_comm]

/-- On the range of `P` the compression of `K` is `K`, when `K` preserves that range. -/
theorem compress_mul_ring {R : Type*} [Ring R] {K P X : R} (hP : P * P = P)
    (hPXP : P * X * P = 0) (hK : K * P = P * K * P) :
    (P * K * P + X * (P * K * P) * X) * P = K * P := by
  have h1 : X * (P * K * P) * X * P = 0 := by
    calc X * (P * K * P) * X * P = X * (P * K) * (P * X * P) := by simp only [mul_assoc]
      _ = 0 := by rw [hPXP, mul_zero]
  rw [add_mul, h1, add_zero, mul_assoc _ P P, hP, hK]

/-- `|1⟩⟨1| K |0⟩⟨0| = 0` says that `K` maps the range of `|0⟩⟨0|` into itself. -/
theorem mul_proj0_of_proj1_mul_eq_zero {a : Fin n}
    {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : embedGate1 n a proj1 * K * embedGate1 n a proj0 = 0) :
    K * embedGate1 n a proj0 = embedGate1 n a proj0 * K * embedGate1 n a proj0 := by
  calc K * embedGate1 n a proj0
      = (embedGate1 n a proj0 + embedGate1 n a proj1) * K * embedGate1 n a proj0 := by
        rw [embedGate1_proj0_add_proj1, one_mul]
    _ = embedGate1 n a proj0 * K * embedGate1 n a proj0 := by
        rw [add_mul, add_mul, h, add_zero]

/-- The compression commutes with the operators on the scratch qubit. -/
theorem commOn_compress (a : Fin n) (K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    CommOn a (compress a K) := by
  have h := compress_commute_ring (K := K) (P := embedGate1 n a proj0)
    (X := embedGate1 n a pauliX) (by rw [embedGate1_mul, proj0_mul_proj0])
    (embedGate1_pauliX_mul_self a)
    (by rw [embedGate1_mul, embedGate1_mul, proj0_pauliX_proj0, embedGate1_map_zero])
  exact commOn_of_commute h.1 h.2

/-- When `K` returns the scratch qubit to `|0⟩`, it acts on `|0⟩ₐ` as its compression. -/
theorem mul_proj0_eq_compress {a : Fin n} {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : embedGate1 n a proj1 * K * embedGate1 n a proj0 = 0) :
    K * embedGate1 n a proj0 = compress a K * embedGate1 n a proj0 :=
  (compress_mul_ring (by rw [embedGate1_mul, proj0_mul_proj0])
    (by rw [embedGate1_mul, embedGate1_mul, proj0_pauliX_proj0, embedGate1_map_zero])
    (mul_proj0_of_proj1_mul_eq_zero h)).symm

/-- `X |0⟩⟨0| = |1⟩⟨1| X` on qubit `a`. -/
theorem pauliX_mul_proj0_embed (a : Fin n) :
    embedGate1 n a pauliX * embedGate1 n a proj0
      = embedGate1 n a proj1 * embedGate1 n a pauliX := by
  rw [embedGate1_mul, embedGate1_mul, pauliX_mul_proj0]

/-- The compression of a unitary that returns the scratch qubit to `|0⟩` is unitary. -/
theorem compress_mem_unitaryGroup {a : Fin n} {K : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hK : K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (h : embedGate1 n a proj1 * K * embedGate1 n a proj0 = 0) :
    compress a K ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (compress a K)ᴴ * compress a K = 1
  have hDP := (mul_proj0_eq_compress h).symm
  have hD := commOn_compress a K
  have hPh : (embedGate1 n a proj0)ᴴ = embedGate1 n a proj0 := by
    rw [embedGate1_conjTranspose]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [proj0]
  have hXh : (embedGate1 n a pauliX)ᴴ = embedGate1 n a pauliX := by
    rw [embedGate1_conjTranspose, CatCrypt.Quantum.QFT.pauliX_conjTranspose]
  have hXX := embedGate1_pauliX_mul_self a
  have hPP : embedGate1 n a proj0 * embedGate1 n a proj0 = embedGate1 n a proj0 := by
    rw [embedGate1_mul, proj0_mul_proj0]
  have h1 : embedGate1 n a proj1
      = embedGate1 n a pauliX * embedGate1 n a proj0 * embedGate1 n a pauliX := by
    rw [pauliX_mul_proj0_embed, mul_assoc, hXX, mul_one]
  have hsum := embedGate1_proj0_add_proj1 (n := n) a
  generalize compress a K = D at hDP hD ⊢
  have hDP' : D * embedGate1 n a proj0 = embedGate1 n a proj0 * D := (hD proj0).symm
  have hDX : D * embedGate1 n a pauliX = embedGate1 n a pauliX * D := (hD pauliX).symm
  rw [h1] at hsum
  generalize embedGate1 n a proj0 = P at hPh hPP hsum hDP hDP'
  generalize embedGate1 n a pauliX = X at hXh hXX hsum hDX
  have hDhP : Dᴴ * P = P * Dᴴ := by
    simpa only [conjTranspose_mul, hPh] using (congrArg conjTranspose hDP').symm
  have hDhX : Dᴴ * X = X * Dᴴ := by
    simpa only [conjTranspose_mul, hXh] using (congrArg conjTranspose hDX).symm
  have hM0 : Dᴴ * D * P = P := by
    have hK' : Kᴴ * K = 1 := Matrix.mem_unitaryGroup_iff'.mp hK
    calc Dᴴ * D * P = Dᴴ * (D * P) * P := by simp only [mul_assoc, hPP]
      _ = P * Dᴴ * (D * P) := by
          rw [hDP', ← mul_assoc Dᴴ P D, hDhP]; simp only [mul_assoc, hDP']
      _ = (D * P)ᴴ * (D * P) := by rw [conjTranspose_mul, hPh]
      _ = (K * P)ᴴ * (K * P) := by rw [hDP]
      _ = P * (Kᴴ * K) * P := by rw [conjTranspose_mul, hPh]; simp only [mul_assoc]
      _ = P := by rw [hK', mul_one, hPP]
  have hMX : Dᴴ * D * X = X * (Dᴴ * D) := by
    rw [mul_assoc, hDX, ← mul_assoc, hDhX, mul_assoc]
  have hM1 : Dᴴ * D * (X * P * X) = X * P * X := by
    calc Dᴴ * D * (X * P * X) = (Dᴴ * D * X) * (P * X) := by simp only [mul_assoc]
      _ = X * (Dᴴ * D * P) * X := by rw [hMX]; simp only [mul_assoc]
      _ = X * P * X := by rw [hM0]
  calc Dᴴ * D = Dᴴ * D * (P + X * P * X) := by rw [hsum, mul_one]
    _ = 1 := by rw [mul_add, hM0, hM1, hsum]

/-! ## Footprint and permeability -/

/-- A gate avoids every qubit outside its support. -/
theorem avoids_of_not_mem_support {q : Fin n} {g : Gate n} (h : q ∉ g.support) : Avoids q g := by
  cases g <;> simp_all [Gate.support, Avoids] <;> grind

/-- A gate does not avoid a qubit of its support. -/
theorem not_avoids_of_mem_support {q : Fin n} {g : Gate n} (h : q ∈ g.support) :
    ¬ Avoids q g := by
  cases g <;> simp_all [Gate.support, Avoids] <;> grind

/-- The support of an atom within `S` is contained in `S`. -/
theorem atomSupport_subset_of_within {S : List (Fin n)} {o : RevOp n}
    (h : RevOp.within S o = true) : ∀ q ∈ atomSupport o, q ∈ S := by
  cases o <;> simp_all [RevOp.within, atomSupport]

/-- The gates of an atom avoid every qubit outside its support. -/
theorem avoids_gates_of_not_mem_atomSupport {q : Fin n} {o : RevOp n} (h : q ∉ atomSupport o) :
    ∀ g ∈ o.gates, Avoids q g := by
  cases o with
  | gate g =>
    intro g' hg'
    rw [RevOp.gates, List.mem_singleton] at hg'
    exact hg' ▸ avoids_of_not_mem_support h
  | mcx cs t =>
    rw [atomSupport, List.mem_cons, not_or] at h
    exact avoids_mctrlGates (show Avoids q (.X t) from Ne.symm h.1) h.2
  | rtof c₁ c₂ t =>
    simp only [atomSupport, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    exact avoids_rtofGates (Ne.symm h.1) (Ne.symm h.2.1) (Ne.symm h.2.2)

/-- The gates of the inverse of an atom avoid every qubit outside the atom's support. -/
theorem avoids_inv_gates_of_not_mem_atomSupport {q : Fin n} {o : RevOp n}
    (h : q ∉ atomSupport o) : ∀ g ∈ revGates o.inv, Avoids q g := by
  have hg := avoids_gates_of_not_mem_atomSupport h
  cases o with
  | gate g =>
    intro g' hg'
    simp only [RevOp.inv, revGates_cons, revGates_nil, List.append_nil, RevOp.gates,
      List.mem_singleton] at hg'
    exact hg' ▸ avoids_invGate (hg g (by simp [RevOp.gates]))
  | mcx cs t =>
    simpa only [RevOp.inv, revGates_cons, revGates_nil, List.append_nil] using hg
  | rtof c₁ c₂ t =>
    intro g' hg'
    rw [RevOp.inv, revGates_map_gate, invGates, List.mem_reverse, List.mem_map] at hg'
    obtain ⟨g, hmem, rfl⟩ := hg'
    exact avoids_invGate (hg g hmem)

/-- The conjugate transpose of a matrix commuting with the operators on `q` commutes with
    them. -/
theorem commOn_conjTranspose {q : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : CommOn q M) : CommOn q Mᴴ := fun G => by
  simpa only [conjTranspose_mul, embedGate1_conjTranspose, conjTranspose_conjTranspose]
    using (congrArg conjTranspose (h Gᴴ)).symm

/-- The conjugate transpose of a matrix keeping the bits at `S` keeps them. -/
theorem keepsBits_conjTranspose {S : List (Fin n)} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : KeepsBits S M) : KeepsBits S Mᴴ := fun x y hxy q hq =>
  (h y x (by simpa [conjTranspose_apply] using hxy) q hq).symm

/-- A matrix commuting with the operators on `q` keeps the bit at `q`. -/
theorem keepsBits_of_commOn {q : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : CommOn q M) : KeepsBits [q] M := by
  intro x y hxy p hp
  rw [List.mem_singleton] at hp
  subst hp
  have h' := congrFun (congrFun (h proj0) x) y
  rw [embedGate1_eq_diagonal p isDiagonal_proj0, Matrix.diagonal_mul,
    Matrix.mul_diagonal] at h'
  have key : ∀ i j : Fin 2, proj0 i i * M x y = M x y * proj0 j j → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [proj0, hxy, Ne.symm hxy] at hij ⊢
  exact key _ _ h'

/-- The register projector commutes with the operators on every qubit outside the
    register. -/
theorem commOn_regProj {w : ℕ} {r : Reg n w} {v : Fin (2 ^ w)} {q : Fin n}
    (h : q ∉ regQubits r) : CommOn q (r.proj v) := by
  have : ∀ l : List (Fin w), CommOn q
      (l.map fun i => embedGate1 n (r.q i) (bitProj (gbit w i v.val))).prod := by
    intro l
    induction l with
    | nil => exact commOn_one q
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact (commOn_embedGate1 (fun e => h (List.mem_ofFn.mpr ⟨i, e⟩)) _).mul ih
  exact this _

/-- The footprint of a well-typed program is disjoint from the pool. -/
theorem not_mem_pool_of_mem_fp {p : QProg n} {anc : List (Fin n)} (h : WellTyped anc p) :
    ∀ q ∈ fp p, q ∉ anc := by
  have key : ∀ (p : QProg n) (anc : List (Fin n)), wt p anc = true → ∀ q ∈ fp p, q ∉ anc := by
    intro p
    induction p with
    | skip => simp [fp]
    | gate g => simp [fp, wt]
    | atom o => simp [fp, wt]
    | seq p q ihp ihq =>
      intro anc h x hx
      simp only [wt, Bool.and_eq_true] at h
      rcases List.mem_append.mp hx with hx | hx
      exacts [ihp anc h.1 x hx, ihq anc h.2 x hx]
    | control r p ih =>
      intro anc h x hx
      cases anc with
      | nil => exact absurd h (by simp [wt])
      | cons a rest =>
        simp only [wt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        rcases List.mem_append.mp hx with hx | hx
        · exact (h.1.1 x hx).2
        · rw [List.mem_cons, not_or]
          exact ⟨fun e => h.1.2 (e ▸ hx), ih rest h.2 x hx⟩
    | withEq r v p ih =>
      intro anc h x hx
      cases anc with
      | nil => exact absurd h (by simp [wt])
      | cons a rest =>
        simp only [wt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        rcases List.mem_append.mp hx with hx | hx
        · exact (h.1.1 x hx).2
        · rw [List.mem_cons, not_or]
          exact ⟨fun e => h.1.2 (e ▸ hx), ih rest h.2 x hx⟩
    | invert p ih => exact ih
    | conjugate u v ihu ihv =>
      intro anc h x hx
      simp only [wt, Bool.and_eq_true] at h
      rcases List.mem_append.mp hx with hx | hx
      exacts [ihu anc h.1 x hx, ihv anc h.2 x hx]
    | compute a ins c u ih =>
      intro anc h x hx
      simp only [wt, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hins⟩, -⟩, hw⟩, -⟩, -⟩, hu⟩ := h
      rw [List.all_eq_true] at hins hw
      rcases List.mem_append.mp hx with hx | hx
      · exact of_decide_eq_true (hins x hx)
      · obtain ⟨hx, hxa⟩ := List.mem_filter.mp hx
        have hxa : x ≠ a := of_decide_eq_true hxa
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx
          have := atomSupport_subset_of_within (hw o ho) x hxo
          exact of_decide_eq_true (hins x ((List.mem_cons.mp this).resolve_left hxa))
        · exact fun hmem => ih _ hu x hx ((List.mem_erase_of_ne hxa).mpr hmem)
  exact key p anc h.2

/-- The gates of an ancilla construction avoid a qubit other than the ancilla that the
    compute list and the block avoid. -/
theorem avoids_ancillaCtrlGates {q a : Fin n} {V U : List (Gate n)} (ha : a ≠ q)
    (hV : ∀ g ∈ V, Avoids q g) (hU : ∀ g ∈ U, Avoids q g) :
    ∀ g ∈ ancillaCtrlGates V a U, Avoids q g := by
  intro g hg
  simp only [ancillaCtrlGates, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact hV g hg
  · exact avoids_ctrlList ha hU g hg
  · rw [invGates, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hmem, rfl⟩ := hg
    exact avoids_invGate (hV g' hmem)

/-- The elaboration of a program that passes the typing judgement avoids every qubit outside
    the footprint and the pool. -/
theorem avoids_elabGates {q : Fin n} :
    ∀ (p : QProg n) (anc : List (Fin n)), wt p anc = true → q ∉ fp p → q ∉ anc →
      ∀ g ∈ elabGates p anc, Avoids q g := by
  intro p
  induction p with
  | skip => simp [elabGates]
  | gate g =>
    intro anc _ hq _ g' hg'
    rw [elabGates, List.mem_singleton] at hg'
    exact hg' ▸ avoids_of_not_mem_support hq
  | atom o =>
    intro anc _ hq _
    exact avoids_gates_of_not_mem_atomSupport hq
  | seq p₁ p₂ ih₁ ih₂ =>
    intro anc h hq ha g hg
    simp only [wt, Bool.and_eq_true] at h
    rw [fp, List.mem_append, not_or] at hq
    rcases List.mem_append.mp hg with hg | hg
    exacts [ih₁ anc h.1 hq.1 ha g hg, ih₂ anc h.2 hq.2 ha g hg]
  | control r p ih =>
    intro anc h hq ha
    cases anc with
    | nil => exact absurd h (by simp [wt])
    | cons a rest =>
      simp only [wt, Bool.and_eq_true] at h
      rw [fp, List.mem_append, not_or] at hq
      rw [List.mem_cons, not_or] at ha
      exact avoids_ancillaCtrlGates (Ne.symm ha.1)
        (avoids_mctrlGates (show Avoids q (.X a) from Ne.symm ha.1) hq.1)
        (ih rest h.2 hq.2 ha.2)
  | withEq r v p ih =>
    intro anc h hq ha
    cases anc with
    | nil => exact absurd h (by simp [wt])
    | cons a rest =>
      simp only [wt, Bool.and_eq_true] at h
      rw [fp, List.mem_append, not_or] at hq
      rw [List.mem_cons, not_or] at ha
      have hX : ∀ g ∈ r.xPattern (n := n) v, Avoids q g := by
        intro g hg
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact fun e => hq.1 (List.mem_ofFn.mpr ⟨i, e⟩)
      refine avoids_ancillaCtrlGates (Ne.symm ha.1) (fun g hg => ?_) (ih rest h.2 hq.2 ha.2)
      simp only [Reg.eqIntoGates, List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · exact hX g hg
      · exact avoids_mctrlGates (show Avoids q (.X a) from Ne.symm ha.1) hq.1 g hg
      · exact hX g hg
  | invert p ih =>
    intro anc h hq ha g hg
    rw [elabGates, invGates, List.mem_reverse, List.mem_map] at hg
    obtain ⟨g', hmem, rfl⟩ := hg
    exact avoids_invGate (ih anc h hq ha g' hmem)
  | conjugate u v ihu ihv =>
    intro anc h hq ha g hg
    simp only [wt, Bool.and_eq_true] at h
    rw [fp, List.mem_append, not_or] at hq
    simp only [elabGates, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact ihu anc h.1 hq.1 ha g hg
    · exact ihv anc h.2 hq.2 ha g hg
    · rw [invGates, List.mem_reverse, List.mem_map] at hg
      obtain ⟨g', hmem, rfl⟩ := hg
      exact avoids_invGate (ihu anc h.1 hq.1 ha g' hmem)
  | compute a ins c u ih =>
    intro anc h hq ha g hg
    simp only [wt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨haa, -⟩, -⟩, -⟩, hw⟩, -⟩, -⟩, hu⟩ := h
    rw [List.all_eq_true] at hw
    have hqa : q ≠ a := fun e => ha (e ▸ haa)
    rw [fp, List.mem_append, not_or, List.mem_filter, not_and] at hq
    have hqa' : decide (q ≠ a) = true := decide_eq_true hqa
    have hq2 : q ∉ c.flatMap atomSupport ++ fp u := fun hm => hq.2 hm hqa'
    rw [List.mem_append, not_or] at hq2
    have hat : ∀ o ∈ c, q ∉ atomSupport o := fun o ho hm =>
      hq2.1 (List.mem_flatMap.mpr ⟨o, ho, hm⟩)
    simp only [elabGates, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.mp hg
      exact avoids_gates_of_not_mem_atomSupport (hat o ho) g hgo
    · exact ih _ hu hq2.2 (fun hm => ha (List.mem_of_mem_erase hm)) g hg
    · obtain ⟨o', ho', hgo⟩ := List.mem_flatMap.mp hg
      obtain ⟨o, ho, hoo⟩ := List.mem_flatMap.mp ho'
      exact avoids_inv_gates_of_not_mem_atomSupport (hat o (List.mem_reverse.mp ho)) g
        (List.mem_flatMap.mpr ⟨o', hoo, hgo⟩)

/-- The elaborated gates of a well-typed program act on the footprint and the pool. -/
theorem mem_support_elabGates {p : QProg n} {anc : List (Fin n)} (h : WellTyped anc p) :
    ∀ g ∈ elabGates p anc, ∀ q ∈ g.support, q ∈ fp p ∨ q ∈ anc := by
  intro g hg q hq
  by_contra hc
  rw [not_or] at hc
  exact not_avoids_of_mem_support hq (avoids_elabGates p anc h.2 hc.1 hc.2 g hg)

/-- The denotation commutes with the operators on every qubit outside the footprint. -/
theorem commOn_den {p : QProg n} {q : Fin n} (h : q ∉ fp p) : CommOn q (den p) := by
  induction p with
  | skip => exact commOn_one q
  | gate g => exact commOn_gateEmbedding (avoids_of_not_mem_support h)
  | atom o => exact commOn_listMatrix (avoids_gates_of_not_mem_atomSupport h)
  | seq p₁ p₂ ih₁ ih₂ =>
    rw [fp, List.mem_append, not_or] at h
    exact (ih₂ h.2).mul (ih₁ h.1)
  | control r p ih =>
    rw [fp, List.mem_append, not_or] at h
    exact commOn_mctrlMatrix (ih h.2) h.1
  | withEq r v p ih =>
    rw [fp, List.mem_append, not_or] at h
    exact CommOn.add (commOn_one q) ((commOn_regProj h.1).mul (CommOn.sub (ih h.2) (commOn_one q)))
  | invert p ih => exact commOn_conjTranspose (ih h)
  | conjugate u v ihu ihv =>
    rw [fp, List.mem_append, not_or] at h
    exact ((commOn_conjTranspose (ihu h.1)).mul (ihv h.2)).mul (ihu h.1)
  | compute a ins c u ih =>
    by_cases hqa : q = a
    · subst hqa
      exact commOn_compress _ _
    · rw [fp, List.mem_append, not_or, List.mem_filter, not_and] at h
      have h2 : q ∉ c.flatMap atomSupport ++ fp u := fun hm => h.2 hm (decide_eq_true hqa)
      rw [List.mem_append, not_or] at h2
      have hC : CommOn q (listMatrix (revGates c)) := commOn_listMatrix fun g hg => by
        obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.mp hg
        exact avoids_gates_of_not_mem_atomSupport
          (fun hm => h2.1 (List.mem_flatMap.mpr ⟨o, ho, hm⟩)) g hgo
      have hK := ((commOn_conjTranspose hC).mul (ih h2.2)).mul hC
      have hE : ∀ G, CommOn q (embedGate1 n a G) := commOn_embedGate1 (Ne.symm hqa)
      have hPKP := ((hE proj0).mul hK).mul (hE proj0)
      exact CommOn.add hPKP (((hE pauliX).mul hPKP).mul (hE pauliX))

/-- **Soundness of syntactic permeability.** The denotation of a program whose registers are
    disjoint from the bodies they guard keeps the bit at every qubit on which the program is
    permeable. -/
theorem keepsBits_den_of_regDisjoint {q : Fin n} {p : QProg n} (h : regDisjoint p = true)
    (hq : perm q p = true) : KeepsBits [q] (den p) := by
  induction p with
  | skip => exact keepsBits_one _
  | gate g =>
    have := RevOp.keepsBits_of_permeable (q := q) (o := .gate g) hq
    rwa [RevOp.gates, listMatrix_singleton] at this
  | atom o => exact RevOp.keepsBits_of_permeable hq
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [regDisjoint, perm, Bool.and_eq_true] at h hq
    exact (ih₂ h.2 hq.2).mul (ih₁ h.1 hq.1)
  | control r p ih =>
    simp only [regDisjoint, perm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h hq
    have hD : KeepsBits [q] (den p) := hq.elim
      (fun hr => keepsBits_of_commOn (commOn_den (h.1 q hr))) (ih h.2)
    rw [den, mctrlMatrix_eq]
    exact (keepsBits_one _).add
      ((isPred_prod_proj1 (regQubits r)).1.keepsBits.mul (hD.sub (keepsBits_one _)))
  | withEq r v p ih =>
    simp only [regDisjoint, perm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h hq
    have hD : KeepsBits [q] (den p) := hq.elim
      (fun hr => keepsBits_of_commOn (commOn_den (h.1 q hr))) (ih h.2)
    exact (keepsBits_one _).add
      ((r.isPred_proj v).1.keepsBits.mul (hD.sub (keepsBits_one _)))
  | invert p ih => exact keepsBits_conjTranspose (ih h hq)
  | conjugate u v ihu ihv =>
    simp only [regDisjoint, perm, Bool.and_eq_true] at h hq
    exact ((keepsBits_conjTranspose (ihu h.1 hq.1)).mul (ihv h.2 hq.2)).mul (ihu h.1 hq.1)
  | compute a ins c u ih =>
    by_cases hqa : q = a
    · subst hqa
      exact keepsBits_of_commOn (commOn_compress _ _)
    · simp only [perm, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        List.all_eq_true] at hq
      have hq := hq.resolve_left hqa
      have hC := keepsBits_revGates hq.1
      have hK := ((keepsBits_conjTranspose hC).mul (ih h hq.2)).mul hC
      have hE : ∀ G, KeepsBits [q] (embedGate1 n a G) := keepsBits_embedGate1
        (fun p hp e => hqa ((List.mem_singleton.mp hp).symm.trans e.symm))
      have hPKP := ((hE proj0).mul hK).mul (hE proj0)
      exact hPKP.add (((hE pauliX).mul hPKP).mul (hE pauliX))

/-- The denotation of a well-typed program keeps the bit at every qubit on which the program
    is permeable. -/
theorem keepsBits_den_of_perm {p : QProg n} {anc : List (Fin n)} {q : Fin n}
    (h : WellTyped anc p) (hq : perm q p = true) : KeepsBits [q] (den p) :=
  keepsBits_den_of_regDisjoint (regDisjoint_of_wt p anc h.2) hq

/-- **Uncomputation against a semantic use block.** A compute block that passes the check
    returns its scratch qubit to `|0⟩` around any matrix that keeps the bits at the scratch
    qubit and the inputs. The form of `listMatrix_uncompute` with the use block a matrix. -/
theorem proj1_conj_proj0_of_check {a : Fin n} {ins : List (Fin n)} {C : List (RevOp n)}
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (ha : a ∉ ins)
    (hq : C.all RevOp.qfree = true) (hw : C.all (RevOp.within (a :: ins)) = true)
    (hp : C.all (fun o => ins.all fun q => o.permeable q) = true)
    (hM : KeepsBits (a :: ins) M) :
    embedGate1 n a proj1 * ((listMatrix (revGates C))ᴴ * M * listMatrix (revGates C))
      * embedGate1 n a proj0 = 0 := by
  obtain ⟨D, P, hD, hP, hV⟩ := computes_of_check ha hq hw hp
  have hq' : ∀ o ∈ C, o.qfree = true := by simpa only [List.all_eq_true] using hq
  have hVs := listMatrix_inv_revGates hq'
  have hinv : (listMatrix (revGates C))ᴴ
      = listMatrix (revGates (C.reverse.flatMap RevOp.inv)) := by
    have h2 : listMatrix (revGates C) * (listMatrix (revGates C))ᴴ = 1 :=
      mul_eq_one_comm.mp (listMatrix_conjTranspose_mul _)
    calc (listMatrix (revGates C))ᴴ
        = (listMatrix (revGates (C.reverse.flatMap RevOp.inv)) * listMatrix (revGates C))
          * (listMatrix (revGates C))ᴴ := by rw [hVs, one_mul]
      _ = listMatrix (revGates (C.reverse.flatMap RevOp.inv)) := by
          rw [mul_assoc, h2, mul_one]
  have hP0 : PhaseOn [a] (embedGate1 n a proj0) :=
    phaseOn_embedGate1 List.mem_cons_self isDiagonal_proj0
  have hP1 : PhaseOn [a] (embedGate1 n a proj1) :=
    phaseOn_embedGate1 List.mem_cons_self isDiagonal_proj1
  have hMa : Commute M (embedGate1 n a proj0) :=
    (hP0.commute_of_keepsBits fun x y h q hq => hM x y h q
      (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)).symm
  obtain ⟨U₀, U₁, h₀, h₁, hU⟩ := eq_branchMatrix_of_commute hMa
  rw [hinv]
  exact (uncompute_ring hVs hV (hD.commute_of_keepsBits hM).symm
    ((hP.1.mono (List.subset_cons_self a ins)).commute_of_keepsBits hM).symm hU
    (CommOn.commute h₀ proj0) (CommOn.commute h₀ proj1) (CommOn.commute h₁ proj0)
    (CommOn.commute h₁ proj1) (CommOn.commute h₁ pauliX)
    (hP.1.commute_of_keepsBits
      (keepsBits_embedGate1 (fun q hq' h => by subst h; exact ha hq') _))
    (hP.1.commute hP0) (hP.1.commute hP1) hP.2
    (by rw [embedGate1_mul, proj0_mul_proj0]) (by rw [embedGate1_mul, proj1_mul_proj1])
    (by rw [embedGate1_mul, proj0_mul_proj1, embedGate1_map_zero])
    (by rw [embedGate1_mul, proj1_mul_proj0, embedGate1_map_zero])
    (pauliX_mul_proj0_embed a)).2

/-! ## Projectors and the cases of soundness -/

/-- A product of one diagonal idempotent Hermitian single-qubit operator over a list of qubits
    is the projector of a predicate of those qubits, and is Hermitian. -/
theorem isPred_prod_embedGate1 {G : Matrix (Fin 2) (Fin 2) ℂ} (hd : IsDiagonal G)
    (hGG : G * G = G) (hG : Gᴴ = G) (l : List (Fin n)) :
    IsPred l (l.map fun c => embedGate1 n c G).prod
      ∧ ((l.map fun c => embedGate1 n c G).prod)ᴴ = (l.map fun c => embedGate1 n c G).prod := by
  induction l with
  | nil => exact ⟨⟨phaseOn_one _, mul_one 1⟩, conjTranspose_one⟩
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have ha : PhaseOn (a :: l) (embedGate1 n a G) := phaseOn_embedGate1 List.mem_cons_self hd
    have hl := ih.1.1.mono (List.subset_cons_self a l)
    have hc := ha.commute hl
    have haa : embedGate1 n a G * embedGate1 n a G = embedGate1 n a G := by
      rw [embedGate1_mul, hGG]
    refine ⟨⟨ha.mul hl, ?_⟩, ?_⟩
    · exact IsIdempotentElem.mul_of_commute hc haa ih.1.2
    · rw [conjTranspose_mul, ih.2, embedGate1_conjTranspose, hG]
      exact hc.eq.symm

/-- The control projector is a Hermitian projector of a predicate of the register. -/
theorem isPred_ctrlProj {w : ℕ} (r : Reg n w) :
    IsPred (regQubits r) (ctrlProj r) ∧ (ctrlProj r)ᴴ = ctrlProj r :=
  isPred_prod_embedGate1 isDiagonal_proj1 proj1_mul_proj1
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]) _

/-- The clean projector is the product of the `|0⟩⟨0|` projectors of the pool. -/
theorem cleanProj_eq_prod (as : List (Fin n)) :
    cleanProj as = (as.map fun c => embedGate1 n c proj0).prod := by
  induction as with
  | nil => rw [cleanProj_nil, List.map_nil, List.prod_nil]
  | cons a as ih => rw [cleanProj_cons, ih, List.map_cons, List.prod_cons]

/-- The clean projector is a Hermitian projector of a predicate of the pool. -/
theorem isPred_cleanProj (as : List (Fin n)) :
    IsPred as (cleanProj as) ∧ (cleanProj as)ᴴ = cleanProj as := by
  rw [cleanProj_eq_prod]
  exact isPred_prod_embedGate1 isDiagonal_proj0 proj0_mul_proj0
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]) _

/-- The register projector is Hermitian. -/
theorem conjTranspose_regProj {w : ℕ} (r : Reg n w) (v : Fin (2 ^ w)) :
    (r.proj v)ᴴ = r.proj v := by
  rw [r.proj_eq_diagonal, diagonal_conjTranspose]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split <;> simp

/-- A matrix commuting with the operators on every register qubit commutes with every
    predicate of the register. -/
theorem commute_of_commOn_forall {S : List (Fin n)}
    {P M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hP : PhaseOn S P)
    (hM : ∀ q ∈ S, CommOn q M) : Commute P M :=
  hP.commute_of_keepsBits (keepsBits_of_forall fun q hq => keepsBits_of_commOn (hM q hq))

/-- The matrix `1 + P (D - 1)` is unitary for a unitary `D` and a Hermitian projector `P`
    commuting with it. -/
theorem one_add_mul_sub_one_mem_unitaryGroup {P D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hPP : P * P = P) (hPh : Pᴴ = P) (hc : Commute P D)
    (hD : D ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    1 + P * (D - 1) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hD' : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD
  have hc' : Commute P Dᴴ := by
    have := congrArg conjTranspose hc.eq
    rw [conjTranspose_mul, conjTranspose_mul, hPh] at this
    exact this.symm
  rw [Matrix.mem_unitaryGroup_iff']
  change (1 + P * (D - 1))ᴴ * (1 + P * (D - 1)) = 1
  have h1 : (1 + P * (D - 1))ᴴ = 1 + P * (Dᴴ - 1) := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_one, hPh, (hc'.sub_right (Commute.one_right P)).eq]
  have h2 : P * (Dᴴ - 1) * (P * (D - 1)) = P * ((Dᴴ - 1) * (D - 1)) := by
    rw [mul_assoc, ← mul_assoc (Dᴴ - 1), ← (hc'.sub_right (Commute.one_right P)).eq,
      mul_assoc, ← mul_assoc, hPP]
  have h3 : (Dᴴ - 1) + (D - 1) + (Dᴴ - 1) * (D - 1) = 0 := by
    rw [sub_mul, mul_sub, mul_sub, hD']
    simp only [mul_one, one_mul]
    abel
  rw [h1, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, h2]
  calc 1 + P * (D - 1) + (P * (Dᴴ - 1) + P * ((Dᴴ - 1) * (D - 1)))
      = 1 + P * ((Dᴴ - 1) + (D - 1) + (Dᴴ - 1) * (D - 1)) := by
        rw [mul_add, mul_add]; abel
    _ = 1 := by rw [h3, mul_zero, add_zero]

/-- The denotation of a well-typed program commutes with the clean projector of its pool. -/
theorem commute_den_cleanProj {anc : List (Fin n)} {p : QProg n} (h : WellTyped anc p) :
    Commute (den p) (cleanProj anc) :=
  commute_cleanProj fun a ha => commOn_den fun hmem => not_mem_pool_of_mem_fp h a hmem ha

/-- The inverse atoms of a qfree compute block have the adjoint of its matrix. -/
theorem listMatrix_inv_revGates_eq {c : List (RevOp n)} (hq : c.all RevOp.qfree = true) :
    listMatrix (revGates (c.reverse.flatMap RevOp.inv)) = (listMatrix (revGates c))ᴴ := by
  have h1 := listMatrix_inv_revGates (C := c) (List.all_eq_true.mp hq)
  have h2 : listMatrix (revGates c) * (listMatrix (revGates c))ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (listMatrix_unitary _)
  calc listMatrix (revGates (c.reverse.flatMap RevOp.inv))
      = listMatrix (revGates (c.reverse.flatMap RevOp.inv))
          * (listMatrix (revGates c) * (listMatrix (revGates c))ᴴ) := by rw [h2, mul_one]
    _ = (listMatrix (revGates c))ᴴ := by rw [← mul_assoc, h1, one_mul]

/-! ## Soundness of the elaboration -/

/-- The soundness invariant: on a clean pool the gate list acts as the denotation, and the
    denotation is unitary. -/
def Sound (anc : List (Fin n)) (p : QProg n) : Prop :=
  listMatrix (elabGates p anc) * cleanProj anc = den p * cleanProj anc
    ∧ den p ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ

/-- Soundness of `skip`. -/
theorem sound_skip (anc : List (Fin n)) : Sound anc (.skip : QProg n) := by
  simp [Sound, elabGates, den, listMatrix_nil]

/-- Soundness of a gate. -/
theorem sound_gate (anc : List (Fin n)) (g : Gate n) : Sound anc (.gate g) := by
  refine ⟨by simp [elabGates, den, listMatrix_cons, listMatrix_nil], ?_⟩
  exact (GateUnitarity.gateEmbedding_unitaryGroup g).2

/-- Soundness of an atom. -/
theorem sound_atom (anc : List (Fin n)) (o : RevOp n) : Sound anc (.atom o) := by
  simp [Sound, elabGates, den, listMatrix_unitary]

/-- Soundness of sequencing. -/
theorem sound_seq {anc : List (Fin n)} {p q : QProg n} (h : WellTyped anc (.seq p q))
    (hp : Sound anc p) (hq : Sound anc q) : Sound anc (.seq p q) := by
  have h' := h.2
  simp only [wt, Bool.and_eq_true] at h'
  have hc := commute_den_cleanProj (p := p) ⟨h.1, h'.1⟩
  refine ⟨?_, mul_mem hq.2 hp.2⟩
  change listMatrix (elabGates p anc ++ elabGates q anc) * cleanProj anc
    = den q * den p * cleanProj anc
  rw [listMatrix_append, mul_assoc, hp.1, hc.eq, ← mul_assoc, hq.1, mul_assoc, ← hc.eq,
    ← mul_assoc]

/-- Soundness of `control`: `listMatrix_andAncilla_conj` on the head of the pool. -/
theorem sound_control {w : ℕ} {r : Reg n w} {p : QProg n} {a : Fin n} {rest : List (Fin n)}
    (h : WellTyped (a :: rest) (.control r p)) (ih : Sound rest p) :
    Sound (a :: rest) (.control r p) := by
  have h' := h.2
  simp only [wt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hr, hap⟩, hp⟩ := h'
  have harest : a ∉ rest := (List.nodup_cons.mp h.1).1
  have hcs : ∀ c ∈ regQubits r, CommOn c (den p) := fun c hc => commOn_den (hr c hc).1
  have hcomm : Commute (embedGate1 n a proj0) (cleanProj rest) :=
    commute_cleanProj fun b hb => commOn_embedGate1 (fun e => harest (by rwa [e])) _
  have hL := listMatrix_andAncilla_conj (cs := regQubits r) (a := a) (U := elabGates p rest)
    (List.nodup_ofFn.mpr r.inj) (fun ha => (hr a ha).2 List.mem_cons_self)
    (fun g hg => ⟨avoids_elabGates p rest hp hap harest g hg,
      fun c hc => avoids_elabGates p rest hp (hr c hc).1
        (fun hm => (hr c hc).2 (List.mem_cons_of_mem a hm)) g hg⟩)
  have hP := isPred_ctrlProj r
  refine ⟨?_, ?_⟩
  · change listMatrix (ancillaCtrlGates (mctrlGates (regQubits r) (Gate.X a)) a
        (elabGates p rest)) * cleanProj (a :: rest)
      = mctrlMatrix (regQubits r) (den p) * cleanProj (a :: rest)
    have key : mctrlMatrix (regQubits r) (listMatrix (elabGates p rest)) * cleanProj rest
        = mctrlMatrix (regQubits r) (den p) * cleanProj rest := by
      simp only [mctrlMatrix_eq, add_mul, mul_assoc, sub_mul, ih.1]
    rw [cleanProj_cons, ← mul_assoc, hL, mul_assoc, hcomm.eq, ← mul_assoc, key, mul_assoc]
  · change mctrlMatrix (regQubits r) (den p) ∈ _
    rw [mctrlMatrix_eq]
    exact one_add_mul_sub_one_mem_unitaryGroup hP.1.2 hP.2
      (commute_of_commOn_forall hP.1.1 hcs) ih.2

/-- Soundness of `withEq`: `Reg.listMatrix_withEq` on the head of the pool. -/
theorem sound_withEq {w : ℕ} {r : Reg n w} {v : Fin (2 ^ w)} {p : QProg n} {a : Fin n}
    {rest : List (Fin n)} (h : WellTyped (a :: rest) (.withEq r v p)) (ih : Sound rest p) :
    Sound (a :: rest) (.withEq r v p) := by
  have h' := h.2
  simp only [wt, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨hr, hap⟩, hp⟩ := h'
  have harest : a ∉ rest := (List.nodup_cons.mp h.1).1
  have hmem : ∀ i, r.q i ∈ regQubits r := fun i => List.mem_ofFn.mpr ⟨i, rfl⟩
  have hcs : ∀ c ∈ regQubits r, CommOn c (den p) := fun c hc => commOn_den (hr c hc).1
  have hcomm : Commute (embedGate1 n a proj0) (cleanProj rest) :=
    commute_cleanProj fun b hb => commOn_embedGate1 (fun e => harest (by rwa [e])) _
  have hL := r.listMatrix_withEq (v := v) (a := a) (body := elabGates p rest)
    (by
      rintro ⟨i, hi⟩
      exact (hr _ (hmem i)).2 (hi ▸ List.mem_cons_self))
    (fun g hg => ⟨avoids_elabGates p rest hp hap harest g hg,
      fun i => avoids_elabGates p rest hp (hr _ (hmem i)).1
        (fun hm => (hr _ (hmem i)).2 (List.mem_cons_of_mem a hm)) g hg⟩)
  have hP := r.isPred_proj v
  refine ⟨?_, ?_⟩
  · change listMatrix (r.withEq v a (elabGates p rest)) * cleanProj (a :: rest)
      = (1 + r.proj v * (den p - 1)) * cleanProj (a :: rest)
    have key : (1 + r.proj v * (listMatrix (elabGates p rest) - 1)) * cleanProj rest
        = (1 + r.proj v * (den p - 1)) * cleanProj rest := by
      simp only [add_mul, mul_assoc, sub_mul, ih.1]
    rw [cleanProj_cons, ← mul_assoc, hL, mul_assoc, hcomm.eq, ← mul_assoc, key, mul_assoc]
  · exact one_add_mul_sub_one_mem_unitaryGroup hP.2 (conjTranspose_regProj r v)
      (commute_of_commOn_forall hP.1 hcs) ih.2

/-- Soundness of `invert`. -/
theorem sound_invert {anc : List (Fin n)} {p : QProg n} (h : WellTyped anc p)
    (ih : Sound anc p) : Sound anc (.invert p) := by
  refine ⟨?_, Unitary.star_mem ih.2⟩
  change listMatrix (invGates (elabGates p anc)) * cleanProj anc = (den p)ᴴ * cleanProj anc
  rw [listMatrix_invGates]
  exact conjTranspose_mul_of_mul_eq (listMatrix_unitary _) ih.2 (commute_den_cleanProj h) ih.1

/-- The gate list `U ++ V ++ invGates U` acts on the range of `P` as `Duᴴ * Dv * Du`, when `U`
    and `V` act there as `Du` and `Dv`, both commute with `P`, and `Du` is unitary. -/
theorem listMatrix_conjugate_mul {U V : List (Gate n)}
    {Du Dv P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hDu : Du ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (cu : Commute Du P) (cv : Commute Dv P)
    (hu : listMatrix U * P = Du * P) (hv : listMatrix V * P = Dv * P) :
    listMatrix (U ++ V ++ invGates U) * P = Duᴴ * Dv * Du * P := by
  have hinv := conjTranspose_mul_of_mul_eq (listMatrix_unitary _) hDu cu hu
  have h1 : listMatrix V * (listMatrix U * P) = P * (Dv * Du) := by
    rw [hu, cu.eq, ← mul_assoc, hv, cv.eq, mul_assoc]
  rw [listMatrix_append, listMatrix_append, listMatrix_invGates, mul_assoc, mul_assoc, h1,
    ← mul_assoc, hinv, mul_assoc, ← (cv.mul_left cu).eq]
  simp only [mul_assoc]

/-- Soundness of `compute` over any gate list `U` that acts as the denotation of the use
    block on the pool without the scratch qubit: the semantic uncomputation theorem and the
    compression. The hypotheses are the conjuncts of the typing judgement at `compute`, with
    the permeability of the use block as `KeepsBits`. -/
theorem sound_compute_of {w : ℕ} {a : Fin n} {ins : Reg n w} {c : List (RevOp n)}
    {u : QProg n} {anc : List (Fin n)} {U : List (Gate n)} (hnd : anc.Nodup) (ha : a ∈ anc)
    (hains : a ∉ regQubits ins) (hins : (regQubits ins).all (fun q => decide (q ∉ anc)) = true)
    (hq : c.all RevOp.qfree = true) (hw : c.all (RevOp.within (a :: regQubits ins)) = true)
    (hp : c.all (fun o => (regQubits ins).all fun q => o.permeable q) = true)
    (hKB : KeepsBits (a :: regQubits ins) (den u))
    (hU : listMatrix U * cleanProj (anc.erase a) = den u * cleanProj (anc.erase a))
    (hD : den u ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    listMatrix (revGates c ++ U ++ revGates (c.reverse.flatMap RevOp.inv)) * cleanProj anc
        = den (.compute a ins c u) * cleanProj anc
      ∧ den (.compute a ins c u) ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have h10 := proj1_conj_proj0_of_check hains hq hw hp hKB
  have hinv := listMatrix_inv_revGates_eq (c := c) hq
  have hCP : Commute (listMatrix (revGates c)) (cleanProj (anc.erase a)) := by
    refine commute_cleanProj fun b hb => commOn_listMatrix fun g hg => ?_
    obtain ⟨hba, hbanc⟩ := (List.Nodup.mem_erase_iff hnd).mp hb
    obtain ⟨o, ho, hgo⟩ := List.mem_flatMap.mp hg
    refine avoids_gates_of_not_mem_atomSupport (fun hbs => ?_) g hgo
    have := atomSupport_subset_of_within (List.all_eq_true.mp hw o ho) b hbs
    exact of_decide_eq_true (List.all_eq_true.mp hins b
      ((List.mem_cons.mp this).resolve_left hba)) hbanc
  have hcomm : Commute (embedGate1 n a proj0) (cleanProj (anc.erase a)) :=
    commute_cleanProj fun b hb => commOn_embedGate1
      (fun e => (List.Nodup.mem_erase_iff hnd).mp hb |>.1 e.symm) _
  refine ⟨?_, compress_mem_unitaryGroup
    (mul_mem (mul_mem (Unitary.star_mem (listMatrix_unitary _)) hD) (listMatrix_unitary _)) h10⟩
  change _ = compress a ((listMatrix (revGates c))ᴴ * den u * listMatrix (revGates c))
    * cleanProj anc
  have key : (listMatrix (revGates c))ᴴ * listMatrix U * listMatrix (revGates c)
        * (cleanProj (anc.erase a) * embedGate1 n a proj0)
      = (listMatrix (revGates c))ᴴ * den u * listMatrix (revGates c)
        * (cleanProj (anc.erase a) * embedGate1 n a proj0) := by
    simp only [mul_assoc]
    rw [← mul_assoc (listMatrix (revGates c)) (cleanProj _), hCP.eq, mul_assoc,
      ← mul_assoc (listMatrix U), hU, mul_assoc]
  rw [listMatrix_append, listMatrix_append, hinv, ← mul_assoc, cleanProj_erase ha hnd,
    hcomm.eq, key, ← hcomm.eq, ← mul_assoc, mul_proj0_eq_compress h10, mul_assoc]

/-- Soundness of `conjugate`. -/
theorem sound_conjugate {anc : List (Fin n)} {u v : QProg n} (h : WellTyped anc (.conjugate u v))
    (hu : Sound anc u) (hv : Sound anc v) : Sound anc (.conjugate u v) := by
  have h' := h.2
  simp only [wt, Bool.and_eq_true] at h'
  exact ⟨listMatrix_conjugate_mul hu.2 (commute_den_cleanProj (p := u) ⟨h.1, h'.1⟩)
      (commute_den_cleanProj (p := v) ⟨h.1, h'.2⟩) hu.1 hv.1,
    mul_mem (mul_mem (Unitary.star_mem hu.2) hv.2) hu.2⟩

/-- Soundness of `compute`: the semantic uncomputation theorem and the compression. -/
theorem sound_compute {w : ℕ} {a : Fin n} {ins : Reg n w} {c : List (RevOp n)} {u : QProg n}
    {anc : List (Fin n)} (h : WellTyped anc (.compute a ins c u))
    (ih : Sound (anc.erase a) u) : Sound anc (.compute a ins c u) := by
  have h' := h.2
  simp only [wt, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨ha, hains⟩, hins⟩, hq⟩, hw⟩, hp⟩, hperm⟩, hu⟩ := h'
  exact sound_compute_of h.1 ha hains hins hq hw hp (keepsBits_of_forall fun q hq' =>
    keepsBits_den_of_perm ⟨h.1.erase a, hu⟩ (List.all_eq_true.mp hperm q hq')) ih.1 ih.2

/-- **Soundness of the elaboration.** For a well-typed program, on a clean pool the gate
    list of the elaboration acts as the denotation, and the denotation is unitary. -/
theorem elab_sound : ∀ (p : QProg n) (anc : List (Fin n)), WellTyped anc p → Sound anc p := by
  intro p
  induction p with
  | skip => intro anc _; exact sound_skip anc
  | gate g => intro anc _; exact sound_gate anc g
  | atom o => intro anc _; exact sound_atom anc o
  | seq p q ihp ihq =>
    intro anc h
    have h' := h.2
    simp only [wt, Bool.and_eq_true] at h'
    exact sound_seq h (ihp anc ⟨h.1, h'.1⟩) (ihq anc ⟨h.1, h'.2⟩)
  | control r p ih =>
    intro anc h
    cases anc with
    | nil => exact absurd h.2 (by simp [wt])
    | cons a rest =>
      have h' := h.2
      simp only [wt, Bool.and_eq_true] at h'
      exact sound_control h (ih rest ⟨(List.nodup_cons.mp h.1).2, h'.2⟩)
  | withEq r v p ih =>
    intro anc h
    cases anc with
    | nil => exact absurd h.2 (by simp [wt])
    | cons a rest =>
      have h' := h.2
      simp only [wt, Bool.and_eq_true] at h'
      exact sound_withEq h (ih rest ⟨(List.nodup_cons.mp h.1).2, h'.2⟩)
  | invert p ih =>
    intro anc h
    exact sound_invert ⟨h.1, h.2⟩ (ih anc ⟨h.1, h.2⟩)
  | conjugate u v ihu ihv =>
    intro anc h
    have h' := h.2
    simp only [wt, Bool.and_eq_true] at h'
    exact sound_conjugate h (ihu anc ⟨h.1, h'.1⟩) (ihv anc ⟨h.1, h'.2⟩)
  | compute a ins c u ih =>
    intro anc h
    have h' := h.2
    simp only [wt, Bool.and_eq_true] at h'
    exact sound_compute h (ih (anc.erase a) ⟨h.1.erase a, h'.2⟩)

/-- **Soundness at XQPL.** The unitary of the elaborated XQPL program of a well-typed
    program acts on a clean pool as the denotation. -/
theorem unitary_toXQPL_sound {Ops : Type} [OpGateList Ops n] {anc : List (Fin n)}
    {p : QProg n} (h : WellTyped anc p) :
    (toXQPL anc p : XQPL Ops n Unit).unitary (isMeasFree_toXQPL anc p) * cleanProj anc
      = den p * cleanProj anc := by
  rw [unitary_toXQPL]
  exact (elab_sound p anc h).1

/-- **The pool is returned clean.** The elaboration of a well-typed program maps the clean
    pool into the clean pool. -/
theorem cleanProj_elab {anc : List (Fin n)} {p : QProg n} (h : WellTyped anc p) :
    cleanProj anc * listMatrix (elabGates p anc) * cleanProj anc
      = listMatrix (elabGates p anc) * cleanProj anc := by
  rw [mul_assoc, (elab_sound p anc h).1, (commute_den_cleanProj h).eq, ← mul_assoc,
    (isPred_cleanProj anc).1.2]

end

/-! ## Small instances of the typing judgement

Basis-state runs of elaborated gate lists over `X` and `CNOT`: accepted programs return
the pool clean on every input, and each rejected program leaves it dirty on some input. -/

/-- One step of the basis-state run; `none` outside `X` and `CNOT`. -/
def simGate : Gate n → (Fin n → Bool) → Option (Fin n → Bool)
  | .X i, s => some (Function.update s i (!s i))
  | .CNOT c t, s => some (Function.update s t (xor (s t) (s c)))
  | _, _ => none

/-- The basis-state run of a gate list. -/
def simGates (l : List (Gate n)) (s : Fin n → Bool) : Option (Fin n → Bool) :=
  l.foldlM (fun s g => simGate g s) s

/-- The register of one qubit. -/
def qreg1 (q : Fin n) : Reg n 1 := ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

/-- The state of three qubits with bits `b₀`, `b₁`, `b₂`. -/
def st3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool := ![b₀, b₁, b₂]

/-- Accepted: `control` of `X 1` on qubit `0`, pool `[2]`. -/
def exControl : QProg 3 := .control (qreg1 0) (.gate (.X 1))

/-- Accepted: compute `2 := 0`, use `CNOT 2 1` as an atom, uncompute. -/
def exCompute : QProg 3 := .compute 2 (qreg1 0) [.mcx [0] 2] (.atom (.mcx [2] 1))

/-- Rejected (permeability on the scratch qubit): the use block flips the scratch qubit. -/
def badScratch : QProg 3 := .compute 2 (qreg1 0) [.mcx [0] 2] (.gate (.X 2))

/-- Rejected (permeability on the inputs): the use block flips the input. -/
def badInput : QProg 3 := .compute 2 (qreg1 0) [.mcx [0] 2] (.gate (.X 0))

/-- Rejected (disjointness): the body of `control` flips the control qubit. -/
def badControl : QProg 3 := .control (qreg1 0) (.gate (.X 0))

/-- Rejected (qfree): the compute block is a Hadamard. -/
def badQfree : QProg 3 := .compute 2 (qreg1 0) [.gate (.H 2)] (.gate (.Z 2))

example : WellTyped [2] exControl := by decide
example : WellTyped [2] exCompute := by decide
example : ¬ WellTyped [2] badScratch := by decide
example : ¬ WellTyped [2] badInput := by decide
example : ¬ WellTyped [2] badControl := by decide
example : ¬ WellTyped [2] badQfree := by decide

example : ∀ b₀ b₁, (simGates (elabGates exControl [2]) (st3 b₀ b₁ false)).map (· 2)
    = some false := by decide
example : ∀ b₀ b₁, (simGates (elabGates exCompute [2]) (st3 b₀ b₁ false)).map (· 2)
    = some false := by decide
example : (simGates (elabGates badScratch [2]) (st3 false false false)).map (· 2)
    = some true := by decide
example : (simGates (elabGates badInput [2]) (st3 false false false)).map (· 2)
    = some true := by decide
example : (simGates (elabGates badControl [2]) (st3 true false false)).map (· 2)
    = some true := by decide

end CatCrypt.Quantum.QrispLang
