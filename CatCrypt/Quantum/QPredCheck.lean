/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredSat
public import CatCrypt.Quantum.QPL

/-!
# Deciding entailment of quantum predicate formulas

The exact matrix of a Clifford+T quantum predicate formula over the cyclotomic field
`Z8 = Q(ζ)`, ζ = e^{iπ/4}, and the entailment check obtained by running the exact positivity
test `psdCheck` on the difference of two such matrices.

Scalars of `QPred` are real numbers, so a formula is evaluated only when its scalars are
rational: `QPredQ n` is the sublanguage of `QPred n` with rational scalars, embedded by
`QPredQ.toQPred`. The gates `Rz` and `RzQ` have no entry in `Z8` and evaluate to `none`.

## Main definitions

* `QPredQ n`, `QPredQ.toQPred` — formulas with rational scalars and their embedding into `QPred`.
* `embed1Z8`, `embed2Z8`, `gateZ8` — the matrices of one- and two-qubit gates over `Z8`,
  built by the index formulas of `embedGate1` and `embedGate2`.
* `evalZ8` — the exact matrix of a formula, `none` when a gate is `Rz` or `RzQ`.
* `tab`, `mulZ`, `psdElimT` — tabulated matrices, the product that skips zero factors, and
  the elimination of `psdCheck` with tabulated Schur complements; each equals the plain operation.
* `checkEntails` — the Hermitian test and `psdElimT` on the matrix of the difference, that is
  `psdCheck` of it.
* `wpQ` — the syntactic weakest precondition of a `QPL` program, a `QPred`.

## Main results

* `toQPred_injective` — the embedding of `QPredQ` into `QPred`.
* `evalZ8_sound` — `evalZ8 A = some M` gives `toC M = denote A.toQPred`.
* `entails_of_checkEntails` — `checkEntails A B = true` gives `Entails A.toQPred B.toQPred`.
* `equiv_bell_sum_two`, `entails_bellPlus_parity_two`, `entails_parity_Iq_two` — Example 4.1
  of the paper on two qubits, by `decide +kernel`.
* `entails_grover_two` — one Grover iteration on two qubits.
* `denote_wpQ_gate`, `denote_wpQ_meas`, `denote_wpQ_ret`, `denote_wpQ_fail` — the clauses of
  `wpQPL` on matrices.
* `entails_prepareBell_parity` — the Bell parity predicate is implied by `|00⟩⟨00|` before
  `prepareBell`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum CatCrypt.Quantum.QPredSat CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.Programs.Qubit CatCrypt.Quantum.QPL

namespace CatCrypt.Quantum.QPredCheck

variable {n : ℕ}

/-! ## Matrices over Z8 -/

/-- Matrices on the full register of `n` qubits with entries in `Z8`. -/
abbrev MatZ (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) Z8

/-- Unfolding lemma of `toC`: the entrywise image under `Z8.toComplex`. -/
theorem toC_eq_mapMatrix {k : ℕ} (T : Matrix (Fin k) (Fin k) Z8) :
    toC T = Z8.toComplex.mapMatrix T := rfl

/-- `toC` preserves sums. -/
theorem toC_add {k : ℕ} (S T : Matrix (Fin k) (Fin k) Z8) : toC (S + T) = toC S + toC T := by
  simp only [toC_eq_mapMatrix, map_add]

/-- `toC` preserves products. -/
theorem toC_mul {k : ℕ} (S T : Matrix (Fin k) (Fin k) Z8) : toC (S * T) = toC S * toC T := by
  simp only [toC_eq_mapMatrix, map_mul]

/-- `toC` preserves the identity matrix. -/
theorem toC_one {k : ℕ} : toC (1 : Matrix (Fin k) (Fin k) Z8) = 1 := by
  simp only [toC_eq_mapMatrix, map_one]

/-- Scaling every entry by a rational constant. -/
def scaleZ8 {k : ℕ} (c : ℚ) (M : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 :=
  M.map fun x => Z8.ofRat c * x

/-- The image of a rational constant of `Z8` is the corresponding complex number. -/
theorem toComplex_ofRat (c : ℚ) : Z8.toComplex (Z8.ofRat c) = ((c : ℝ) : ℂ) := by
  simp [Z8.toComplex_apply, Z8.toComplexFun, Z8.ofRat]

/-- `toC` of a scaled matrix. -/
theorem toC_scaleZ8 {k : ℕ} (c : ℚ) (M : Matrix (Fin k) (Fin k) Z8) :
    toC (scaleZ8 c M) = ((c : ℝ) : ℂ) • toC M := by
  ext i j
  simp [toC, scaleZ8, toComplex_ofRat]

/-- The conjugate transpose of a matrix over `Z8`. -/
def adjZ8 {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 :=
  Matrix.of fun i j => Z8.conj (M j i)

/-- `toC` of the conjugate transpose is the conjugate transpose of `toC`. -/
theorem toC_adjZ8 {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) : toC (adjZ8 M) = (toC M)ᴴ := by
  ext i j
  simp [toC, adjZ8, Z8.toComplex_conj]

/-- Tabulation of a matrix: each entry is computed once and stored in a list of lists, so that
    later products read stored entries instead of recomputing the expression that defines them. -/
def tab {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 :=
  let l : List (List Z8) := (List.finRange k).map fun i => (List.finRange k).map fun j => M i j
  Matrix.of fun i j => (l.getD i.val []).getD j.val 0

/-- Tabulation does not change the matrix. -/
theorem tab_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) : tab M = M := by
  refine Matrix.ext fun i j => ?_
  simp [tab]

/-- The matrix product, with the sum over the inner index taken along `List.finRange` and the
    products with a zero left factor skipped. -/
def mulZ {k : ℕ} (A B : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 :=
  Matrix.of fun i j =>
    (List.finRange k).foldr (fun l acc => if A i l = 0 then acc else A i l * B l j + acc) 0

/-- `mulZ` is the matrix product. -/
theorem mulZ_eq {k : ℕ} (A B : Matrix (Fin k) (Fin k) Z8) : mulZ A B = A * B := by
  refine Matrix.ext fun i j => ?_
  simp only [mulZ, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_def]
  generalize List.finRange k = l
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [h, zero_mul, zero_add]; exact ih
    · rw [ih]

/-- The conjugation `L * M * R`, tabulated after each product. -/
def conj3 {k : ℕ} (L M R : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 :=
  tab (mulZ (tab (mulZ L M)) R)

/-- Tabulation and `mulZ` do not change the conjugation. -/
theorem conj3_eq {k : ℕ} (L M R : Matrix (Fin k) (Fin k) Z8) : conj3 L M R = L * M * R := by
  simp only [conj3, tab_eq, mulZ_eq]

/-! ## Embedding of gates -/

/-- A one-qubit matrix `G` on qubit `i` of `n`, by the index formula of `embedGate1`. -/
def embed1Z8 (n : ℕ) (i : Fin n) (G : Matrix (Fin 2) (Fin 2) Z8) : MatZ n :=
  Matrix.of fun r c =>
    if r.val / 2 ^ (n - 1 - i.val + 1) = c.val / 2 ^ (n - 1 - i.val + 1) ∧
        r.val % 2 ^ (n - 1 - i.val) = c.val % 2 ^ (n - 1 - i.val) then
      G ⟨r.val / 2 ^ (n - 1 - i.val) % 2, Nat.mod_lt _ (by omega)⟩
        ⟨c.val / 2 ^ (n - 1 - i.val) % 2, Nat.mod_lt _ (by omega)⟩
    else 0

/-- The index formula of `embed1Z8` is that of `embedGate1`: entrywise equality of the images. -/
theorem toC_embed1Z8 (i : Fin n) (G : Matrix (Fin 2) (Fin 2) Z8) :
    toC (embed1Z8 n i G) = embedGate1 n i (G.map Z8.toComplex) := by
  ext r c
  simp only [toC, embed1Z8, embedGate1, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- A two-qubit matrix `G` on qubits `i` and `j`, by the index formula of `embedGate2`. -/
def embed2Z8 (n : ℕ) (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) Z8) : MatZ n :=
  Matrix.of fun r c =>
    let r_val := r.val
    let c_val := c.val
    let bit (v : ℕ) (k : Fin n) : Fin 2 :=
      ⟨(v / (2 ^ (n - 1 - k.val))) % 2, Nat.mod_lt _ (by omega)⟩
    let r_i := bit r_val i
    let r_j := bit r_val j
    let c_i := bit c_val i
    let c_j := bit c_val j
    let other_bits_match :=
      ∀ k : Fin n, k ≠ i → k ≠ j → bit r_val k = bit c_val k
    let r_2q : Fin 4 := ⟨r_i.val * 2 + r_j.val, by omega⟩
    let c_2q : Fin 4 := ⟨c_i.val * 2 + c_j.val, by omega⟩
    if other_bits_match then G r_2q c_2q else 0

/-- The index formula of `embed2Z8` is that of `embedGate2`: entrywise equality of the images. -/
theorem toC_embed2Z8 (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) Z8) (h : i ≠ j) :
    toC (embed2Z8 n i j G) = embedGate2 n i j (G.map Z8.toComplex) h := by
  ext r c
  simp only [toC, embed2Z8, embedGate2, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-! ## Gate matrices over Z8 -/

/-- A one-qubit matrix from its four entries. -/
def mat2 (a b c d : Z8) : Matrix (Fin 2) (Fin 2) Z8 := Matrix.of ![![a, b], ![c, d]]

/-- `1/√2 = (ζ - ζ³) / 2`, the entry of the Hadamard gate up to sign. -/
def invSqrt2 : Z8 := ⟨0, 1 / 2, 0, -1 / 2⟩

/-- The Hadamard gate over `Z8`. -/
def hadamardZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 invSqrt2 invSqrt2 invSqrt2 (-invSqrt2)

/-- The Pauli X gate over `Z8`. -/
def pauliXZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 0 1 1 0

/-- The Pauli Y gate over `Z8`, with `i = ζ²`. -/
def pauliYZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 0 (-⟨0, 0, 1, 0⟩) ⟨0, 0, 1, 0⟩ 0

/-- The Pauli Z gate over `Z8`. -/
def pauliZZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 1 0 0 (-1)

/-- The phase gate S over `Z8`: `diag(1, ζ²)`. -/
def phaseSZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 1 0 0 ⟨0, 0, 1, 0⟩

/-- The T gate over `Z8`: `diag(1, ζ)`. -/
def tGateZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 1 0 0 Z8.zeta

/-- The T-dagger gate over `Z8`: `diag(1, ζ⁻¹)`. -/
def tDaggerZ : Matrix (Fin 2) (Fin 2) Z8 := mat2 1 0 0 (Z8.conj Z8.zeta)

/-- The CNOT gate over `Z8`. -/
def cnotZ : Matrix (Fin 4) (Fin 4) Z8 :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

/-- The controlled-Z gate over `Z8`. -/
def czZ : Matrix (Fin 4) (Fin 4) Z8 :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]

/-- The projector `|0⟩⟨0|` over `Z8`. -/
def proj0Z : Matrix (Fin 2) (Fin 2) Z8 := mat2 1 0 0 0

/-- The projector `|1⟩⟨1|` over `Z8`. -/
def proj1Z : Matrix (Fin 2) (Fin 2) Z8 := mat2 0 0 0 1

/-- The outcome projector of a measurement over `Z8`. -/
def projBZ (m : Bool) : Matrix (Fin 2) (Fin 2) Z8 := if m then proj1Z else proj0Z

/-- The matrix unit `|i⟩⟨j|` over `Z8`. -/
def ketZ (i j : Bool) : Matrix (Fin 2) (Fin 2) Z8 :=
  Matrix.of fun a b => if a = (if i then 1 else 0) ∧ b = (if j then 1 else 0) then 1 else 0

lemma toComplex_zeta : Z8.toComplex Z8.zeta = zetaC := by
  simp [Z8.toComplex_apply, Z8.toComplexFun, Z8.zeta]

lemma toComplex_I : Z8.toComplex ⟨0, 0, 1, 0⟩ = Complex.I := by
  simp [Z8.toComplex_apply, Z8.toComplexFun, zetaC_sq]

lemma toComplex_invSqrt2 : Z8.toComplex invSqrt2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  have h := sqrt_two_mul_self
  have hs : 0 < Real.sqrt 2 := by positivity
  apply Complex.ext
  · simp only [Z8.toComplex_re, invSqrt2, Complex.ofReal_re]
    push_cast
    field_simp
    nlinarith [h]
  · simp only [Z8.toComplex_im, invSqrt2, Complex.ofReal_im]
    push_cast
    ring

lemma toComplex_conj_zeta :
    Z8.toComplex (Z8.conj Z8.zeta) = Complex.exp (-Complex.I * ↑(Real.pi / 4)) := by
  rw [Z8.toComplex_conj, toComplex_zeta, zetaC_eq_exp]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
  ring

lemma hadamardZ_map : hadamardZ.map Z8.toComplex = hadamard := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hadamardZ, mat2, hadamard, toComplex_invSqrt2]

lemma pauliXZ_map : pauliXZ.map Z8.toComplex = pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliXZ, mat2, pauliX]

lemma pauliYZ_map : pauliYZ.map Z8.toComplex = pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliYZ, mat2, pauliY, toComplex_I]

lemma pauliZZ_map : pauliZZ.map Z8.toComplex = pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZZ, mat2, pauliZ]

lemma phaseSZ_map : phaseSZ.map Z8.toComplex = phaseS := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [phaseSZ, mat2, phaseS, toComplex_I]

lemma tGateZ_map : tGateZ.map Z8.toComplex = tGate := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tGateZ, mat2, tGate, toComplex_zeta, zetaC_eq_exp, mul_comm]

lemma tDaggerZ_map : tDaggerZ.map Z8.toComplex = tDaggerGate := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tDaggerZ, mat2, tDaggerGate, toComplex_conj_zeta]

lemma cnotZ_map : cnotZ.map Z8.toComplex = cnot := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cnotZ, cnot]

lemma czZ_map : czZ.map Z8.toComplex = czGate := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [czZ, czGate]

lemma projBZ_map (m : Bool) : (projBZ m).map Z8.toComplex = QPred.projB m := by
  cases m <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [projBZ, proj0Z, proj1Z, mat2, QPred.projB, proj0, proj1]

lemma ketZ_map (i j : Bool) : (ketZ i j).map Z8.toComplex = QPred.ket i j := by
  cases i <;> cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ketZ, QPred.ket]

/-- The matrix of a gate over `Z8`; `none` for the rotations `Rz` and `RzQ`. -/
def gateZ8 : Gate n → Option (MatZ n)
  | .H i => some (embed1Z8 n i hadamardZ)
  | .X i => some (embed1Z8 n i pauliXZ)
  | .Y i => some (embed1Z8 n i pauliYZ)
  | .Z i => some (embed1Z8 n i pauliZZ)
  | .T i => some (embed1Z8 n i tGateZ)
  | .Tdg i => some (embed1Z8 n i tDaggerZ)
  | .S i => some (embed1Z8 n i phaseSZ)
  | .CNOT i j => some (if i = j then 1 else embed2Z8 n i j cnotZ)
  | .CZ i j => some (if i = j then 1 else embed2Z8 n i j czZ)
  | .Rz _ _ => none
  | .RzQ _ _ => none

/-- A gate with a matrix over `Z8` has the matrix `gateEmbedding`. -/
theorem gateZ8_sound (g : Gate n) (G : MatZ n) (h : gateZ8 g = some G) :
    toC G = gateEmbedding g := by
  cases g <;> simp only [gateZ8, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [gateEmbedding, toC_embed1Z8, hadamardZ_map, pauliXZ_map, pauliYZ_map,
      pauliZZ_map, phaseSZ_map, tGateZ_map, tDaggerZ_map]
  · split_ifs with hij
    · simp [toC_one]
    · simp [toC_embed2Z8 _ _ _ hij, cnotZ_map]
  · split_ifs with hij
    · simp [toC_one]
    · simp [toC_embed2Z8 _ _ _ hij, czZ_map]

/-! ## Formulas with rational scalars -/

/-- Quantum predicate formulas with rational scalars: the syntax of `QPred` with `smul` over
    `ℚ`. -/
inductive QPredQ (n : ℕ) : Type where
  | zero : Fin n → QPredQ n
  | one : Fin n → QPredQ n
  | smul : ℚ → QPredQ n → QPredQ n
  | add : QPredQ n → QPredQ n → QPredQ n
  | tensor : QPredQ n → QPredQ n → QPredQ n
  | shift : Bool → Bool → Fin n → QPredQ n → QPredQ n
  | gate : Gate n → QPredQ n → QPredQ n
  | meas : Bool → Fin n → QPredQ n → QPredQ n

namespace QPredQ

/-- The embedding of rational-scalar formulas into `QPred`. -/
def toQPred : QPredQ n → QPred n
  | zero q => .zero q
  | one q => .one q
  | smul c A => .smul (c : ℝ) A.toQPred
  | add A B => .add A.toQPred B.toQPred
  | tensor A B => .tensor A.toQPred B.toQPred
  | shift i j q A => .shift i j q A.toQPred
  | gate g A => .gate g A.toQPred
  | meas m q A => .meas m q A.toQPred

/-- The difference `A - B`. -/
def sub (A B : QPredQ n) : QPredQ n := add A (smul (-1) B)

/-- The embedding commutes with the difference. -/
theorem toQPred_sub (A B : QPredQ n) : (sub A B).toQPred = QPred.sub A.toQPred B.toQPred := by
  simp [sub, toQPred, QPred.sub]

/-- The embedding of `QPredQ` into `QPred` is injective. -/
theorem toQPred_injective : Function.Injective (toQPred : QPredQ n → QPred n) := by
  intro A
  induction A with
  | zero q => intro B h; cases B <;> simp_all [toQPred]
  | one q => intro B h; cases B <;> simp_all [toQPred]
  | smul c A ih => intro B h; cases B <;> simp_all [toQPred]; grind
  | add A B ihA ihB => intro C h; cases C <;> simp_all [toQPred]; grind
  | tensor A B ihA ihB => intro C h; cases C <;> simp_all [toQPred]; grind
  | shift i j q A ih => intro B h; cases B <;> simp_all [toQPred]; grind
  | gate g A ih => intro B h; cases B <;> simp_all [toQPred]; grind
  | meas m q A ih => intro B h; cases B <;> simp_all [toQPred]; grind

/-- A nomial as a formula with rational scalars. -/
def ofNomial : QPred.Nomial n → QPredQ n
  | .zero q => zero q
  | .one q => one q
  | .shift i j q N => shift i j q (ofNomial N)
  | .tensor N M => tensor (ofNomial N) (ofNomial M)
  | .gate g N => gate g (ofNomial N)
  | .meas m q N => meas m q (ofNomial N)

/-- The embedding of `ofNomial N` is the formula of `N`. -/
theorem toQPred_ofNomial : ∀ N : QPred.Nomial n, (ofNomial N).toQPred = N.toQPred
  | .zero q => rfl
  | .one q => rfl
  | .shift i j q N => by simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N]
  | .tensor N M => by
    simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N, toQPred_ofNomial M]
  | .gate g N => by simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N]
  | .meas m q N => by simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N]

end QPredQ

/-! ## Exact evaluation -/

/-- The exact matrix of a formula over `Z8`, `none` when a gate is `Rz` or `RzQ`. -/
def evalZ8 : QPredQ n → Option (MatZ n)
  | .zero q => some (embed1Z8 n q proj0Z)
  | .one q => some (embed1Z8 n q proj1Z)
  | .smul c A => (evalZ8 A).map fun M => tab (scaleZ8 c M)
  | .add A B => (evalZ8 A).bind fun M => (evalZ8 B).map fun N => tab (M + N)
  | .tensor A B => (evalZ8 A).bind fun M => (evalZ8 B).map fun N => tab (mulZ M N)
  | .shift i j q A =>
    (evalZ8 A).map fun M => conj3 (embed1Z8 n q (ketZ i j)) M (embed1Z8 n q (ketZ j i))
  | .gate g A => (gateZ8 g).bind fun G => (evalZ8 A).map fun M => conj3 (adjZ8 G) M G
  | .meas m q A =>
    (evalZ8 A).map fun M => conj3 (embed1Z8 n q (projBZ m)) M (embed1Z8 n q (projBZ m))

/-- **Soundness of the exact evaluation**: the complex matrix of `evalZ8 A` is the denotation
    of `A`. -/
theorem evalZ8_sound : ∀ (A : QPredQ n) (M : MatZ n),
    evalZ8 A = some M → toC M = QPred.denote A.toQPred
  | .zero q, M, h => by
    simp only [evalZ8, Option.some.injEq] at h
    subst h
    rw [toC_embed1Z8, show proj0Z.map Z8.toComplex = QPred.projB false by
      simpa [projBZ] using projBZ_map false]
    simp [QPredQ.toQPred, QPred.denote, QPred.projB_false]
  | .one q, M, h => by
    simp only [evalZ8, Option.some.injEq] at h
    subst h
    rw [toC_embed1Z8, show proj1Z.map Z8.toComplex = QPred.projB true by
      simpa [projBZ] using projBZ_map true]
    simp [QPredQ.toQPred, QPred.denote, QPred.projB_true]
  | .smul c A, M, h => by
    rcases hA : evalZ8 A with _ | M'
    · simp [evalZ8, hA] at h
    · simp only [evalZ8, hA, Option.map_some, Option.some.injEq] at h
      subst h
      rw [tab_eq, toC_scaleZ8, evalZ8_sound A M' hA]
      rfl
  | .add A B, M, h => by
    rcases hA : evalZ8 A with _ | MA <;> rcases hB : evalZ8 B with _ | MB <;>
      simp only [evalZ8, hA, hB, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [tab_eq, toC_add, evalZ8_sound A MA hA, evalZ8_sound B MB hB]
    rfl
  | .tensor A B, M, h => by
    rcases hA : evalZ8 A with _ | MA <;> rcases hB : evalZ8 B with _ | MB <;>
      simp only [evalZ8, hA, hB, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [tab_eq, mulZ_eq, toC_mul, evalZ8_sound A MA hA, evalZ8_sound B MB hB]
    rfl
  | .shift i j q A, M, h => by
    rcases hA : evalZ8 A with _ | M' <;>
      simp only [evalZ8, hA, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
    subst h
    rw [conj3_eq, toC_mul, toC_mul, toC_embed1Z8, toC_embed1Z8, ketZ_map, ketZ_map,
      evalZ8_sound A M' hA]
    rfl
  | .gate g A, M, h => by
    rcases hG : gateZ8 g with _ | G <;> rcases hA : evalZ8 A with _ | M' <;>
      simp only [evalZ8, hG, hA, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [conj3_eq, toC_mul, toC_mul, toC_adjZ8, gateZ8_sound g G hG, evalZ8_sound A M' hA]
    rfl
  | .meas m q A, M, h => by
    rcases hA : evalZ8 A with _ | M' <;>
      simp only [evalZ8, hA, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
    subst h
    rw [conj3_eq, toC_mul, toC_mul, toC_embed1Z8, projBZ_map, evalZ8_sound A M' hA]
    rfl

/-! ## The entailment check -/

/-- Exact LDL elimination with the Schur complement tabulated at each step; it computes
    `psdElim`. -/
def psdElimT : (k : ℕ) → (Fin k → Fin k → Z8) → Bool
  | 0, _ => true
  | k + 1, T =>
    match Z8.signZ8 (T 0 0) with
    | .pos =>
      psdElimT k (tab (Matrix.of fun i j => T 0 0 * T i.succ j.succ - T i.succ 0 * T 0 j.succ))
    | .zero =>
      decide (∀ j : Fin k, T 0 j.succ = 0) &&
        psdElimT k (tab (Matrix.of fun i j => T i.succ j.succ))
    | .neg => false

/-- The tabulated elimination agrees with `psdElim`. -/
theorem psdElimT_eq : ∀ (k : ℕ) (T : Fin k → Fin k → Z8), psdElimT k T = psdElim k T
  | 0, _ => rfl
  | k + 1, T => by
    unfold psdElimT
    rw [psdElim.eq_def]
    cases hs : Z8.signZ8 (T 0 0)
    · simp only [sign_Z8, hs, tab_eq]; congr 1; exact psdElimT_eq k _
    · simp only [sign_Z8, hs]
    · simp only [sign_Z8, hs, tab_eq]; exact psdElimT_eq k _

/-- The check of `A ⇒ B`: the exact matrix of `B - A` is Hermitian and passes the
    elimination, which is `psdCheck` with tabulated Schur complements. -/
def checkEntails (A B : QPredQ n) : Bool :=
  match evalZ8 (QPredQ.sub B A) with
  | some M => hermCheck M && psdElimT (2 ^ n) M
  | none => false

/-- **Soundness of the check**: a passing check gives `A ⇒ B` in the Löwner order, with no
    well-formedness hypothesis. -/
theorem entails_of_checkEntails {A B : QPredQ n} (h : checkEntails A B = true) :
    QPred.Entails A.toQPred B.toQPred := by
  unfold checkEntails at h
  rcases hE : evalZ8 (QPredQ.sub B A) with _ | M
  · simp [hE] at h
  · rw [hE] at h
    have hc : psdCheck (2 ^ n) M = true :=
      (congrArg (fun b => hermCheck M && b) (psdElimT_eq (2 ^ n) M).symm).trans h
    have hs := (psdCheck_sound _ M hc).2
    have he := evalZ8_sound _ M hE
    rw [QPredQ.toQPred_sub] at he
    unfold QPred.Entails QPred.Positive
    rw [← he]
    exact hs

/-! ## Example 4.1 of the paper on two qubits -/

/-- `D = P₀₀ + P₁₁` with rational scalars. -/
def parityQ (c t : Fin n) : QPredQ n :=
  .add (.tensor (.zero c) (.zero t)) (.tensor (.one c) (.one t))

/-- `I_q = 0_q + 1_q` with rational scalars. -/
def IqQ (q : Fin n) : QPredQ n := .add (.zero q) (.one q)

/-- `E⁺ + E⁻` of Example 4.1 with rational scalars. -/
def bellSumQ (c t : Fin n) : QPredQ n :=
  .add (.ofNomial (QPred.bellPlus c t)) (.ofNomial (QPred.bellMinus c t))

/-- The embedding of `parityQ` is `QPred.parity`. -/
theorem toQPred_parityQ (c t : Fin n) : (parityQ c t).toQPred = QPred.parity c t := by
  simp [parityQ, QPredQ.toQPred, QPred.parity]

/-- The embedding of `IqQ` is `QPred.Iq`. -/
theorem toQPred_IqQ (q : Fin n) : (IqQ q).toQPred = QPred.Iq q := by
  simp [IqQ, QPredQ.toQPred, QPred.Iq]

/-- The embedding of `bellSumQ` is the sum of the two Bell-state predicates. -/
theorem toQPred_bellSumQ (c t : Fin n) :
    (bellSumQ c t).toQPred = .add (QPred.bellPlus c t).toQPred (QPred.bellMinus c t).toQPred := by
  simp only [bellSumQ, QPredQ.toQPred, QPredQ.toQPred_ofNomial]

/-- **Example 4.1** on two qubits, by the exact check: `E⁺ + E⁻ ≡ D`. -/
theorem equiv_bell_sum_two :
    QPred.Equiv (.add (QPred.bellPlus (0 : Fin 2) 1).toQPred (QPred.bellMinus 0 1).toQPred)
      (QPred.parity 0 1) := by
  have h₁ := entails_of_checkEntails (A := bellSumQ (0 : Fin 2) 1) (B := parityQ 0 1)
    (by decide +kernel)
  have h₂ := entails_of_checkEntails (A := parityQ (0 : Fin 2) 1) (B := bellSumQ 0 1)
    (by decide +kernel)
  rw [toQPred_bellSumQ, toQPred_parityQ] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Example 4.1** on two qubits, by the exact check: `E⁺ ⇒ D`. -/
theorem entails_bellPlus_parity_two :
    QPred.Entails (QPred.bellPlus (0 : Fin 2) 1).toQPred (QPred.parity 0 1) := by
  have h := entails_of_checkEntails (A := QPredQ.ofNomial (QPred.bellPlus (0 : Fin 2) 1))
    (B := parityQ 0 1) (by decide +kernel)
  rwa [QPredQ.toQPred_ofNomial, toQPred_parityQ] at h

/-- **Example 4.1** on two qubits, by the exact check: `D ⇒ I ⊗ I`. -/
theorem entails_parity_Iq_two :
    QPred.Entails (QPred.parity (0 : Fin 2) 1) (.tensor (QPred.Iq 0) (QPred.Iq 1)) := by
  have h := entails_of_checkEntails (A := parityQ (0 : Fin 2) 1)
    (B := .tensor (IqQ 0) (IqQ 1)) (by decide +kernel)
  rwa [toQPred_parityQ, QPredQ.toQPred, toQPred_IqQ, toQPred_IqQ] at h

/-! ## Weakest preconditions -/

/-- The zero formula, `0 · 0_0`. It needs a qubit to exist. -/
def zeroQ [NeZero n] : QPred n := .smul 0 (.zero 0)

/-- The syntactic weakest precondition of a `QPL` program at an outcome-indexed
    postcondition: `gate g k` is `U_g† (wp k) U_g`, `meas i kt kf` is the sum of the
    measurements of outcomes `true` and `false` of the two weakest preconditions, `fail` is
    the zero formula. -/
def wpQ [NeZero n] {α : Type} : QPL n α → (α → QPred n) → QPred n
  | .ret a, Q => Q a
  | .gate g k, Q => .gate g (wpQ k Q)
  | .meas i kt kf, Q => .add (.meas true i (wpQ kt Q)) (.meas false i (wpQ kf Q))
  | .fail, _ => zeroQ

section WP

variable [NeZero n] {α : Type}

/-- The zero formula denotes the zero matrix. -/
theorem denote_zeroQ : QPred.denote (zeroQ : QPred n) = 0 := by
  simp [zeroQ, QPred.denote]

/-- `ret` case of `wpQPL` on matrices. -/
theorem denote_wpQ_ret (a : α) (Q : α → QPred n) :
    QPred.denote (wpQ (.ret a) Q) = QPred.denote (Q a) := by
  simp [wpQ]

/-- `fail` case of `wpQPL` on matrices. -/
theorem denote_wpQ_fail (Q : α → QPred n) :
    QPred.denote (wpQ (.fail : QPL n α) Q) = 0 := by
  simp [wpQ, denote_zeroQ]

/-- Gate case of `wpQPL` on matrices: `U_g† M U_g`. -/
theorem denote_wpQ_gate (g : Gate n) (k : QPL n α) (Q : α → QPred n) :
    QPred.denote (wpQ (.gate g k) Q) =
      (gateEmbedding g)ᴴ * QPred.denote (wpQ k Q) * gateEmbedding g := by
  simp [wpQ, QPred.denote]

/-- Measurement case of `wpQPL` on matrices: the sum over the outcomes `b` of
    `P_b M_b P_b` with `P_b` the projector of qubit `i` onto `|b⟩`. -/
theorem denote_wpQ_meas (i : Fin n) (kt kf : QPL n α) (Q : α → QPred n) :
    QPred.denote (wpQ (.meas i kt kf) Q) =
      ∑ b : Bool, embedGate1 n i (QPred.projB b) *
        QPred.denote (wpQ (if b then kt else kf) Q) * embedGate1 n i (QPred.projB b) := by
  rw [Fintype.sum_bool]
  simp [wpQ, QPred.denote]

/-- The outcome projector `QPred.projB` is the projector `qubitProj` of `QPL`. -/
theorem projB_eq_qubitProj (b : Bool) : QPred.projB b = QPL.qubitProj b := by
  cases b <;> ext a c <;> fin_cases a <;> fin_cases c <;>
    simp [QPred.projB, QPL.qubitProj, proj0, proj1]

/-- The weakest precondition on rational-scalar formulas. -/
def wpQQ {α : Type} : QPL n α → (α → QPredQ n) → QPredQ n
  | .ret a, Q => Q a
  | .gate g k, Q => .gate g (wpQQ k Q)
  | .meas i kt kf, Q => .add (.meas true i (wpQQ kt Q)) (.meas false i (wpQQ kf Q))
  | .fail, _ => .smul 0 (.zero 0)

/-- `wpQQ` embeds to `wpQ`. -/
theorem toQPred_wpQQ : ∀ (p : QPL n α) (Q : α → QPredQ n),
    (wpQQ p Q).toQPred = wpQ p fun a => (Q a).toQPred
  | .ret a, Q => by simp [wpQQ, wpQ]
  | .gate g k, Q => by simp [wpQQ, wpQ, QPredQ.toQPred, toQPred_wpQQ k Q]
  | .meas i kt kf, Q => by simp [wpQQ, wpQ, QPredQ.toQPred, toQPred_wpQQ kt Q, toQPred_wpQQ kf Q]
  | .fail, Q => by simp [wpQQ, wpQ, QPredQ.toQPred, zeroQ]

end WP

/-- **Weakest precondition of `prepareBell`**: the Bell parity predicate is implied by
    `|00⟩⟨00|`, by the exact check. -/
theorem entails_prepareBell_parity :
    QPred.Entails (.tensor (.zero 0) (.zero 1))
      (wpQ QPL.prepareBell fun _ => QPred.parity (0 : Fin 2) 1) := by
  have h := entails_of_checkEntails (A := .tensor (.zero 0) (.zero (1 : Fin 2)))
    (B := wpQQ QPL.prepareBell fun _ => parityQ 0 1) (by decide +kernel)
  rwa [QPredQ.toQPred, toQPred_wpQQ] at h

/-! ## One Grover iteration on two qubits -/

/-- One Grover iteration on two qubits with the oracle `CZ`: Hadamards, the oracle, and the
    diffusion `H H X X CZ X X H H`. -/
def grover2 : QPL 2 Unit :=
  .gate (.H 0) (.gate (.H 1) (.gate (.CZ 0 1)
    (.gate (.H 0) (.gate (.H 1) (.gate (.X 0) (.gate (.X 1) (.gate (.CZ 0 1)
    (.gate (.X 0) (.gate (.X 1) (.gate (.H 0) (.gate (.H 1) (.ret ()))))))))))))

/-- One Grover iteration finds the marked item: `|00⟩⟨00|` entails the pullback of
    `|11⟩⟨11|` through the program. -/
theorem entails_grover_two :
    QPred.Entails (.tensor (.zero 0) (.zero 1))
      (wpQ grover2 fun _ => QPred.tensor (.one (0 : Fin 2)) (.one 1)) := by
  have h := entails_of_checkEntails (A := .tensor (.zero 0) (.zero (1 : Fin 2)))
    (B := wpQQ grover2 fun _ => .tensor (.one 0) (.one 1)) (by decide +kernel)
  rwa [QPredQ.toQPred, toQPred_wpQQ] at h

/-- The converse entailment fails: `|11⟩⟨11|` does not entail the pullback of `|11⟩⟨11|`. -/
theorem checkEntails_grover_two_converse :
    checkEntails (.tensor (.one (0 : Fin 2)) (.one 1))
      (wpQQ grover2 fun _ => .tensor (.one 0) (.one 1)) = false := by
  decide +kernel



end CatCrypt.Quantum.QPredCheck
