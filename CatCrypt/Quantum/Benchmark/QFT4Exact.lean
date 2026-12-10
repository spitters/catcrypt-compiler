/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredGram
public import CatCrypt.Quantum.PhaseTower
public import CatCrypt.Quantum.QFT.Circuit

/-!
# The four-qubit Fourier transform of QASMBench, checked over `ℚ(ζ₃₂)`

QASMBench `small/qft_n4` applies `X` to qubits 0 and 2 and then the textbook transform with
controlled phases `cu1(π/2)`, `cu1(π/4)`, `cu1(π/8)`. The importer expands `cu1(θ)` into
two `CNOT` and three `RzQ` gates at `±θ/2` (`OpenQASMImport.cphaseGates`), so the gate list
contains the phase `e^{iπ/16}`, a 32nd root of unity, and is evaluated over `Z32`.

The columns are computed one basis vector at a time. The arithmetic of `Z32` is replaced by
equal operations that skip zero operands (`mul32`, `addSkip`) and the phase `ζ₃₂ᵏ` is read
off the tower (`pow32`) instead of being computed as a power; each replacement is proved
equal to the operation it replaces, so the soundness of `QPredCheck.gateF` carries over.

## Main definitions

* `mul32`, `pow32`, `gate32`, `mulVec32` — multiplication, powers of the root, gate
  matrices and matrix–vector products over `Z32` that skip zero operands.
* `apply32`, `colCheck32` — the image of a vector under a gate list, and the check of one
  column of the matrix of a gate list against given entries.
* `qft4Gates` — the gates of `qft_n4.qasm` as the importer expands them.
* `qft4Entry` — the expected entries `ζ₁₆^((x ⊕ 10)·rev y) / 4` over `Z32`.

## Main results

* `apply32_sound`, `listMatrix_apply_of_colCheck32` — soundness of the column check.
* `qft4Gates_matrix_apply` — the entry of the matrix of `qft4Gates` at row `y` and column
  `x` is `qftRoot 4 ^ ((x ⊕ 10) · bitRev 4 y) / qftNorm 4`: the swap-free transform of
  `QFT.qftCoreGates_matrix_apply` after the two `X` gates.
* `entails_rzQ_pi_div_sixteen` — an entailment through the rotation by `π/16` of the
  expansion of `cu1(π/8)`, by `checkEntailsF` over `Z32`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QPredSat CatCrypt.Quantum.QPredCheck
open CatCrypt.Quantum.QPredGram CatCrypt.Quantum.QCircuit CatCrypt.Quantum.QFT

namespace CatCrypt.Quantum.Benchmark.QFT4Exact

variable {n : ℕ}

/-! ## Arithmetic that skips zero operands -/

section Skip

variable {R : Type}

/-- Addition that returns the other operand when one operand is zero. -/
def addSkip [Add R] [Zero R] [DecidableEq R] (x y : R) : R :=
  if x = 0 then y else if y = 0 then x else x + y

/-- `addSkip` is addition. -/
theorem addSkip_eq [AddZeroClass R] [DecidableEq R] (x y : R) : addSkip x y = x + y := by
  unfold addSkip
  split_ifs <;> simp_all

/-- A multiplication `m` that returns zero when one operand is zero. -/
def mulSkip [Zero R] [DecidableEq R] (m : R → R → R) (x y : R) : R :=
  if x = 0 then 0 else if y = 0 then 0 else m x y

/-- `mulSkip m` is multiplication when `m` is. -/
theorem mulSkip_eq [MulZeroClass R] [DecidableEq R] {m : R → R → R}
    (hm : ∀ x y, m x y = x * y) (x y : R) : mulSkip m x y = x * y := by
  unfold mulSkip
  split_ifs <;> simp_all

/-- The product in `QExt R d` with the products and sums of the coordinates given by `m`
and `addSkip`. -/
def mulQExt [CommRing R] [DecidableEq R] {d : R} (m : R → R → R) (x y : QExt R d) :
    QExt R d :=
  ⟨addSkip (m x.re y.re) (m d (m x.im y.im)), addSkip (m x.re y.im) (m x.im y.re)⟩

/-- `mulQExt m` is the product of `QExt R d` when `m` is the product of `R`. -/
theorem mulQExt_eq [CommRing R] [DecidableEq R] {d : R} {m : R → R → R}
    (hm : ∀ x y, m x y = x * y) (x y : QExt R d) : mulQExt m x y = x * y := by
  ext <;> simp [mulQExt, hm, addSkip_eq]

end Skip

/-- Subtraction of rationals that skips zero operands. -/
def subSkip (x y : ℚ) : ℚ := if y = 0 then x else if x = 0 then -y else x - y

/-- `subSkip` is subtraction. -/
theorem subSkip_eq (x y : ℚ) : subSkip x y = x - y := by
  unfold subSkip
  split_ifs <;> simp_all

/-- The product of rationals that skips zero operands. -/
def mulQ : ℚ → ℚ → ℚ := mulSkip (· * ·)

/-- `mulQ` is the product. -/
theorem mulQ_eq (x y : ℚ) : mulQ x y = x * y := mulSkip_eq (fun _ _ => rfl) x y

/-- The product of `Z8` by the coordinate formula, with zero coordinates skipped. -/
def mulZ8 (x y : Z8) : Z8 :=
  ⟨subSkip (mulQ x.c0 y.c0) (addSkip (addSkip (mulQ x.c1 y.c3) (mulQ x.c2 y.c2)) (mulQ x.c3 y.c1)),
   subSkip (addSkip (mulQ x.c0 y.c1) (mulQ x.c1 y.c0)) (addSkip (mulQ x.c2 y.c3) (mulQ x.c3 y.c2)),
   subSkip (addSkip (addSkip (mulQ x.c0 y.c2) (mulQ x.c1 y.c1)) (mulQ x.c2 y.c0)) (mulQ x.c3 y.c3),
   addSkip (addSkip (addSkip (mulQ x.c0 y.c3) (mulQ x.c1 y.c2)) (mulQ x.c2 y.c1)) (mulQ x.c3 y.c0)⟩

/-- `mulZ8` is the product of `Z8`. -/
theorem mulZ8_eq (x y : Z8) : mulZ8 x y = x * y := by
  ext <;> simp [mulZ8, mulQ_eq, addSkip_eq, subSkip_eq]

/-- The product of `Z16` that skips zero operands. -/
def mul16 : Z16 → Z16 → Z16 := mulSkip (mulQExt (mulSkip mulZ8))

/-- `mul16` is the product of `Z16`. -/
theorem mul16_eq (x y : Z16) : mul16 x y = x * y :=
  mulSkip_eq (mulQExt_eq (mulSkip_eq mulZ8_eq)) x y

/-- The product of `Z32` that skips zero operands. -/
def mul32 : Z32 → Z32 → Z32 := mulSkip (mulQExt mul16)

/-- `mul32` is the product of `Z32`. -/
theorem mul32_eq (x y : Z32) : mul32 x y = x * y :=
  mulSkip_eq (mulQExt_eq mul16_eq) x y

/-! ## Powers of the root -/

section Pow

variable {R : Type} [CommRing R] {d : R}

/-- `ωᵏ` in `QExt R d` from the powers `p j = dʲ`: `ω²ʲ = dʲ` and `ω²ʲ⁺¹ = dʲ ω`. -/
def powOmega (p : ℕ → R) (k : ℕ) : QExt R d :=
  if k % 2 = 0 then ⟨p (k / 2), 0⟩ else ⟨0, p (k / 2)⟩

/-- Powers of a constant of `QExt R d` are constants. -/
theorem ofBase_pow (a : R) (j : ℕ) : (QExt.ofBase a : QExt R d) ^ j = QExt.ofBase (a ^ j) := by
  induction j with
  | zero => ext <;> simp [QExt.ofBase]
  | succ j ih => rw [pow_succ, ih]; ext <;> simp [QExt.ofBase, pow_succ]

/-- `powOmega p k` is `ωᵏ` when `p j = dʲ`. -/
theorem powOmega_eq {p : ℕ → R} (hp : ∀ j, p j = d ^ j) (k : ℕ) :
    powOmega p k = (QExt.omega : QExt R d) ^ k := by
  have h2 : (QExt.omega : QExt R d) ^ 2 = QExt.ofBase d := by
    ext <;> simp [pow_two, QExt.omega, QExt.ofBase]
  conv_rhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, h2, ofBase_pow]
  unfold powOmega
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp only [h] <;>
    ext <;> simp [hp, QExt.ofBase, QExt.omega]

end Pow

/-- `ζ₃₂ᵏ`, read off the tower. -/
def pow32 (k : ℕ) : Z32 := powOmega (powOmega fun j => (PhaseData.zeta : Z8) ^ j) k

/-- `pow32 k` is the power `ζ₃₂ᵏ`. -/
theorem pow32_eq (k : ℕ) : pow32 k = (PhaseData.zeta : Z32) ^ k :=
  powOmega_eq (powOmega_eq fun _ => rfl) k

/-- The phase `exp(iπb)` over `Z32` by `pow32`; the value of `phaseOf Z32 b`. -/
def phase32 (b : ℚ) : Option Z32 :=
  let m := b * 2 ^ 4
  if m.den = 1 then some (pow32 (m.num % 2 ^ 5).toNat) else none

/-- `phase32` is `phaseOf Z32`. -/
theorem phase32_eq (b : ℚ) : phase32 b = phaseOf Z32 b := by
  have hl : PhaseData.lvl Z32 = 5 := rfl
  simp only [phase32, phaseOf, pow32_eq, hl]

/-- The matrix of a gate over `Z32`, with the phases of `RzQ` by `phase32`. -/
def gate32 : Gate n → Option (MatF Z32 n)
  | .RzQ i a =>
    if a.a = 0 then (phase32 a.b).map fun z => embed1F n i (phaseGateF z) else none
  | g => gateF Z32 g

/-- `gate32` is `gateF Z32`. -/
theorem gate32_eq (g : Gate n) : gate32 g = gateF Z32 g := by
  cases g with
  | RzQ i a => simp only [gate32, gateF, phase32_eq]
  | _ => rfl

/-! ## Columns of a gate list -/

/-- The matrix–vector product over `Z32` along `List.finRange`, skipping zero entries of the
vector and of the matrix. -/
def mulVec32 {k : ℕ} (M : Matrix (Fin k) (Fin k) Z32) (v : Fin k → Z32) : Fin k → Z32 :=
  fun i => (List.finRange k).foldr
    (fun j acc => if v j = 0 then acc else if M i j = 0 then acc
      else addSkip (mul32 (M i j) (v j)) acc) 0

/-- `mulVec32` is the matrix–vector product. -/
theorem mulVec32_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) Z32) (v : Fin k → Z32) :
    mulVec32 M v = M *ᵥ v := by
  funext i
  simp only [mulVec32, Matrix.mulVec, dotProduct, Fin.sum_univ_def]
  generalize List.finRange k = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h1 h2
    · rw [h1, mul_zero, zero_add]; exact ih
    · rw [h2, zero_mul, zero_add]; exact ih
    · rw [addSkip_eq, mul32_eq, ih]

/-- The image of a vector under a gate list over `Z32`, the head gate applied first; `none`
when a gate has no matrix over `Z32`. -/
def apply32 : List (Gate n) → (Fin (2 ^ n) → Z32) → Option (Fin (2 ^ n) → Z32)
  | [], v => some v
  | g :: l, v => (gate32 g).bind fun G => apply32 l (tabV (mulVec32 G v))

/-- **Soundness of `apply32`**: it computes `listMatrix l *ᵥ v`. -/
theorem apply32_sound (l : List (Gate n)) : ∀ (v w : Fin (2 ^ n) → Z32),
    apply32 l v = some w → toCv w = listMatrix l *ᵥ toCv v := by
  induction l with
  | nil =>
    intro v w h
    simp only [apply32, Option.some.injEq] at h
    subst h
    rw [listMatrix_nil, Matrix.one_mulVec]
  | cons g l ih =>
    intro v w h
    rcases hG : gate32 g with _ | G
    · simp [apply32, hG] at h
    · simp only [apply32, hG, Option.bind_some] at h
      rw [gate32_eq] at hG
      have hG' : @gateF n Z32 PhaseRing.toPhaseData g = some G := hG
      rw [ih _ w h, tabV_eq, mulVec32_eq, toCv_mulVec, gateF_sound g G hG', listMatrix_cons,
        Matrix.mulVec_mulVec]

/-- The check that column `x` of the matrix of `l` has the entries `e`. -/
def colCheck32 (l : List (Gate n)) (x : Fin (2 ^ n)) (e : Fin (2 ^ n) → Z32) : Bool :=
  match apply32 l (basisZ x) with
  | some v => (List.finRange (2 ^ n)).all fun r => decide (v r = e r)
  | none => false

/-- **Soundness of the column check.** -/
theorem listMatrix_apply_of_colCheck32 {l : List (Gate n)} {x : Fin (2 ^ n)}
    {e : Fin (2 ^ n) → Z32} (h : colCheck32 l x e = true) (y : Fin (2 ^ n)) :
    listMatrix l y x = PhaseRing.toComplex (F := Z32) (e y) := by
  unfold colCheck32 at h
  rcases hv : apply32 l (basisZ x) with _ | v
  · simp [hv] at h
  · rw [hv] at h
    have hvy : v y = e y := of_decide_eq_true (List.all_eq_true.1 h y (List.mem_finRange y))
    have hs := congrFun (apply32_sound l _ v hv) y
    rw [toCv_basisZ, Matrix.mulVec_single_one] at hs
    rw [← hvy]
    simpa [toCv] using hs.symm

/-! ## The gate list of `qft_n4` -/

open CatCrypt.Quantum.OpenQASMImport (cphaseGates) in
/-- The gates of QASMBench `small/qft_n4` as `OpenQASMImport` expands them: `X` on qubits 0
and 2, then the Hadamard gates and the controlled phases `cu1(π/2^k)` by `cphaseGates`. -/
def qft4Gates : List (Gate 4) :=
  [.X 0, .X 2, .H 0] ++ cphaseGates 1 0 ⟨0, 1 / 2⟩ ++ [.H 1] ++ cphaseGates 2 0 ⟨0, 1 / 4⟩ ++
    cphaseGates 2 1 ⟨0, 1 / 2⟩ ++ [.H 2] ++ cphaseGates 3 0 ⟨0, 1 / 8⟩ ++
    cphaseGates 3 1 ⟨0, 1 / 4⟩ ++ cphaseGates 3 2 ⟨0, 1 / 2⟩ ++ [.H 3]

/-- The entry `ζ₁₆^((x ⊕ 10)·rev y) / 4` of the matrix of `qft4Gates`, computed in `Z16` and
embedded in `Z32`. -/
def qft4Entry (x y : Fin 16) : Z32 :=
  QExt.ofBase (PhaseData.ofRat (1 / 4) * PhaseData.zeta ^ ((x.val ^^^ 10) * bitRev 4 y.val % 16))

/-- The columns `x ∈ xs` of the matrix of `qft4Gates` have the entries `qft4Entry x`. -/
def qft4Cols (xs : List (Fin 16)) : Bool := xs.all fun x => colCheck32 qft4Gates x (qft4Entry x)

/-- Columns 0 to 3. -/
theorem qft4Cols_0 : qft4Cols [0, 1, 2, 3] = true := by decide +kernel

/-- Columns 4 to 7. -/
theorem qft4Cols_4 : qft4Cols [4, 5, 6, 7] = true := by decide +kernel

/-- Columns 8 to 11. -/
theorem qft4Cols_8 : qft4Cols [8, 9, 10, 11] = true := by decide +kernel

/-- Columns 12 to 15. -/
theorem qft4Cols_12 : qft4Cols [12, 13, 14, 15] = true := by decide +kernel

/-- Every column of the matrix of `qft4Gates` passes the check. -/
theorem qft4_colCheck32 (x : Fin 16) : colCheck32 qft4Gates x (qft4Entry x) = true := by
  have hx : x ∈ ([0, 1, 2, 3] : List (Fin 16)) ∨ x ∈ ([4, 5, 6, 7] : List (Fin 16)) ∨
      x ∈ ([8, 9, 10, 11] : List (Fin 16)) ∨ x ∈ ([12, 13, 14, 15] : List (Fin 16)) := by
    fin_cases x <;> simp
  rcases hx with hx | hx | hx | hx
  · exact List.all_eq_true.1 qft4Cols_0 x hx
  · exact List.all_eq_true.1 qft4Cols_4 x hx
  · exact List.all_eq_true.1 qft4Cols_8 x hx
  · exact List.all_eq_true.1 qft4Cols_12 x hx

/-- The complex value of `qft4Entry x y`. -/
theorem toComplex_qft4Entry (x y : Fin 16) :
    PhaseRing.toComplex (F := Z32) (qft4Entry x y) =
      qftRoot 4 ^ ((x.val ^^^ 10) * bitRev 4 y.val) / qftNorm 4 := by
  have hroot : qftRoot 4 = rootC 4 := rfl
  have h16 : rootC 4 ^ 16 = 1 := (rootC_prim 4).pow_eq_one
  have hmod : ∀ m : ℕ, rootC 4 ^ (m % 16) = rootC 4 ^ m := fun m => by
    conv_rhs => rw [← Nat.mod_add_div m 16, pow_add, pow_mul, h16, one_pow, mul_one]
  have hnorm : qftNorm 4 = 4 := by
    have : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    simp [qftNorm, this]
  have hl : PhaseData.lvl Z16 = 4 := rfl
  change QExt.toComplexE _ = _
  rw [QExt.toComplexE_apply]
  simp only [qft4Entry, QExt.ofBase, map_zero, zero_mul, add_zero, map_mul, map_pow,
    PhaseRing.toComplex_ofRat, PhaseRing.toComplex_zeta, hl, hmod, hroot, hnorm]
  push_cast
  ring

/-- **The matrix of `qft_n4`.** The entry of the matrix of `qft4Gates` at row `y` and column
`x` is `qftRoot 4 ^ ((x ⊕ 10) · bitRev 4 y) / qftNorm 4`: the swap-free transform of
`qftCoreGates_matrix_apply` composed with the `X` gates on qubits 0 and 2, which flip the bits
`8` and `2` of the column index. -/
theorem qft4Gates_matrix_apply (y x : Fin 16) :
    listMatrix qft4Gates y x = qftRoot 4 ^ ((x.val ^^^ 10) * bitRev 4 y.val) / qftNorm 4 := by
  rw [listMatrix_apply_of_colCheck32 (qft4_colCheck32 x) y, toComplex_qft4Entry]

/-! ## An entailment at `π/16` -/

/-- The rotation `RzQ(π/16)` of the expansion of `cu1(π/8)` carries `|+⟩` to
`RzQ(π/16)|+⟩`: `|+⟩⟨+|` entails the pullback through `RzQ(π/16)` of the projector on
`RzQ(π/16)|+⟩`, written as the pullback of `|+⟩⟨+|` through `RzQ(-π/16)`. Checked over
`Z32`. -/
theorem entails_rzQ_pi_div_sixteen :
    QPred.Entails (.gate (.H 0) (QPred.zero (0 : Fin 1)))
      (.gate (.RzQ 0 ⟨0, 1 / 16⟩) (.gate (.RzQ 0 ⟨0, -1 / 16⟩) (.gate (.H 0) (.zero 0)))) :=
  entails_of_checkEntailsF (F := Z32) (A := .gate (.H 0) (.zero 0))
    (B := .gate (.RzQ 0 ⟨0, 1 / 16⟩) (.gate (.RzQ 0 ⟨0, -1 / 16⟩) (.gate (.H 0) (.zero 0))))
    (by decide +kernel)

/-- The check rejects `|+⟩⟨+|` against the pullback of `|+⟩⟨+|` through `RzQ(π/16)`: the
rotation moves `|+⟩`. -/
theorem checkEntailsF_rzQ_pi_div_sixteen_false :
    checkEntailsF Z32 (.gate (.H 0) (.zero (0 : Fin 1)))
      (.gate (.RzQ 0 ⟨0, 1 / 16⟩) (.gate (.H 0) (.zero 0))) = false := by
  decide +kernel

end CatCrypt.Quantum.Benchmark.QFT4Exact
