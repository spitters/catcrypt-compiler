/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.TwoLevelUniversality
public import CatCrypt.Quantum.ControlledGates

/-!
# Two-level unitaries as controlled single-qubit gates

On `n` qubits the basis states are the indices `Fin (2 ^ n)`, qubit `c` reading bit
`pos n c`. A two-level unitary acting on basis states `i ≠ j` is a product of `X` gates,
multi-controlled `X` gates and one single-qubit gate controlled on the other `n - 1` qubits
(Nielsen, Chuang, Section 4.5.2):

* along a Gray-code path from `i` to `j`, conjugation by the transposition of two
  neighbouring basis states (a two-level `X`) moves the pair `(i, j)` to a pair that differs
  in one bit `q`;
* a two-level unitary on `u` and `u` with bit `q` flipped is, after conjugation by the `X`
  gates on the qubits where `u` reads `0`, the gate on qubit `q` controlled on all other
  qubits (`mctrlMatrix`).

With `qubit_unitary_eq_prod_twoLevel` every `n`-qubit unitary is a product of single-qubit
unitaries controlled on sets of other qubits (an uncontrolled `X` is the case of no
controls), as an equality of matrices. The multi-controlled gates are not decomposed further
into `CNOT`s and single-qubit gates here.

## Main definitions

* `flip c x` — the basis index `x` with the bit of qubit `c` flipped.
* `pmat σ` — the permutation matrix `|σ l⟩⟨l|` of a permutation of the basis.
* `IsMCtrlGate V` — `V` is a single-qubit unitary on `q` controlled on a list of other qubits.
* `IsMCtrlProd M` — `M` is a product of such gates.

## Main results

* `embedGate1_pauliX_eq_pmat` — `X_c` is the permutation matrix of `flip c`.
* `pmat_mul_twoLevel_mul_pmat` — conjugating a two-level matrix by a permutation matrix
  moves its pair of basis states.
* `mctrlMatrix_others_eq_twoLevel` — the gate on `q` controlled on all other qubits is the
  two-level matrix on the two basis states whose other bits are all `1`.
* `twoLevel_flip_isMCtrlProd` — a two-level unitary on two basis states differing in one bit
  is a product of `X` gates and one gate controlled on the other qubits.
* `twoLevel_isMCtrlProd` — every two-level unitary is a product of multi-controlled
  single-qubit unitaries (Gray-code path).
* `unitary_isMCtrlProd` — **every `n`-qubit unitary is a product of multi-controlled
  single-qubit unitaries**.
-/

@[expose] public section

set_option autoImplicit false

open Matrix
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.TwoLevelUniversality

noncomputable section

namespace CatCrypt.Quantum.TwoLevelGates

/-! ## Permutation matrices and two-level matrices -/

section Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The permutation matrix `|σ l⟩⟨l|`. -/
def pmat (σ : Equiv.Perm ι) : Matrix ι ι ℂ := Matrix.of fun k l => if k = σ l then 1 else 0

theorem pmat_mul_apply (σ : Equiv.Perm ι) (M : Matrix ι ι ℂ) (k l : ι) :
    (pmat σ * M) k l = M (σ.symm k) l := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm k)]
  · simp [pmat]
  · intro m _ hm
    simp only [pmat, Matrix.of_apply]
    rw [ite_eq_right (fun h => hm (by rw [h, Equiv.symm_apply_apply])), zero_mul]
  · simp

theorem mul_pmat_apply (σ : Equiv.Perm ι) (M : Matrix ι ι ℂ) (k l : ι) :
    (M * pmat σ) k l = M k (σ l) := by
  simp [pmat, Matrix.mul_apply]

/-- Conjugating a two-level matrix by a permutation matrix moves its pair. -/
theorem pmat_mul_twoLevel_mul_pmat (σ : Equiv.Perm ι) (i j : ι)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    pmat σ * twoLevel i j B * pmat σ.symm = twoLevel (σ i) (σ j) B := by
  ext k l
  rw [mul_pmat_apply, pmat_mul_apply]
  simp only [twoLevel, idx, Matrix.of_apply, Equiv.symm_apply_eq, EmbeddingLike.apply_eq_iff_eq]

theorem pauliX_apply (a b : Fin 2) : pauliX a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliX]

omit [Fintype ι] in
/-- The transposition of two basis states is the two-level `X`. -/
theorem pmat_swap {i k : ι} (hik : i ≠ k) : pmat (Equiv.swap i k) = twoLevel i k pauliX := by
  ext a b
  simp only [pmat, twoLevel, idx, Matrix.of_apply, pauliX_apply, Equiv.swap_apply_def]
  by_cases hai : a = i <;> by_cases hak : a = k <;> by_cases hbi : b = i <;>
    by_cases hbk : b = k <;> simp_all

omit [Fintype ι] in
/-- Exchanging the two basis states of a two-level matrix conjugates its block by `X`. -/
theorem twoLevel_comm {i j : ι} (hij : i ≠ j) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoLevel i j B = twoLevel j i (pauliX * B * pauliX) := by
  ext a b
  simp only [twoLevel, idx, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, pauliX_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> simp_all [Ne.symm hij]

end Perm

/-! ## Bits of basis indices -/

variable {n : ℕ}

/-- The bit of qubit `c` in the basis index `x`. -/
def bitv (c : Fin n) (x : Fin (2 ^ n)) : Bool := x.val.testBit (pos n c)

theorem testBit_eq_false_of_le {x : Fin (2 ^ n)} {p : ℕ} (hp : n ≤ p) :
    x.val.testBit p = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) hp))

/-- Every position below `n` is the position of a qubit. -/
theorem exists_pos_eq {p : ℕ} (hp : p < n) : ∃ c : Fin n, pos n c = p :=
  ⟨⟨n - 1 - p, by omega⟩, by simp only [pos]; omega⟩

theorem ext_bitv {x y : Fin (2 ^ n)} (h : ∀ c, bitv c x = bitv c y) : x = y := by
  refine Fin.ext (Nat.eq_of_testBit_eq fun p => ?_)
  by_cases hp : p < n
  · obtain ⟨c, rfl⟩ := exists_pos_eq hp
    exact h c
  · rw [testBit_eq_false_of_le (not_lt.mp hp), testBit_eq_false_of_le (not_lt.mp hp)]

/-- `x` with the bit of qubit `c` flipped. -/
def flip (c : Fin n) (x : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨x.val ^^^ 2 ^ pos n c, Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by omega) (pos_lt c))⟩

theorem bitv_flip (c d : Fin n) (x : Fin (2 ^ n)) :
    bitv d (flip c x) = (bitv d x ^^ decide (d = c)) := by
  simp only [bitv, flip, Nat.testBit_xor, Nat.testBit_two_pow]
  congr 1
  by_cases h : d = c
  · subst h; simp
  · simp [h, pos_ne (Ne.symm h)]

theorem flip_flip (c : Fin n) (x : Fin (2 ^ n)) : flip c (flip c x) = x :=
  ext_bitv fun d => by simp [bitv_flip]

theorem flip_ne (c : Fin n) (x : Fin (2 ^ n)) : flip c x ≠ x := by
  intro h
  have := congrArg (bitv c) h
  simp [bitv_flip] at this

theorem gbit_eq_one_iff (c : Fin n) (r : Fin (2 ^ n)) : gbit n c r.val = 1 ↔ bitv c r = true := by
  rw [Fin.ext_iff, gbit_eq_testBit]
  simp only [bitv]
  cases r.val.testBit (pos n c) <;> simp

theorem proj1_apply (a b : Fin 2) : proj1 a b = if a = 1 ∧ b = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [proj1]

theorem gbit_eq_iff (c : Fin n) (r s : Fin (2 ^ n)) :
    gbit n c r.val = gbit n c s.val ↔ bitv c r = bitv c s := by
  rw [Fin.ext_iff, gbit_eq_testBit, gbit_eq_testBit]
  simp only [bitv]
  cases r.val.testBit (pos n c) <;> cases s.val.testBit (pos n c) <;> simp

theorem match_iff (c : Fin n) (r s : Fin (2 ^ n)) :
    Match n c r.val s.val ↔ ∀ d, d ≠ c → bitv d r = bitv d s := by
  constructor
  · intro h d hd
    exact h _ (pos_ne hd)
  · intro h p hp
    by_cases hpn : p < n
    · obtain ⟨d, rfl⟩ := exists_pos_eq hpn
      exact h d (fun hdc => hp (by rw [hdc]))
    · rw [testBit_eq_false_of_le (not_lt.mp hpn), testBit_eq_false_of_le (not_lt.mp hpn)]

/-- The flip of qubit `c` as a permutation of the basis. -/
def flipPerm (c : Fin n) : Equiv.Perm (Fin (2 ^ n)) :=
  Function.Involutive.toPerm (flip c) (flip_flip c)

theorem flipPerm_apply (c : Fin n) (x : Fin (2 ^ n)) : flipPerm c x = flip c x := rfl

/-- **`X_c` permutes the basis**: it is the permutation matrix of `flip c`. -/
theorem embedGate1_pauliX_eq_pmat (c : Fin n) :
    embedGate1 n c pauliX = pmat (flipPerm c) := by
  ext r s
  rw [embedGate1_apply]
  simp only [pmat, Matrix.of_apply, flipPerm_apply, pauliX_apply, gbit_eq_iff, match_iff]
  by_cases h : r = flip c s
  · subst h
    simp only [bitv_flip, decide_true, Bool.xor_true, Bool.not_eq_self, ite_false, ite_true]
    rw [ite_eq_left fun d hd => by simp [hd]]
  · simp only [h, ite_false]
    split_ifs with h1 h2
    · rfl
    · exfalso
      refine h (ext_bitv fun d => ?_)
      rw [bitv_flip]
      by_cases hd : d = c
      · subst hd
        cases hr : bitv d r <;> cases hs : bitv d s <;> simp_all
      · simp [hd, h1 d hd]
    · rfl

/-- Conjugation by `X_c` flips bit `c` of both basis states of a two-level matrix. -/
theorem X_mul_twoLevel_mul_X (c : Fin n) (i j : Fin (2 ^ n)) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 n c pauliX * twoLevel i j B * embedGate1 n c pauliX =
      twoLevel (flip c i) (flip c j) B := by
  have h := pmat_mul_twoLevel_mul_pmat (flipPerm c) i j B
  rw [Function.Involutive.symm_eq_self_of_involutive _ fun x => flip_flip c x] at h
  · rw [embedGate1_pauliX_eq_pmat]
    exact h

/-! ## The gate controlled on all other qubits -/

/-- `|1⟩⟨1|_c` is diagonal with entry `1` exactly at the indices whose bit `c` is `1`. -/
theorem embedGate1_proj1_eq_diagonal (c : Fin n) :
    embedGate1 n c proj1 = diagonal fun x => if bitv c x = true then 1 else 0 := by
  ext r s
  rw [embedGate1_apply, diagonal_apply]
  simp only [proj1_apply, gbit_eq_one_iff]
  by_cases h : r = s
  · subst h
    rw [ite_eq_left (show Match n c r.val r.val from fun _ _ => rfl)]
    simp only [and_self, ite_true]
  · simp only [h, ite_false]
    split_ifs with h1 h2
    · exfalso
      refine h (ext_bitv fun d => ?_)
      by_cases hd : d = c
      · subst hd; rw [h2.1, h2.2]
      · exact (match_iff c r s).mp h1 d hd
    · rfl
    · rfl

theorem prod_proj1_eq_diagonal (cs : List (Fin n)) :
    (cs.map fun c => embedGate1 n c proj1).prod =
      diagonal fun x => if ∀ c ∈ cs, bitv c x = true then 1 else 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, ih, embedGate1_proj1_eq_diagonal, diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [List.forall_mem_cons]
    by_cases h1 : bitv c x = true <;> by_cases h2 : ∀ c ∈ cs, bitv c x = true <;> simp [h1, h2]

/-- The qubits other than `q`. -/
def others (q : Fin n) : List (Fin n) := (List.finRange n).filter (· ≠ q)

theorem others_nodup (q : Fin n) : (others q).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_others {q c : Fin n} : c ∈ others q ↔ c ≠ q := by
  simp [others]

/-- The basis index with every bit `1`. -/
def ones (n : ℕ) : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) one_pos⟩

theorem bitv_ones (c : Fin n) : bitv c (ones n) = true := by
  simp only [bitv, ones, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact pos_lt c

theorem mem_pair_iff (q : Fin n) (k : Fin (2 ^ n)) :
    (∀ c ∈ others q, bitv c k = true) ↔ k = flip q (ones n) ∨ k = ones n := by
  constructor
  · intro h
    by_cases hq : bitv q k = true
    · right
      refine ext_bitv fun d => ?_
      by_cases hd : d = q
      · subst hd; rw [hq, bitv_ones]
      · rw [h d (mem_others.mpr hd), bitv_ones]
    · left
      refine ext_bitv fun d => ?_
      rw [bitv_flip, bitv_ones]
      by_cases hd : d = q
      · subst hd; simpa using hq
      · simp [hd, h d (mem_others.mpr hd)]
  · rintro (rfl | rfl) c hc <;> simp [bitv_flip, bitv_ones, mem_others.mp hc]

theorem match_pair_iff (q : Fin n) {k : Fin (2 ^ n)} (hk : k = flip q (ones n) ∨ k = ones n)
    (l : Fin (2 ^ n)) :
    Match n q k.val l.val ↔ (l = flip q (ones n) ∨ l = ones n) := by
  rw [match_iff]
  have hk' := (mem_pair_iff q k).mpr hk
  rw [← mem_pair_iff]
  constructor
  · intro h c hc
    rw [← h c (mem_others.mp hc), hk' c hc]
  · intro h d hd
    rw [hk' d (mem_others.mpr hd), h d (mem_others.mpr hd)]

theorem gbit_pair (q : Fin n) {k : Fin (2 ^ n)} (hk : k = flip q (ones n) ∨ k = ones n) :
    gbit n q k.val = idx (flip q (ones n)) k := by
  rcases hk with rfl | rfl
  · rw [idx, ite_eq_left rfl, Fin.ext_iff, gbit_eq_testBit]
    have := bitv_flip q q (ones n)
    rw [bitv_ones] at this
    simp only [bitv] at this
    simp [this]
  · rw [idx, ite_eq_right (flip_ne q (ones n)).symm, Fin.ext_iff, gbit_eq_testBit]
    have := bitv_ones q
    simp only [bitv] at this
    simp [this]

/-- **The gate on `q` controlled on all other qubits** is the two-level matrix on the basis
states whose other bits are all `1`, the one with bit `q` equal to `0` first. -/
theorem mctrlMatrix_others_eq_twoLevel (q : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    mctrlMatrix (others q) (embedGate1 n q G) = twoLevel (flip q (ones n)) (ones n) G := by
  rw [mctrlMatrix_eq, prod_proj1_eq_diagonal]
  ext k l
  rw [Matrix.add_apply, diagonal_mul, Matrix.sub_apply, embedGate1_apply, twoLevel,
    Matrix.of_apply]
  by_cases hk : k = flip q (ones n) ∨ k = ones n
  · rw [ite_eq_left ((mem_pair_iff q k).mpr hk)]
    by_cases hl : l = flip q (ones n) ∨ l = ones n
    · rw [ite_eq_left ((match_pair_iff q hk l).mpr hl), ite_eq_left ⟨hk, hl⟩, gbit_pair q hk,
        gbit_pair q hl]
      ring
    · rw [ite_eq_right (fun h => hl ((match_pair_iff q hk l).mp h)), ite_eq_right (fun h => hl h.2)]
      have hkl : k ≠ l := fun h => hl (h ▸ hk)
      simp [hkl]
  · rw [ite_eq_right (fun h => hk ((mem_pair_iff q k).mp h)),
      ite_eq_right (show ¬((k = flip q (ones n) ∨ k = ones n) ∧ (l = flip q (ones n) ∨ l = ones n))
        from fun h => hk h.1)]
    simp [Matrix.one_apply]

/-! ## Products of multi-controlled gates -/

/-- `V` is a single-qubit unitary on `q` controlled on a list of distinct other qubits. -/
def IsMCtrlGate (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∃ (q : Fin n) (cs : List (Fin n)) (B : Matrix (Fin 2) (Fin 2) ℂ),
    B ∈ unitaryGroup (Fin 2) ℂ ∧ cs.Nodup ∧ q ∉ cs ∧ V = mctrlMatrix cs (embedGate1 n q B)

/-- `M` is a product of multi-controlled single-qubit unitaries. -/
def IsMCtrlProd (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∃ L : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), (∀ V ∈ L, IsMCtrlGate V) ∧ L.prod = M

theorem IsMCtrlProd.one : IsMCtrlProd (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  ⟨[], by simp, rfl⟩

theorem IsMCtrlProd.mul {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : IsMCtrlProd M)
    (hN : IsMCtrlProd N) : IsMCtrlProd (M * N) := by
  obtain ⟨L, hL, rfl⟩ := hM
  obtain ⟨L', hL', rfl⟩ := hN
  refine ⟨L ++ L', fun V hV => ?_, List.prod_append⟩
  rcases List.mem_append.mp hV with h | h
  · exact hL V h
  · exact hL' V h

theorem IsMCtrlProd.of_gate {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hV : IsMCtrlGate V) :
    IsMCtrlProd V :=
  ⟨[V], by simpa using hV, by simp⟩

theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose]; exact CatCrypt.Quantum.GateUnitarity.pauliX_unitary)

theorem isMCtrlGate_X (c : Fin n) : IsMCtrlGate (embedGate1 n c pauliX) :=
  ⟨c, [], pauliX, pauliX_mem_unitaryGroup, List.nodup_nil, List.not_mem_nil, rfl⟩

/-- Flipping the bits of a list of qubits. -/
def flipList (L : List (Fin n)) (x : Fin (2 ^ n)) : Fin (2 ^ n) := L.foldr flip x

theorem flipList_cons (c : Fin n) (L : List (Fin n)) (x : Fin (2 ^ n)) :
    flipList (c :: L) x = flip c (flipList L x) := rfl

theorem bitv_flipList {L : List (Fin n)} (hL : L.Nodup) (d : Fin n) (x : Fin (2 ^ n)) :
    bitv d (flipList L x) = (bitv d x ^^ decide (d ∈ L)) := by
  induction L with
  | nil => simp [flipList]
  | cons c L ih =>
    rw [List.nodup_cons] at hL
    rw [flipList_cons, bitv_flip, ih hL.2]
    by_cases hdc : d = c
    · subst hdc
      simp [hL.1]
    · simp [hdc]

/-- Conjugation by the `X` gates of a list moves a two-level matrix to the flipped pair. -/
theorem twoLevel_flipList_isMCtrlProd (L : List (Fin n)) (i j : Fin (2 ^ n))
    (B : Matrix (Fin 2) (Fin 2) ℂ) (h : IsMCtrlProd (twoLevel i j B)) :
    IsMCtrlProd (twoLevel (flipList L i) (flipList L j) B) := by
  induction L with
  | nil => exact h
  | cons c L ih =>
    rw [flipList_cons, flipList_cons, ← X_mul_twoLevel_mul_X]
    exact ((IsMCtrlProd.of_gate (isMCtrlGate_X c)).mul ih).mul
      (IsMCtrlProd.of_gate (isMCtrlGate_X c))

/-- **Neighbouring basis states.** A two-level unitary on `u` and `u` with the bit of qubit
`q` flipped is a product of `X` gates and one single-qubit unitary on `q` controlled on all
other qubits. -/
theorem twoLevel_flip_isMCtrlProd (q : Fin n) (u : Fin (2 ^ n)) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) : IsMCtrlProd (twoLevel u (flip q u) B) := by
  set L := (others q).filter fun c => bitv c u = false with hLdef
  have hL : L.Nodup := (others_nodup q).filter _
  have hmem : ∀ d, d ∈ L ↔ d ≠ q ∧ bitv d u = false := by
    intro d
    simp [hLdef, mem_others]
  have hbase : ∀ {C : Matrix (Fin 2) (Fin 2) ℂ}, C ∈ unitaryGroup (Fin 2) ℂ →
      IsMCtrlProd (twoLevel (flipList L (flip q (ones n))) (flipList L (ones n)) C) := by
    intro C hC
    refine twoLevel_flipList_isMCtrlProd L _ _ C (IsMCtrlProd.of_gate ?_)
    rw [← mctrlMatrix_others_eq_twoLevel]
    exact ⟨q, others q, C, hC, others_nodup q, fun h => mem_others.mp h rfl, rfl⟩
  by_cases hq : bitv q u = true
  · have h1 : flipList L (ones n) = u := ext_bitv fun d => by
      rw [bitv_flipList hL, bitv_ones]
      by_cases hd : d = q
      · subst hd; simp [hmem, hq]
      · cases hu : bitv d u <;> simp [hmem, hd, hu]
    have h2 : flipList L (flip q (ones n)) = flip q u := ext_bitv fun d => by
      rw [bitv_flipList hL, bitv_flip, bitv_flip, bitv_ones]
      by_cases hd : d = q
      · subst hd; simp [hmem, hq]
      · cases hu : bitv d u <;> simp [hmem, hd, hu]
    rw [twoLevel_comm (flip_ne q u).symm, ← h2, ← h1]
    exact hbase ((mul_mem (mul_mem pauliX_mem_unitaryGroup hB) pauliX_mem_unitaryGroup))
  · have h1 : flipList L (flip q (ones n)) = u := ext_bitv fun d => by
      rw [bitv_flipList hL, bitv_flip, bitv_ones]
      by_cases hd : d = q
      · subst hd; simp [hmem, hq]
      · cases hu : bitv d u <;> simp [hmem, hd, hu]
    have h2 : flipList L (ones n) = flip q u := ext_bitv fun d => by
      rw [bitv_flipList hL, bitv_flip, bitv_ones]
      by_cases hd : d = q
      · subst hd; simp [hmem, hq]
      · cases hu : bitv d u <;> simp [hmem, hd, hu]
    rw [← h2, ← h1]
    exact hbase hB

/-- The number of qubits on which two basis indices differ. -/
def hdist (x y : Fin (2 ^ n)) : ℕ := (Finset.univ.filter fun c : Fin n => bitv c x ≠ bitv c y).card

/-- **Gray-code reduction.** Every two-level unitary on `n` qubits is a product of
multi-controlled single-qubit unitaries. -/
theorem twoLevel_isMCtrlProd {i j : Fin (2 ^ n)} (hij : i ≠ j) {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B ∈ unitaryGroup (Fin 2) ℂ) : IsMCtrlProd (twoLevel i j B) := by
  suffices h : ∀ m, ∀ i j : Fin (2 ^ n), hdist i j = m → i ≠ j → IsMCtrlProd (twoLevel i j B) from
    h _ i j rfl hij
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i j hm hij
    obtain ⟨q, hq⟩ : ∃ q, bitv q i ≠ bitv q j := by
      by_contra hc
      push Not at hc
      exact hij (ext_bitv hc)
    by_cases hk : flip q i = j
    · rw [← hk]
      exact twoLevel_flip_isMCtrlProd q i hB
    · have hki : flip q i ≠ i := flip_ne q i
      have hji : j ≠ i := Ne.symm hij
      have hconj := pmat_mul_twoLevel_mul_pmat (Equiv.swap i (flip q i)) (flip q i) j B
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hji (Ne.symm hk),
        Equiv.symm_swap, pmat_swap hki.symm] at hconj
      rw [← hconj]
      have hT := twoLevel_flip_isMCtrlProd q i pauliX_mem_unitaryGroup
      refine (hT.mul (ih (hdist (flip q i) j) ?_ _ _ rfl hk)).mul hT
      rw [← hm]
      have hsub : (Finset.univ.filter fun c : Fin n => bitv c (flip q i) ≠ bitv c j) ⊆
          (Finset.univ.filter fun c : Fin n => bitv c i ≠ bitv c j).erase q := by
        intro d hd
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hd ⊢
        rw [bitv_flip] at hd
        by_cases hdq : d = q
        · subst hdq
          cases hi : bitv d i <;> cases hj : bitv d j <;> simp_all
        · simp_all
      have hq' : q ∈ Finset.univ.filter fun c : Fin n => bitv c i ≠ bitv c j := by simpa using hq
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hq')

/-- **Universality of multi-controlled single-qubit gates.** Every unitary on `n ≥ 1` qubits
is a product of single-qubit unitaries controlled on lists of other qubits. -/
theorem unitary_isMCtrlProd (hn : 1 ≤ n) {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) : IsMCtrlProd U := by
  obtain ⟨L, hL, rfl⟩ := qubit_unitary_eq_prod_twoLevel hn hU
  clear hU
  induction L with
  | nil => exact IsMCtrlProd.one
  | cons V L ih =>
    rw [List.prod_cons]
    refine IsMCtrlProd.mul ?_ (ih fun W hW => hL W (List.mem_cons_of_mem V hW))
    obtain ⟨i, j, hij, B, hB, rfl⟩ := hL V List.mem_cons_self
    exact twoLevel_isMCtrlProd hij hB

end CatCrypt.Quantum.TwoLevelGates
