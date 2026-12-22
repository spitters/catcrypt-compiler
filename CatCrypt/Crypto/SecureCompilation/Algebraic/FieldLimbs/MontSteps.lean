/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont

/-!
# Montgomery reduction steps for special moduli

Two forms of one word of Montgomery reduction (`Mont.redcStepK`), each chosen by a
condition on the modulus `p` of a record `LimbParams n`:

* form G, for `p ≡ -1 (mod 2^64)`: the digit `m` is the low limb of the accumulator
  `A` (`nInv = 1`), and `(A + m p) / 2^64 = A / 2^64 + m ((p + 1) / 2^64)`, so the
  step multiplies `m` by the `n` digits of `(p + 1) / 2^64` and forms no low product;
* form N, for `p = 2^(64n) - c`: `A + m p = A + m 2^(64n) - m c`, so the step adds `m` at
  limb `n` and subtracts the product of `m` and the digits of `c`, whose word count
  `cLen` may be below `n`.

Both steps meet the statement of `Mont.redcStepK_denote`. The selector `redcStepSK`
takes form G when `stepGOk` holds, form N when `stepNOk` holds and the plain step
otherwise; the chain `redcChainSK`, the reduction `redcFinSK` and the blocks
`mulBlkS`, `sqrBlkS` have the statements of their plain counterparts.

## Main definitions

* `stepGOk`, `pHi`, `redcStepGK`: form G.
* `cN`, `cLen`, `stepNOk`, `redcStepNK`: form N.
* `redcStepSK`, `redcChainSK`, `redcFinSK`, `mulBlkS`, `sqrBlkS`: the selection.

## Main results

* `redcStepGK_denote`, `redcStepNK_denote`, `redcStepSK_denote`: one reduction word.
* `redcFinSK_denote`, `mulBlkS_denote`, `sqrBlkS_denote`: the statements of
  `redcFinK_denote`, `mulBlk_denote` and `sqrBlk_denote`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519
  (w64 w1 MC lk lk1 eBin eConst eBit eConst_denote eBit_denote eBin_denote Pres Pres.id
    Pres.comp bindK bindK_denote nv nv_nil nv_cons nv_map nv_append nv_lt
    constsK constsK_denote limbsNat addK addK_denote mulRowK mulRowK_denote
    xorR xorR_denote adcR adcR_denote)

variable {n : Nat} (P : LimbParams n)

/-! ## Form G: `p ≡ -1 (mod 2^64)` -/

/-- The condition of form G: the low limb of `p` is `2^64 - 1`. -/
def stepGOk : Bool := decide (P.p % 2 ^ 64 = 2 ^ 64 - 1)

/-- The quotient `(p + 1) / 2^64`, exact when `stepGOk` holds. -/
def pHi : Nat := (P.p + 1) / 2 ^ 64

/-- The quotient `pHi` has at most `n` words. -/
theorem pHi_lt : pHi P < 2 ^ (64 * n) := by
  have hp := P.p_lt
  unfold pHi
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have : 2 ^ (64 * n) * 1 < 2 ^ (64 * n) * 2 ^ 64 :=
    Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
  omega

/-- Under the condition of form G, `pHi · 2^64 = p + 1`. -/
theorem pHi_mul (hG : P.p % 2 ^ 64 = 2 ^ 64 - 1) : pHi P * 2 ^ 64 = P.p + 1 := by
  unfold pHi
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (by omega))

/-- One word of Montgomery reduction in form G on `2n + 1` limbs `acc` of value `A`: the
    digit `m` is the low limb of `acc`, and the result is the upper `2n` limbs of `acc`
    followed by a zero limb, plus `m` times the `n` digits of `pHi`. -/
def redcStepGK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  bindK (eConst 0) fun r₁ z =>
  constsK (digits n (pHi P)) fun r₂ PL =>
  mulRowK PL (r₂ ((acc.map fun v => r₁ v).headD z)) fun r₃ row =>
  addK ((acc.tail.map fun v => r₃ (r₂ (r₁ v))) ++ [r₃ (r₂ z)])
    (row ++ List.replicate n (r₃ (r₂ z))) fun r₄ S _ =>
  k (fun v => r₄ (r₃ (r₂ (r₁ v)))) S

/-- Under the condition of form G, `redcStepGK` meets the statement of
    `redcStepK_denote`. -/
theorem redcStepGK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (hG : P.p % 2 ^ 64 = 2 ^ 64 - 1) (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hlen : acc.length = 2 * n + 1)
    (hA : nv W acc < 2 ^ (64 * n) * 2 ^ (64 * n))
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = 2 * n + 1 →
      (∃ m, m < 2 ^ 64 ∧ nv W' out * 2 ^ 64 = nv W acc + m * P.p) →
      (k r out).denote W' = G) :
    (redcStepGK P acc k).denote W = G := by
  have hp := P.p_lt
  have hB := two_pow_le P
  have hPH := pHi_mul P hG
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, acc = x :: rest := by
    cases acc with
    | nil => simp at hlen
    | cons x rest => exact ⟨x, rest, rfl⟩
  refine bindK_denote _ _ _ _ fun r₁ z W₁ h₁ hz => ?_
  have ez : (lk z W₁).toNat = 0 := by rw [show lk z W₁ = _ from hz, eConst_denote]; rfl
  refine constsK_denote _ _ W₁ G (digits_lt _ _) fun r₂ PL W₂ h₂ hPL hPLv => ?_
  rw [limbsNat_digits _ _ (pHi_lt P)] at hPLv
  rw [digits_length] at hPL
  refine mulRowK_denote PL _ _ W₂ G fun r₃ row W₃ h₃ hrow hrowv => ?_
  set M := (lk x W).toNat with hM
  have ex : (lk (r₂ ((List.map (fun v => r₁ v) (x :: rest)).headD z)) W₂).toNat = M := by
    rw [List.map_cons, List.headD_cons,
      show lk (r₂ (r₁ x)) W₂ = lk x W from (h₂ _).trans (h₁ x)]
  rw [hPLv, ex] at hrowv
  have ez3 : (lk (r₃ (r₂ z)) W₃).toNat = 0 := by
    rw [show lk (r₃ (r₂ z)) W₃ = lk z W₁ from (h₃ _).trans (h₂ z), ez]
  have h123 : Pres (fun v => r₃ (r₂ (r₁ v))) W W₃ := Pres.comp (Pres.comp h₁ h₂) h₃
  have hrl : rest.length = 2 * n := by simp at hlen; omega
  refine addK_denote _ _ _ W₃ G (by simp [hrl, hrow, hPL]; omega)
    fun r₄ S c W₄ h₄ hS hSv => ?_
  rw [nv_append, nv_append, nv_map h123, nv_cons, nv_nil, ez3, nv_replicate W₃ _ ez3,
    hrowv] at hSv
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    Nat.zero_add, hrl, Nat.mul_zero, Nat.add_zero, List.tail_cons] at hSv hS
  have hMlt : M < 2 ^ 64 := (lk x W).isLt
  have hAc : nv W (x :: rest) = M + 2 ^ 64 * nv W rest := nv_cons W x rest
  have hQ : 2 ^ (64 * (2 * n + 1)) = 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    ring_nf
  have hPM : pHi P * M ≤ 2 ^ (64 * n) := by
    have : pHi P * M ≤ pHi P * 2 ^ 64 := Nat.mul_le_mul_left _ hMlt.le
    omega
  have hc := (lk1 c W₄).isLt
  have hS0 : nv W₄ S = nv W rest + pHi P * M := by
    have : (lk1 c W₄).toNat = 0 := by
      by_contra hne
      have : 2 ^ (64 * (2 * n + 1)) * 1 ≤ 2 ^ (64 * (2 * n + 1)) * (lk1 c W₄).toNat :=
        Nat.mul_le_mul_left _ (by omega)
      have h1 : nv W rest < 2 ^ (64 * n) * 2 ^ (64 * n) := by omega
      have h2 : 2 ^ (64 * n) ≤ 2 ^ (64 * n) * 2 ^ (64 * n) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      have h3 : 2 * (2 ^ (64 * n) * 2 ^ (64 * n)) ≤ 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 := by
        rw [Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ (by norm_num)
      omega
    rw [this] at hSv
    omega
  refine hk _ _ W₄ (Pres.comp h123 h₄) (by simp [hS]) ⟨M, hMlt, ?_⟩
  rw [hS0, hAc]
  linear_combination M * hPH

/-! ## Form N: `p = 2^(64n) - c` -/

/-- The complement `c = 2^(64n) - p`. -/
def cN : Nat := 2 ^ (64 * n) - P.p

/-- The number of 64-bit words of `cN`, at most `n`. -/
def cLen : Nat := min ((Nat.log2 (cN P) + 64) / 64) n

/-- The condition of form N: `cN` has fewer words than `p`. -/
def stepNOk : Bool := decide (cLen P < n)

/-- `cLen` is at most `n`. -/
theorem cLen_le : cLen P ≤ n := Nat.min_le_right _ _

/-- The complement `cN` lies below `2^(64 · cLen)`. -/
theorem cN_lt : cN P < 2 ^ (64 * cLen P) := by
  have hp := P.p_lt
  have h1 := P.one_lt
  unfold cLen
  rcases Nat.le_total ((Nat.log2 (cN P) + 64) / 64) n with h | h
  · rw [Nat.min_eq_left h]
    calc cN P < 2 ^ (Nat.log2 (cN P) + 1) := Nat.lt_log2_self
      _ ≤ 2 ^ (64 * ((Nat.log2 (cN P) + 64) / 64)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [Nat.min_eq_right h]
    unfold cN
    omega

/-- One word of Montgomery reduction in form N on `2n + 1` limbs `acc` of value `A`: the
    digit `m = (A mod 2^64) · nInv mod 2^64`, the sum `A + m 2^(64n)`, the difference
    with `m` times the `cLen` digits of `cN` (`A + m p`, whose low limb is zero), and its
    upper `2n` limbs followed by a zero limb. -/
def redcStepNK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  bindK (eConst 0) fun r₁ z =>
  bindK (eConst P.nInv) fun r₂ ni =>
  bindK (eBin .mul ((acc.map fun v => r₂ (r₁ v)).headD (r₂ z)) ni) fun r₃ m =>
  addK (acc.map fun v => r₃ (r₂ (r₁ v)))
    (List.replicate n (r₃ (r₂ z)) ++ [m] ++ List.replicate n (r₃ (r₂ z))) fun r₄ S _ =>
  constsK (digits (cLen P) (cN P)) fun r₅ CL =>
  mulRowK CL (r₅ (r₄ m)) fun r₆ row =>
  bindK (eConst (2 ^ 64 - 1)) fun r₇ mm =>
  xorR r₇ mm (row ++ List.replicate (2 * n - cLen P) (r₆ (r₅ (r₄ (r₃ (r₂ z)))))) fun r₈ ny =>
  bindK (eBit 1) fun r₉ one =>
  adcR (fun v => v) (S.map fun v => r₉ (r₈ (r₇ (r₆ (r₅ v))))) (ny.map fun v => r₉ v) one
    fun r₁₀ D _ =>
  k (fun v => r₁₀ (r₉ (r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ v))))))))))
    (D.tail ++ [r₁₀ (r₉ (r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ z))))))))])

/-- For every modulus, `redcStepNK` meets the statement of `redcStepK_denote`. -/
theorem redcStepNK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hlen : acc.length = 2 * n + 1)
    (hA : nv W acc < 2 ^ (64 * n) * 2 ^ (64 * n))
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = 2 * n + 1 →
      (∃ m, m < 2 ^ 64 ∧ nv W' out * 2 ^ 64 = nv W acc + m * P.p) →
      (k r out).denote W' = G) :
    (redcStepNK P acc k).denote W = G := by
  have hp := P.p_lt
  have hB := two_pow_le P
  have hcl := cLen_le P
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, acc = x :: rest := by
    cases acc with
    | nil => simp at hlen
    | cons x rest => exact ⟨x, rest, rfl⟩
  refine bindK_denote _ _ _ _ fun r₁ z W₁ h₁ hz => ?_
  refine bindK_denote _ _ _ _ fun r₂ ni W₂ h₂ hni => ?_
  refine bindK_denote _ _ _ _ fun r₃ m W₃ h₃ hm => ?_
  have ez : (lk z W₁).toNat = 0 := by rw [show lk z W₁ = _ from hz, eConst_denote]; rfl
  have eni : (lk ni W₂).toNat = P.nInv := by
    rw [show lk ni W₂ = _ from hni, eConst_denote, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt P.nInv_lt
  have ex : (lk (r₂ (r₁ x)) W₂).toNat = nv W (x :: rest) % 2 ^ 64 := by
    rw [show lk (r₂ (r₁ x)) W₂ = lk x W from (h₂ _).trans (h₁ x)]
    exact nv_cons_mod W x rest
  set A := nv W (x :: rest) with hAdef
  set M := A % 2 ^ 64 * P.nInv % 2 ^ 64 with hM
  have em : (lk m W₃).toNat = M := by
    rw [show lk m W₃ = _ from hm, List.map_cons, List.headD_cons, eBin_denote]
    change (lk (r₂ (r₁ x)) W₂ * lk ni W₂).toNat = M
    rw [BitVec.toNat_mul, ex, eni]
  have hMlt : M < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have ez3 : (lk (r₃ (r₂ z)) W₃).toNat = 0 := by
    rw [show lk (r₃ (r₂ z)) W₃ = lk z W₁ from (h₃ _).trans (h₂ z), ez]
  have h123 : Pres (fun v => r₃ (r₂ (r₁ v))) W W₃ := Pres.comp (Pres.comp h₁ h₂) h₃
  have hQ : 2 ^ (64 * (2 * n + 1)) = 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 := by
    rw [← Nat.pow_add, ← Nat.pow_add]
    ring_nf
  have hBB : 2 ^ (64 * n) * 2 ^ 64 ≤ 2 ^ (64 * n) * 2 ^ (64 * n) :=
    Nat.mul_le_mul_left _ hB
  have h2BB : 2 * (2 ^ (64 * n) * 2 ^ (64 * n)) ≤ 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by norm_num)
  have hBM : 2 ^ (64 * n) * M < 2 ^ (64 * n) * 2 ^ 64 :=
    Nat.mul_lt_mul_of_pos_left hMlt (by positivity)
  refine addK_denote _ _ _ W₃ G (by simp at hlen ⊢; omega) fun r₄ S c W₄ h₄ hS hSv => ?_
  have hSv' : nv W₄ S + 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 * (lk1 c W₄).toNat
      = A + 2 ^ (64 * n) * M := by
    rw [nv_map h123, nv_append, nv_append, nv_replicate W₃ _ ez3, nv_cons W₃ m [], nv_nil,
      em] at hSv
    simp only [List.length_map, hlen, hQ, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hSv
    grind
  have hS0 : nv W₄ S = A + 2 ^ (64 * n) * M := by
    have hc := (lk1 c W₄).isLt
    have hlt : A + 2 ^ (64 * n) * M < 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 := by omega
    generalize 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 = Q at hSv' hlt
    generalize (lk1 c W₄).toNat = cv at hSv' hc
    rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl <;> simp at hSv' <;> omega
  have h1to4 : Pres (fun v => r₄ (r₃ (r₂ (r₁ v)))) W W₄ := Pres.comp h123 h₄
  have ez4 : (lk (r₄ (r₃ (r₂ z))) W₄).toNat = 0 := by
    rw [show lk (r₄ (r₃ (r₂ z))) W₄ = lk (r₃ (r₂ z)) W₃ from h₄ _, ez3]
  refine constsK_denote _ _ W₄ G (digits_lt _ _) fun r₅ CL W₅ h₅ hCL hCLv => ?_
  rw [limbsNat_digits _ _ (cN_lt P)] at hCLv
  rw [digits_length] at hCL
  refine mulRowK_denote CL _ _ W₅ G fun r₆ row W₆ h₆ hrow hrowv => ?_
  rw [hCLv, show lk (r₅ (r₄ m)) W₅ = lk m W₃ from (h₅ _).trans (h₄ m), em] at hrowv
  have ez6 : (lk (r₆ (r₅ (r₄ (r₃ (r₂ z))))) W₆).toNat = 0 := by
    rw [show lk (r₆ (r₅ (r₄ (r₃ (r₂ z))))) W₆ = lk (r₄ (r₃ (r₂ z))) W₄ from
      (h₆ _).trans (h₅ _), ez4]
  refine bindK_denote _ _ _ _ fun r₇ mm W₇ h₇ hmm => ?_
  refine xorR_denote r₇ mm _ _ W₆ W₇ G h₇ hmm fun r₈ ny W₈ h₈ hny hnyv => ?_
  have hpad : nv W₆ (row ++ List.replicate (2 * n - cLen P) (r₆ (r₅ (r₄ (r₃ (r₂ z))))))
      = cN P * M := by
    rw [nv_append, nv_replicate W₆ _ ez6, hrowv]
    simp
  have hpl : (row ++ List.replicate (2 * n - cLen P) (r₆ (r₅ (r₄ (r₃ (r₂ z)))))).length
      = 2 * n + 1 := by
    simp [hrow, hCL]
    omega
  rw [hpad, hpl, hQ] at hnyv
  rw [hpl] at hny
  refine bindK_denote _ _ _ _ fun r₉ one W₉ h₉ hone => ?_
  have eone : (lk1 one W₉).toNat = 1 := by rw [show lk1 one W₉ = _ from hone, eBit_denote]; rfl
  have h5to9 : Pres (fun v => r₉ (r₈ (r₇ (r₆ (r₅ v))))) W₄ W₉ :=
    Pres.comp (Pres.comp (Pres.comp (Pres.comp h₅ h₆) h₇) h₈) h₉
  have hSl : S.length = 2 * n + 1 := by simp at hS hlen; omega
  refine adcR_denote (fun v => v) _ _ one _ W₉ W₉ G (Pres.id W₉) (by simp [hSl, hny])
    fun r₁₀ D c' W₁₀ h₁₀ hD hDv => ?_
  rw [nv_map h5to9, nv_map h₉, eone, hS0] at hDv
  simp only [List.length_map, hSl, hQ] at hDv hD
  have hcM : 2 ^ (64 * n) * M = P.p * M + cN P * M := by
    have : P.p + cN P = 2 ^ (64 * n) := by unfold cN; omega
    rw [← this, Nat.add_mul]
  have hpM : P.p * M ≤ 2 ^ (64 * n) * M := Nat.mul_le_mul_right _ hp.le
  have hDl := nv_lt W₁₀ D
  rw [hD, hQ] at hDl
  have hD0 : nv W₁₀ D = A + P.p * M := by
    have hc' := (lk1 c' W₁₀).isLt
    have hlt : A + P.p * M < 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 := by omega
    rw [hcM] at hDv
    generalize 2 ^ (64 * n) * 2 ^ (64 * n) * 2 ^ 64 = Q at hDv hDl hlt hnyv
    generalize (lk1 c' W₁₀).toNat = cv at hDv hc'
    rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl <;> simp at hDv <;> omega
  obtain ⟨d₀, Dt, rfl⟩ : ∃ d₀ Dt, D = d₀ :: Dt := by
    cases D with
    | nil => simp at hD
    | cons d₀ Dt => exact ⟨d₀, Dt, rfl⟩
  have hdig : (A + M * P.p) % 2 ^ 64 = 0 := redc_digit P _
  have hd₀ : (lk d₀ W₁₀).toNat = 0 := by
    rw [nv_cons_mod W₁₀ d₀ Dt, hD0, Nat.mul_comm P.p M, hdig]
  have hz10 : (lk (r₁₀ (r₉ (r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ z))))))))) W₁₀).toNat = 0 := by
    rw [show lk (r₁₀ (r₉ (r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ z))))))))) W₁₀
      = lk (r₆ (r₅ (r₄ (r₃ (r₂ z))))) W₆ from
      (h₁₀ _).trans ((h₉ _).trans ((h₈ _).trans (h₇ _))), ez6]
  refine hk _ _ W₁₀ (Pres.comp (Pres.comp h1to4 h5to9) h₁₀) (by simp at hD ⊢; omega)
    ⟨M, hMlt, ?_⟩
  rw [List.tail_cons, nv_append, nv_cons, nv_nil, hz10]
  rw [nv_cons, hd₀] at hD0
  simp only [Nat.mul_zero, Nat.add_zero]
  rw [Nat.mul_comm M P.p]
  omega

/-! ## Selection by the record -/

/-- `stepGOk` decides `p ≡ -1 (mod 2^64)`. -/
theorem stepGOk_iff : stepGOk P = true ↔ P.p % 2 ^ 64 = 2 ^ 64 - 1 := by
  simp [stepGOk]

/-- One word of Montgomery reduction in the form the record selects: form G when
    `stepGOk`, else form N when `stepNOk`, else the plain step `redcStepK`. -/
def redcStepSK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  if stepGOk P then redcStepGK P acc k
  else if stepNOk P then redcStepNK P acc k
  else redcStepK P acc k

/-- The selected step meets the statement of `redcStepK_denote`. -/
theorem redcStepSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hlen : acc.length = 2 * n + 1)
    (hA : nv W acc < 2 ^ (64 * n) * 2 ^ (64 * n))
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = 2 * n + 1 →
      (∃ m, m < 2 ^ 64 ∧ nv W' out * 2 ^ 64 = nv W acc + m * P.p) →
      (k r out).denote W' = G) :
    (redcStepSK P acc k).denote W = G := by
  unfold redcStepSK
  split
  · next h => exact redcStepGK_denote P ((stepGOk_iff P).mp h) acc k W G hlen hA hk
  · split
    · exact redcStepNK_denote P acc k W G hlen hA hk
    · exact redcStepK_denote P acc k W G hlen hA hk

/-- `s` words of Montgomery reduction, each in the form the record selects. -/
def redcChainSK : {Γ : Ctxt jasminDialect} → {ts : List JasminTy} → Nat →
    List (Var Γ w64) →
    (∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) → MC Γ ts
  | _, _, 0, acc, k => k (fun v => v) acc
  | _, _, s + 1, acc, k =>
      redcStepSK P acc fun r₁ A =>
      redcChainSK s A fun r₂ out => k (fun v => r₂ (r₁ v)) out

/-- `s` selected words of Montgomery reduction from `A < 2^(128n)` give
    `out · 2^(64s) = A + M p` with `M < 2^(64s)`, as `redcChainK_denote`. -/
theorem redcChainSK_denote : ∀ (s : Nat) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (acc : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts),
    acc.length = 2 * n + 1 → nv W acc < 2 ^ (64 * n) * 2 ^ (64 * n) →
    (∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = 2 * n + 1 →
      nv W' out < 2 ^ (64 * n) * 2 ^ (64 * n) →
      (∃ M, M < 2 ^ (64 * s) ∧ nv W' out * 2 ^ (64 * s) = nv W acc + M * P.p) →
      (k r out).denote W' = G) →
    (redcChainSK P s acc k).denote W = G
  | 0, _, _, acc, _, W, _, hlen, hA, hk => by
      rw [redcChainSK]
      exact hk _ acc W (Pres.id W) hlen hA ⟨0, by simp, by simp⟩
  | s + 1, _, _, acc, k, W, G, hlen, hA, hk => by
      rw [redcChainSK]
      refine redcStepSK_denote P acc _ W G hlen hA fun r₁ A₁ W₁ h₁ hA₁ ⟨m, hm, e₁⟩ => ?_
      have hb := redc_step_bound _ _ _ _ _ (two_pow_le P) P.p_lt hA hm e₁
      refine redcChainSK_denote s A₁ _ W₁ G hA₁ hb
        fun r₂ out W₂ h₂ hout hlt ⟨M, hM, e₂⟩ => ?_
      refine hk _ out W₂ (Pres.comp h₁ h₂) hout hlt ⟨m + 2 ^ 64 * M, ?_, ?_⟩
      · rw [two_pow_succ]
        omega
      · rw [two_pow_succ]
        linear_combination 2 ^ 64 * e₂ + e₁

/-- `n` selected words of Montgomery reduction of the `2n` limbs `T` extended by a zero
    limb, and one conditional subtraction on the low `n + 1` limbs. -/
def redcFinSK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (T : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  bindK (eConst 0) fun r₂ z =>
  redcChainSK P n (T.map (fun v => r₂ v) ++ [z]) fun r₃ A =>
  csubPCK P (A.take (n + 1)) fun r₄ out =>
  k (fun v => r₄ (r₃ (r₂ v))) out

/-- The statement of `redcFinK_denote` for the selected steps. -/
theorem redcFinSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (T : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hT : T.length = 2 * n)
    (hTv : nv W T < P.p * P.p)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n → nv W' out < P.p →
      nv W' out * 2 ^ (64 * n) ≡ nv W T [MOD P.p] →
      (k r out).denote W' = G) :
    (redcFinSK P T k).denote W = G := by
  have hp := P.p_lt
  have hB := two_pow_le P
  have hB1 := two_pow_succ n
  have hn := n_pos P
  have hTB : nv W T < 2 ^ (64 * n) * 2 ^ (64 * n) :=
    lt_of_lt_of_le hTv (Nat.mul_le_mul hp.le hp.le)
  refine bindK_denote _ _ _ _ fun r₂ z W₂ h₂ hz => ?_
  have ez : (lk z W₂).toNat = 0 := by rw [show lk z W₂ = _ from hz, eConst_denote]; rfl
  have hA0 : nv W₂ (T.map (fun v => r₂ v) ++ [z]) = nv W T := by
    rw [nv_append, nv_map h₂, nv_cons, nv_nil, ez]
    simp
  refine redcChainSK_denote P n _ _ W₂ G (by simp [hT]) (by rw [hA0]; exact hTB)
    fun r₃ A W₃ h₃ hA _ ⟨M, hM, e⟩ => ?_
  rw [hA0] at e
  have hlt : nv W₃ A < 2 * P.p := redc_bound _ _ _ _ _ hTv hp hM e
  have htake : nv W₃ (A.take (n + 1)) = nv W₃ A :=
    nv_take W₃ A (n + 1) (by omega) (by omega)
  have hlt' : nv W₃ (A.take (n + 1)) < P.p + 2 ^ (64 * n) := by
    rw [htake]
    omega
  refine csubPCK_denote P (A.take (n + 1)) _ W₃ G (by simp [hA]; omega) hlt'
    fun r₄ out W₄ h₄ hout hv => ?_
  refine hk _ out W₄ (Pres.comp (Pres.comp h₂ h₃) h₄) hout ?_ ?_
  · rw [hv, htake, csub_eq_mod P _ hlt]
    exact Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one P.one_lt)
  · rw [hv, htake, csub_eq_mod P _ hlt]
    unfold Nat.ModEq
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, e, Nat.add_mul_mod_self_right]

/-- Montgomery multiplication on `n` limbs with the selected reduction steps. -/
def mulMKS {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs ys : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  prodNK xs ys fun r₁ T => redcFinSK P T fun r₂ out => k (fun v => r₂ (r₁ v)) out

/-- The statement of `mulMK_denote` for the selected steps. -/
theorem mulMKS_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs ys : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hxs : xs.length = n) (hys : ys.length = n)
    (hx : nv W xs < P.p) (hy : nv W ys < P.p)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n → nv W' out < P.p →
      nv W' out * 2 ^ (64 * n) ≡ nv W xs * nv W ys [MOD P.p] →
      (k r out).denote W' = G) :
    (mulMKS P xs ys k).denote W = G :=
  prodNK_denote xs ys _ W G hxs (by have := n_pos P; omega) fun r₁ T W₁ h₁ hT hTv =>
    redcFinSK_denote P T _ W₁ G (by rw [hT, hys]; ring) (by rw [hTv]; exact Nat.mul_lt_mul'' hx hy)
      fun r₂ out W₂ h₂ hout hlt hmod =>
        hk _ out W₂ (Pres.comp h₁ h₂) hout hlt (by rwa [hTv] at hmod)

/-- Montgomery squaring on `n` limbs with the selected reduction steps. -/
def sqrMKS {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  sqrNK xs fun r₁ T => redcFinSK P T fun r₂ out => k (fun v => r₂ (r₁ v)) out

/-- The statement of `sqrMK_denote` for the selected steps. -/
theorem sqrMKS_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hxs : xs.length = n) (hx : nv W xs < P.p)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n → nv W' out < P.p →
      nv W' out * 2 ^ (64 * n) ≡ nv W xs * nv W xs [MOD P.p] →
      (k r out).denote W' = G) :
    (sqrMKS P xs k).denote W = G :=
  sqrNK_denote xs _ W G hxs fun r₁ T W₁ h₁ hT hTv =>
    redcFinSK_denote P T _ W₁ G (by rw [hT]; ring) (by rw [hTv]; exact Nat.mul_lt_mul'' hx hx)
      fun r₂ out W₂ h₂ hout hlt hmod =>
        hk _ out W₂ (Pres.comp h₁ h₂) hout hlt (by rwa [hTv] at hmod)

section Blocks

variable {Γ : Ctxt jasminDialect}

/-- The Montgomery multiplication block with the reduction steps the record selects. -/
def mulBlkS (xs ys : List (Var Γ w64)) : MC Γ (Rn n) :=
  mulMKS P xs ys fun _ out => retN n out

/-- The Montgomery squaring block with the reduction steps the record selects. -/
def sqrBlkS (xs : List (Var Γ w64)) : MC Γ (Rn n) :=
  sqrMKS P xs fun _ out => retN n out

variable (W : Valuation Γ)

/-- On the Montgomery forms of `x` and `y`, `mulBlkS` gives the encoding of `x * y`. -/
theorem mulBlkS_denote (xs ys : List (Var Γ w64)) (hxs : xs.length = n) (hys : ys.length = n)
    (x y : ZMod P.p) (hx : nv W xs = (x * R P).val) (hy : nv W ys = (y * R P).val) :
    (mulBlkS P xs ys).denote W = enc P (x * y) :=
  mulMKS_denote P xs ys _ W _ hxs hys (by rw [hx]; exact val_lt P _) (by rw [hy]; exact val_lt P _)
    fun _ out W' _ hout hlt hmod => by
      rw [retN_denote _ out W' hout, enc, mont_val_eq P x y _ hlt (by rwa [hx, hy] at hmod)]

/-- On the Montgomery form of `x`, `sqrBlkS` gives the encoding of `x * x`. -/
theorem sqrBlkS_denote (xs : List (Var Γ w64)) (hxs : xs.length = n) (x : ZMod P.p)
    (hx : nv W xs = (x * R P).val) :
    (sqrBlkS P xs).denote W = enc P (x * x) :=
  sqrMKS_denote P xs _ W _ hxs (by rw [hx]; exact val_lt P _)
    fun _ out W' _ hout hlt hmod => by
      rw [retN_denote _ out W' hout, enc, mont_val_eq P x x _ hlt (by rwa [hx] at hmod)]

end Blocks

end CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont
