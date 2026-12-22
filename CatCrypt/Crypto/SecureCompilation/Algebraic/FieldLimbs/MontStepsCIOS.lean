/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.MontSteps
public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.MontCIOS

/-!
# The interleaved Montgomery product with the reduction word of form N

Form N of a reduction word (`MontSteps`) for a modulus `p = 2^(64n) - c` inside the
interleaved product `ciosMK`: the accumulator `S` of `n + 2` limbs and value `V` takes
`m · 2^(64n)` on its two upper limbs, and the product of `m` and the `cLen` digits of `c`
is subtracted, as the addition of its complement with carry one, so that the word costs
`cLen` wide products in place of the `n` of `ciosRedK`. The word `ciosRedNK` meets the
statement of `ciosRedK_denote` at every modulus; the selector `ciosRedSK` takes it when
`stepNOk` holds. The rows `ciosRowsSK`, the product `ciosMSK` and the blocks `mulBlkIS`
and `mulBlkRouteS` have the statements of their counterparts in `MontCIOS`; the route
takes the interleaved block when `interleaveSOk` holds.

## Main definitions

* `ciosRedNK`: one reduction word of form N on `n + 2` limbs.
* `ciosRedSK`, `ciosRowsSK`, `ciosMSK`: the selection, the rows and the product.
* `interleaveSOk`, `mulBlkIS`, `mulBlkRouteS`: the condition of the interleaved form, the
  interleaved block and the block of the field route.

## Main results

* `redcN_value`: the value of the last sum of form N, over the naturals.
* `ciosRedNK_denote`, `ciosRedSK_denote`: the statement of `ciosRedK_denote`.
* `ciosMSK_denote`, `mulBlkIS_denote`, `mulBlkRouteS_denote`: the statements of
  `ciosMK_denote`, `mulBlkI_denote` and `mulBlkRoute_denote`.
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

/-! ## 1. The reduction word of form N -/

/-- The value of the last sum of form N: `B M` is added on the upper limbs and the
    complement `ny` of `C M` with carry one, so the sum exceeds `V + P M` by the modulus
    `Q` of the limbs, which is the outgoing carry `c`. -/
theorem redcN_value (D Q c V A B a M ny PM CM : Nat) (hc : c < 2) (hD : D < Q)
    (e : D + Q * c = A + (B * a + B * M) + ny + 1) (hny : ny + CM + 1 = Q)
    (hBM : B * M = PM + CM) (hV : V = A + B * a) : D = V + PM := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · omega
  · omega

/-- One reduction word of form N on the `n + 2` limbs `S` of value `V`: the digit
    `m = (V mod 2^64) · nInv mod 2^64` from the word `ni = nInv`, the sum of the two upper
    limbs of `S` and `m`, the complement of `m` times the `cLen` digits of `cN`, added
    with carry one to `V + m 2^(64n)` (this gives `V + m p`, whose low limb is zero), and
    its upper `n + 1` limbs; `z` is a zero word. -/
def ciosRedNK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (S : List (Var Γ w64))
    (ni z : Var Γ w64)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  bindK (eBin .mul (S.headD z) ni) fun r₁ m =>
  addK ((S.drop n).map fun v => r₁ v) [m, r₁ z] fun r₂ H _ =>
  constsK (digits (cLen P) (cN P)) fun r₃ CL =>
  mulRowK CL (r₃ (r₂ m)) fun r₄ row =>
  bindK (eConst (2 ^ 64 - 1)) fun r₅ mm =>
  xorR r₅ mm (row ++ List.replicate (n + 1 - cLen P) (r₄ (r₃ (r₂ (r₁ z))))) fun r₆ ny =>
  bindK (eBit 1) fun r₇ one =>
  adcR (fun v => v) (((S.take n).map fun v => r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ v)))))))
      ++ H.map fun v => r₇ (r₆ (r₅ (r₄ (r₃ v))))) (ny.map fun v => r₇ v) one fun r₈ D _ =>
  k (fun v => r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ v)))))))) D.tail

/-- At every modulus, `ciosRedNK` meets the statement of `ciosRedK_denote`. -/
theorem ciosRedNK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (S : List (Var Γ w64)) (ni z : Var Γ w64)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hlen : S.length = n + 2)
    (hni : (lk ni W).toNat = P.nInv) (hz : (lk z W).toNat = 0)
    (hV : nv W S < 2 ^ 64 * (2 * P.p))
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n + 1 →
      (∃ m, m < 2 ^ 64 ∧ nv W' out * 2 ^ 64 = nv W S + m * P.p) →
      (k r out).denote W' = G) :
    (ciosRedNK P S ni z k).denote W = G := by
  have hp := P.p_lt
  have hcl := cLen_le P
  have hQ := two_pow_add_two n
  have hdl : (S.drop n).length = 2 := by simp [hlen]
  have htl : (S.take n).length = n := by simp [hlen]
  have hsplit : nv W S = nv W (S.take n) + 2 ^ (64 * n) * nv W (S.drop n) := by
    conv_lhs => rw [← List.take_append_drop n S]
    rw [nv_append, htl]
  have hHi : nv W (S.drop n) < 2 ^ 65 := by
    have h1 : 2 ^ 64 * (2 * P.p) ≤ 2 ^ (64 * n) * 2 ^ 65 := by omega
    exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ (64 * n)) (by omega)
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, S = x :: rest := by
    cases S with
    | nil => simp at hlen
    | cons x rest => exact ⟨x, rest, rfl⟩
  refine bindK_denote _ _ _ _ fun r₁ m W₁ h₁ hm => ?_
  set M := nv W (x :: rest) % 2 ^ 64 * P.nInv % 2 ^ 64 with hM
  have em : (lk m W₁).toNat = M := by
    rw [show lk m W₁ = _ from hm, List.headD_cons, eBin_denote]
    change (lk x W * lk ni W).toNat = M
    rw [BitVec.toNat_mul, nv_cons_mod W x rest, hni]
  have hMlt : M < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have ez1 : (lk (r₁ z) W₁).toNat = 0 := by rw [show lk (r₁ z) W₁ = lk z W from h₁ z, hz]
  refine addK_denote _ _ _ W₁ G (by simp only [List.length_map, hdl, List.length_cons,
    List.length_nil]) fun r₂ H c W₂ h₂ hH hHv => ?_
  rw [nv_map h₁, nv_cons, nv_cons, nv_nil, em, ez1, List.length_map, hdl] at hHv
  have hH0 : nv W₂ H = nv W ((x :: rest).drop n) + M := by
    have hc := (lk1 c W₂).isLt
    generalize (lk1 c W₂).toNat = cv at hHv hc
    rcases (by omega : cv = 0 ∨ cv = 1) with rfl | rfl <;> simp at hHv <;> omega
  have h12 : Pres (fun v => r₂ (r₁ v)) W W₂ := Pres.comp h₁ h₂
  refine constsK_denote _ _ W₂ G (digits_lt _ _) fun r₃ CL W₃ h₃ hCL hCLv => ?_
  rw [limbsNat_digits _ _ (cN_lt P)] at hCLv
  rw [digits_length] at hCL
  refine mulRowK_denote CL _ _ W₃ G fun r₄ row W₄ h₄ hrow hrowv => ?_
  rw [hCLv, show lk (r₃ (r₂ m)) W₃ = lk m W₁ from (h₃ _).trans (h₂ m), em] at hrowv
  have ez4 : (lk (r₄ (r₃ (r₂ (r₁ z)))) W₄).toNat = 0 := by
    rw [show lk (r₄ (r₃ (r₂ (r₁ z)))) W₄ = lk (r₁ z) W₁ from
      (h₄ _).trans ((h₃ _).trans (h₂ _)), ez1]
  refine bindK_denote _ _ _ _ fun r₅ mm W₅ h₅ hmm => ?_
  refine xorR_denote r₅ mm _ _ W₄ W₅ G h₅ hmm fun r₆ ny W₆ h₆ hny hnyv => ?_
  have hpad : nv W₄ (row ++ List.replicate (n + 1 - cLen P) (r₄ (r₃ (r₂ (r₁ z)))))
      = cN P * M := by
    rw [nv_append, nv_replicate W₄ _ ez4, hrowv]
    simp
  have hpl : (row ++ List.replicate (n + 1 - cLen P) (r₄ (r₃ (r₂ (r₁ z))))).length
      = n + 2 := by
    simp [hrow, hCL]
    omega
  rw [hpad, hpl, hQ] at hnyv
  rw [hpl] at hny
  refine bindK_denote _ _ _ _ fun r₇ one W₇ h₇ hone => ?_
  have eone : (lk1 one W₇).toNat = 1 := by rw [show lk1 one W₇ = _ from hone, eBit_denote]; rfl
  have h3to7 : Pres (fun v => r₇ (r₆ (r₅ (r₄ (r₃ v))))) W₂ W₇ :=
    Pres.comp (Pres.comp (Pres.comp (Pres.comp h₃ h₄) h₅) h₆) h₇
  have hall : Pres (fun v => r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ v))))))) W W₇ := Pres.comp h12 h3to7
  refine adcR_denote (fun v => v) _ _ one _ W₇ W₇ G (Pres.id W₇)
    (by simp only [List.length_append, List.length_map, htl, hH, hdl, hny])
    fun r₈ D c' W₈ h₈ hD hDv => ?_
  rw [nv_append, nv_map hall, nv_map h3to7, nv_map h₇, eone, hH0] at hDv
  simp only [List.length_append, List.length_map, htl, hH, hdl] at hDv hD
  rw [hQ, Nat.mul_add] at hDv
  have hcM : 2 ^ (64 * n) * M = P.p * M + cN P * M := by
    have : P.p + cN P = 2 ^ (64 * n) := by unfold cN; omega
    rw [← this, Nat.add_mul]
  have hMp : P.p * M ≤ P.p * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
  have hD0 : nv W₈ D = nv W (x :: rest) + P.p * M := by
    have hlt := nv_lt W₈ D
    rw [hD, hQ] at hlt
    exact redcN_value _ _ _ _ _ _ _ _ _ _ _ (lk1 c' W₈).isLt hlt hDv hnyv hcM hsplit
  obtain ⟨d₀, Dt, rfl⟩ : ∃ d₀ Dt, D = d₀ :: Dt := by
    cases D with
    | nil => simp at hD
    | cons d₀ Dt => exact ⟨d₀, Dt, rfl⟩
  have hdig : (nv W (x :: rest) + M * P.p) % 2 ^ 64 = 0 := redc_digit P _
  have hd₀ : (lk d₀ W₈).toNat = 0 := by
    rw [nv_cons_mod W₈ d₀ Dt, hD0, Nat.mul_comm P.p M, hdig]
  refine hk _ _ W₈ (Pres.comp hall h₈) (by simp at hD ⊢; omega) ⟨M, hMlt, ?_⟩
  rw [List.tail_cons]
  rw [nv_cons, hd₀] at hD0
  rw [Nat.mul_comm M P.p]
  omega

/-! ## 2. The selected reduction word and the rows -/

/-- One reduction word of the interleaved product in the form the record selects: form N
    (`ciosRedNK`) when `stepNOk` holds, else the word `ciosRedK` over the digits of
    `p`. -/
def ciosRedSK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (S : List (Var Γ w64))
    (ni z : Var Γ w64)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  if stepNOk P then ciosRedNK P S ni z k else ciosRedK P S ni z k

/-- The selected word meets the statement of `ciosRedK_denote`. -/
theorem ciosRedSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (S : List (Var Γ w64)) (ni z : Var Γ w64)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hlen : S.length = n + 2)
    (hni : (lk ni W).toNat = P.nInv) (hz : (lk z W).toNat = 0)
    (hV : nv W S < 2 ^ 64 * (2 * P.p))
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n + 1 →
      (∃ m, m < 2 ^ 64 ∧ nv W' out * 2 ^ 64 = nv W S + m * P.p) →
      (k r out).denote W' = G) :
    (ciosRedSK P S ni z k).denote W = G := by
  unfold ciosRedSK
  split
  · exact ciosRedNK_denote P S ni z k W G hlen hni hz hV hk
  · exact ciosRedK_denote P S ni z k W G hlen hni hz hV hk

/-- The rows and reduction words of `ciosRowsK`, each word in the form the record
    selects (`ciosRedSK`). -/
def ciosRowsSK : {Γ Δ : Ctxt jasminDialect} → {ts : List JasminTy} → Ctxt.Hom Γ Δ →
    List (Var Δ w64) → Var Δ w64 → Var Δ w64 → List (Var Γ w64) →
    List (Var Δ w64) →
    (∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' → List (Var Δ' w64) → MC Δ' ts) → MC Δ ts
  | _, _, _, _, _, _, _, [], acc, k => k (fun v => v) acc
  | _, _, _, ren, ys, ni, z, x :: xs, acc, k =>
      ciosAddK ys (ren x) z acc fun r₁ S =>
      ciosRedSK P S (r₁ ni) (r₁ z) fun r₂ A =>
      ciosRowsSK (fun v => r₂ (r₁ (ren v))) (ys.map fun v => r₂ (r₁ v))
        (r₂ (r₁ ni)) (r₂ (r₁ z)) xs A fun r₃ out =>
        k (fun v => r₃ (r₂ (r₁ v))) out

/-- The loop invariant of the selected rows, the statement of `ciosRowsK_denote`. -/
theorem ciosRowsSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (W : Valuation Γ)
    (xs : List (Var Γ w64)) : ∀ {Δ : Ctxt jasminDialect}
    (ren : Ctxt.Hom Γ Δ) (ys : List (Var Δ w64)) (ni z : Var Δ w64)
    (acc : List (Var Δ w64))
    (k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' → List (Var Δ' w64) → MC Δ' ts)
    (W₀ : Valuation Δ) (G : ListDenote ts),
    Pres ren W W₀ → ys.length = n → nv W₀ ys < P.p →
    (lk ni W₀).toNat = P.nInv → (lk z W₀).toNat = 0 → acc.length = n + 1 →
    nv W₀ acc < 2 * P.p →
    (∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ') (out : List (Var Δ' w64))
      (W' : Valuation Δ'), Pres r W₀ W' → out.length = n + 1 → nv W' out < 2 * P.p →
      (∃ M, M < 2 ^ (64 * xs.length) ∧
        nv W' out * 2 ^ (64 * xs.length) = nv W₀ acc + nv W xs * nv W₀ ys + M * P.p) →
      (k r out).denote W' = G) →
    (ciosRowsSK P ren ys ni z xs acc k).denote W₀ = G := by
  induction xs with
  | nil =>
    intro Δ ren ys ni z acc k W₀ G _ _ _ _ _ hacc hA hk
    rw [ciosRowsSK]
    exact hk _ acc W₀ (Pres.id W₀) hacc hA ⟨0, by simp, by simp [nv_nil]⟩
  | cons x xs ih =>
    intro Δ ren ys ni z acc k W₀ G hren hys hY hni hz hacc hA hk
    rw [ciosRowsSK]
    have hp := P.p_lt
    have hQ := two_pow_add_two n
    have ex : (lk (ren x) W₀).toNat = (lk x W).toNat := by
      rw [show lk (ren x) W₀ = lk x W from hren x]
    have hx := (lk x W).isLt
    have hrow := cios_row_lt P.p _ _ _ hA hY hx
    refine ciosAddK_denote ys (ren x) z acc _ W₀ G hys hacc hz (by rw [ex]; omega)
      fun r₁ S W₁ h₁ hS hSv => ?_
    rw [ex] at hSv
    refine ciosRedSK_denote P S _ _ _ W₁ G hS
      (by rw [show lk (r₁ ni) W₁ = lk ni W₀ from h₁ ni, hni])
      (by rw [show lk (r₁ z) W₁ = lk z W₀ from h₁ z, hz]) (by rw [hSv]; exact hrow)
      fun r₂ A W₂ h₂ hAl ⟨m, hm, e₁⟩ => ?_
    rw [hSv] at e₁
    have hA' := cios_bound P.p _ _ _ _ _ hA hY hx hm e₁
    have h12 : Pres (fun v => r₂ (r₁ v)) W₀ W₂ := Pres.comp h₁ h₂
    refine ih (fun v => r₂ (r₁ (ren v))) _ _ _ A _ W₂ G (Pres.comp hren h12)
      (by simp [hys]) (by rw [nv_map h12]; exact hY)
      (by rw [show lk (r₂ (r₁ ni)) W₂ = lk ni W₀ from h12 ni, hni])
      (by rw [show lk (r₂ (r₁ z)) W₂ = lk z W₀ from h12 z, hz]) hAl hA'
      fun r₃ out W₃ h₃ hout hlt ⟨M, hM, e₂⟩ => ?_
    refine hk _ out W₃ (Pres.comp h12 h₃) hout hlt ⟨m + 2 ^ 64 * M, ?_, ?_⟩
    · simp only [List.length_cons]
      rw [two_pow_succ]
      omega
    · rw [nv_map h12] at e₂
      simp only [List.length_cons]
      rw [two_pow_succ, nv_cons]
      linear_combination 2 ^ 64 * e₂ + e₁

/-! ## 3. The product with the selected reduction words -/

/-- The interleaved Montgomery product `ciosMK` with each reduction word in the form the
    record selects. -/
def ciosMSK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs ys : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  match xs with
  | [] => k (fun v => v) []
  | x :: xs' =>
    bindK (eConst P.nInv) fun r₂ ni =>
    bindK (eConst 0) fun r₃ z =>
    mulRowK (ys.map fun v => r₃ (r₂ v)) (r₃ (r₂ x)) fun r₄ row =>
    ciosRedSK P (row ++ [r₄ z]) (r₄ (r₃ ni)) (r₄ z) fun r₅ A =>
    ciosRowsSK P (fun v => r₅ (r₄ (r₃ (r₂ v)))) (ys.map fun v => r₅ (r₄ (r₃ (r₂ v))))
      (r₅ (r₄ (r₃ ni))) (r₅ (r₄ z)) xs' A fun r₆ B =>
    csubPCK P B fun r₇ out =>
    k (fun v => r₇ (r₆ (r₅ (r₄ (r₃ (r₂ v)))))) out

/-- The statement of `ciosMK_denote` for the selected words. -/
theorem ciosMSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs ys : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hxs : xs.length = n) (hys : ys.length = n)
    (hx : nv W xs < P.p) (hy : nv W ys < P.p)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n → nv W' out < P.p →
      nv W' out * 2 ^ (64 * n) ≡ nv W xs * nv W ys [MOD P.p] →
      (k r out).denote W' = G) :
    (ciosMSK P xs ys k).denote W = G := by
  have hp := P.p_lt
  have hn := n_pos P
  obtain ⟨x, xs', rfl⟩ := List.exists_cons_of_length_pos (show 0 < xs.length by omega)
  rw [ciosMSK]
  refine bindK_denote _ _ _ _ fun r₂ ni W₂ h₂ hni => ?_
  refine bindK_denote _ _ _ _ fun r₃ z W₃ h₃ hz => ?_
  have h123 : Pres (fun v => r₃ (r₂ v)) W W₃ := Pres.comp h₂ h₃
  have eni : (lk (r₃ ni) W₃).toNat = P.nInv := by
    rw [show lk (r₃ ni) W₃ = lk ni W₂ from h₃ ni, show lk ni W₂ = _ from hni, eConst_denote,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt P.nInv_lt
  have ez : (lk z W₃).toNat = 0 := by rw [show lk z W₃ = _ from hz, eConst_denote]; rfl
  have hxl := (lk x W).isLt
  refine mulRowK_denote _ _ _ W₃ G fun r₄ row W₄ h₄ hrow hrowv => ?_
  rw [nv_map h123, show lk (r₃ (r₂ x)) W₃ = lk x W from h123 x] at hrowv
  rw [List.length_map, hys] at hrow
  have ez4 : (lk (r₄ z) W₄).toNat = 0 := by rw [show lk (r₄ z) W₄ = lk z W₃ from h₄ z, ez]
  have hS : nv W₄ (row ++ [r₄ z]) = nv W ys * (lk x W).toNat := by
    rw [nv_append, nv_cons, nv_nil, ez4, hrowv]
    simp
  have hrow0 := cios_row_lt P.p 0 _ _ (by omega) hy hxl
  refine ciosRedSK_denote P _ _ _ _ W₄ G (by simp [hrow])
    (by rw [show lk (r₄ (r₃ ni)) W₄ = lk (r₃ ni) W₃ from h₄ _, eni]) ez4
    (by rw [hS]; omega) fun r₅ A W₅ h₅ hAl ⟨m₀, hm₀, e₁⟩ => ?_
  rw [hS] at e₁
  have hA : nv W₅ A < 2 * P.p :=
    cios_bound P.p 0 _ _ _ _ (by omega) hy hxl hm₀ (by rw [e₁]; ring)
  have h45 : Pres (fun v => r₅ (r₄ v)) W₃ W₅ := Pres.comp h₄ h₅
  have hall : Pres (fun v => r₅ (r₄ (r₃ (r₂ v)))) W W₅ := Pres.comp h123 h45
  refine ciosRowsSK_denote P W xs' (fun v => r₅ (r₄ (r₃ (r₂ v)))) _ _ _ A _ W₅ G hall
    (by simp [hys]) (by rw [nv_map hall]; exact hy)
    (by rw [show lk (r₅ (r₄ (r₃ ni))) W₅ = lk (r₃ ni) W₃ from h45 _, eni])
    (by rw [show lk (r₅ (r₄ z)) W₅ = lk z W₃ from h45 _, ez]) hAl hA
    fun r₆ B W₆ h₆ hBl hB ⟨M, hM, e₂⟩ => ?_
  rw [nv_map hall] at e₂
  have hxs' : xs'.length + 1 = n := by simpa using hxs
  have e : nv W₆ B * 2 ^ (64 * n) = nv W (x :: xs') * nv W ys + (m₀ + 2 ^ 64 * M) * P.p := by
    have h2n : 2 ^ (64 * n) = 2 ^ (64 * xs'.length) * 2 ^ 64 := by rw [← hxs', two_pow_succ]
    rw [h2n, nv_cons]
    linear_combination 2 ^ 64 * e₂ + e₁
  refine csubPCK_denote P B _ W₆ G hBl (by omega) fun r₇ out W₇ h₇ hout hv => ?_
  refine hk _ out W₇ (Pres.comp (Pres.comp hall h₆) h₇) hout ?_ ?_
  · rw [hv, csub_eq_mod P _ hB]
    exact Nat.mod_lt _ (Nat.lt_trans Nat.zero_lt_one P.one_lt)
  · rw [hv, csub_eq_mod P _ hB]
    unfold Nat.ModEq
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, e, Nat.add_mul_mod_self_right]

/-- The statement of `ciosMK_denote_enc` for the selected words. -/
theorem ciosMSK_denote_enc {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (xs ys : List (Var Γ w64))
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hxs : xs.length = n) (hys : ys.length = n)
    (x y : ZMod P.p) (hx : nv W xs = (x * R P).val) (hy : nv W ys = (y * R P).val)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n → nv W' out = (x * y * R P).val →
      (k r out).denote W' = G) :
    (ciosMSK P xs ys k).denote W = G := by
  refine ciosMSK_denote P xs ys k W G hxs hys (by rw [hx]; exact val_lt P _)
    (by rw [hy]; exact val_lt P _) fun r out W' hr hout hlt hmod => hk r out W' hr hout ?_
  rw [hx, hy] at hmod
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_val, ZMod.cast_id',
    id] at hc
  have hR : ((nv W' out : Nat) : ZMod P.p) = x * y * R P := by
    refine (isUnit_R P).mul_right_cancel ?_
    rw [show R P = 2 ^ (64 * n) from rfl] at hc ⊢
    rw [hc]
    ring
  rw [← hR, ZMod.val_natCast_of_lt hlt]

/-! ## 4. The blocks and the selection of the route -/

/-- The form of the multiplication block with the fewest instructions after `kernOpt`: the
    interleaved product when `p` is not `-1` modulo `2^64` and either the complement
    `2^(64n) - p` has fewer than `n` words or `n` is at least six; otherwise the
    product followed by the reduction. -/
def interleaveSOk : Bool := !stepGOk P && (stepNOk P || decide (6 ≤ n))

section Blocks

variable {Γ : Ctxt jasminDialect}

/-- The interleaved Montgomery multiplication block with the selected reduction words. -/
def mulBlkIS (xs ys : List (Var Γ w64)) : MC Γ (Rn n) :=
  ciosMSK P xs ys fun _ out => retN n out

variable (W : Valuation Γ)

/-- On the Montgomery forms of `x` and `y`, `mulBlkIS` gives the encoding of `x * y`. -/
theorem mulBlkIS_denote (xs ys : List (Var Γ w64)) (hxs : xs.length = n)
    (hys : ys.length = n) (x y : ZMod P.p) (hx : nv W xs = (x * R P).val)
    (hy : nv W ys = (y * R P).val) :
    (mulBlkIS P xs ys).denote W = enc P (x * y) := by
  refine ciosMSK_denote_enc P _ _ _ W _ hxs hys x y hx hy fun r out W' _ hout hv => ?_
  rw [retN_denote _ out W' hout, hv, enc]

/-- The multiplication block of the field route with the selected step forms: the
    interleaved block `mulBlkIS` when `interleaveSOk` holds, the block `mulBlkS`
    otherwise. -/
def mulBlkRouteS (xs ys : List (Var Γ w64)) : MC Γ (Rn n) :=
  if interleaveSOk P then mulBlkIS P xs ys else mulBlkS P xs ys

/-- The route's block with the selected step forms denotes the Montgomery form of
    `x * y`, the statement of `mulBlkRoute_denote`. -/
theorem mulBlkRouteS_denote (xs ys : List (Var Γ w64)) (hxs : xs.length = n)
    (hys : ys.length = n) (x y : ZMod P.p) (hx : nv W xs = (x * R P).val)
    (hy : nv W ys = (y * R P).val) :
    (mulBlkRouteS P xs ys).denote W = enc P (x * y) := by
  unfold mulBlkRouteS
  split
  · exact mulBlkIS_denote P W xs ys hxs hys x y hx hy
  · exact mulBlkS_denote P W xs ys hxs hys x y hx hy

end Blocks

end CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont
