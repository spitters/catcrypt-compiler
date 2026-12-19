/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeCTStraight
public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedCTAt

/-!
# Constant time of the bytes of `compileA` at a base index

The constant-time fact of the bytes of `compileA` placed after a prefix and before a suffix, from
entry states with source runs. A program whose front output contains a call is covered by
`NFEntry.linked_ct_at`. A program whose front output has no call has a run at the base index
that is a relocation of its run at index `0`, so the fact follows from constant time at index `0`.

## Main results

* `compileA_ct_at`: the constant-time fact of the bytes of `compileA` at every base index,
  from the constant time at index `0` when the front output has no call.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.ComposeCTAt

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrLeak (runL_det)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink
  (shiftProg shiftProg_zero runL_relocated)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.Hax (LinkedFn HaxModule)
open CatCrypt.Crypto.SecureCompilation

/-- The constant-time fact of the bytes of `compileA` at every base index, from entry states
    with source runs. When the chain output of the front has no `call`, the fact follows from
    the constant time `h0` of the bytes at index `0`. -/
theorem compileA_ct_at {m : HaxModule} {σ : AbiLayout} {fname : String}
    {P : Lprog} {bytes : List (BitVec 8)} (hc : compileA m σ fname = some (P, bytes))
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    {prog : List RInstr} (hd : decodeLprog bytes = some prog)
    (h0 : (∀ x, haxEntry.chainNF (pairStage m σ).1 (pairStage m σ).2 = some x →
        x.2.callFree = true) →
      CT.ConstantTimeRel
        (fun s₁ s₂ => σ.PubAgree s₁ s₂ ∧ σ.Regions s₁ ∧ σ.Regions s₂
          ∧ (∃ v, haxRuns σ m s₁ v) ∧ (∃ v, haxRuns σ m s₂ v))
        (fun s t => ∃ s', RunL ctRegime (fun _ _ => True) prog 0 s t s')) :
    ∀ (pre post : List RInstr) s₁ s₂ t₁ t₂ e₁ e₂,
      σ.Regions s₁ → σ.Regions s₂ → (∃ v, haxRuns σ m s₁ v) → (∃ v, haxRuns σ m s₂ v) →
      σ.PubAgree s₁ s₂ →
      RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post) pre.length
        s₁ t₁ e₁ →
      RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post) pre.length
        s₂ t₂ e₂ → t₁ = t₂ := by
  intro pre post s₁ s₂ t₁ t₂ e₁ e₂ hR₁ hR₂ hr₁ hr₂ hag hrun₁ hrun₂
  have hl : haxEntry.linked (pairStage m σ).1 = m.linked := pairStage_linked m σ
  have hc' : haxEntry.compileR (pairStage m σ).1 (pairStage m σ).2 fname
      ((haxEntry.linked (pairStage m σ).1).filterMap LinkedFn.calleeData) = some (P, bytes) := hc
  replace hc' :=
    (NFEntry.compileR_eq_bind haxEntry (pairStage m σ).1 (pairStage m σ).2 fname _).symm.trans hc'
  obtain ⟨q0, hq0, hc'⟩ := Option.bind_eq_some_iff.mp hc'
  obtain ⟨p, hp, hc'⟩ := Option.bind_eq_some_iff.mp hc'
  have hch : haxEntry.chainNF (pairStage m σ).1 (pairStage m σ).2 = some ⟨_, p⟩ := by
    simp [NFEntry.chainNF, hq0, hp]
  by_cases hcf : p.callFree = false
  · obtain ⟨v₁, hv₁⟩ := hr₁
    obtain ⟨v₂, hv₂⟩ := hr₂
    obtain ⟨x₁, hx₁, -⟩ := haxRuns_pairStage hv₁
    obtain ⟨x₂, hx₂, -⟩ := haxRuns_pairStage hv₂
    exact haxEntry.linked_ct_at (hl ▸ hnd) (hl ▸ hk) hq0 hp hcf hc' hd pre post
      ((pairStage_regions m σ s₁).2 hR₁) ((pairStage_regions m σ s₂).2 hR₂) ⟨_, hx₁⟩ ⟨_, hx₂⟩
      ((pairStage_pubAgree m σ s₁ s₂).2 hag) hrun₁ hrun₂
  · have hct : ∀ x, haxEntry.chainNF (pairStage m σ).1 (pairStage m σ).2 = some x →
        x.2.callFree = true := by
      intro x hx
      rw [hch, Option.some.injEq] at hx
      subst hx
      simpa using hcf
    have hcf1 : p.callFree = true := by simpa using hcf
    have hc0 := hc'
    rw [compileRegion_of_callFree _ _ hcf1] at hc0
    have hnc := NFProgCallTreeCallsBack.noCall_of_compileRegion hc0 hd
    have hrel : ∀ {s : AState}, σ.Regions s → (∃ v, haxRuns σ m s v) → ∀ {t : List CT.CTLeak}
        {e : AState}, RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post)
          pre.length s t e → ∃ e', RunL ctRegime (fun _ _ => True) prog 0 s t e' := by
      intro s hR ⟨v, hv⟩ t e hrun
      obtain ⟨prog', hd', sa', hh, -⟩ := compileA_correct_at m σ fname P bytes hc hnd hk [] [] s hR
        v hv
      rw [hd, Option.some.injEq] at hd'
      subst hd'
      simp only [List.nil_append, List.append_nil, List.length_nil, shiftProg_zero] at hh
      obtain ⟨t', ht'⟩ := haltsC_runL ctRegime hh
      have hr := runL_relocated pre prog post (fun tg => fun hmem => by
        obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
        exact hnc i tg hi) ht'
      obtain ⟨rfl, -⟩ := runL_det hr hrun
      exact ⟨_, ht'⟩
    obtain ⟨e₁', h₁⟩ := hrel hR₁ hr₁ hrun₁
    obtain ⟨e₂', h₂⟩ := hrel hR₂ hr₂ hrun₂
    exact h0 hct s₁ s₂ t₁ t₂ ⟨hag, hR₁, hR₂, hr₁, hr₂⟩ ⟨_, h₁⟩ ⟨_, h₂⟩

end CatCrypt.Crypto.SecureCompilation.Haxc.ComposeCTAt
