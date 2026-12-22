/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHi
public import CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVDeadImm
public import CatCrypt.Crypto.SecureCompilation.X86Backend.LprogOptPipeline

/-!
# The high-product fusion with a save of `RDX` only where `RDX` is live

The high-product fusion `FuseMulHi.fuseMulHiBody` pins one factor of every product in `RDX`.
In the mode `saveRdx := true` it saves `RDX` in `R15` around every site. The test `saveRdxB`
of this module selects the mode for a body: no save is needed when the body is straight-line up
to a final return and, at every `MULXHI`, `RDX` is not the second source and is overwritten
before it is read again. `RDX` counts as dead at the return.

## Main definitions

* `rdxScan`: whether `RDX` is live at the start of a body, and whether a `MULXHI` needs a save.
* `saveRdxB`: the test. `fuseRdxBody`, `fuseRdxLprog`: the fusion in the mode it selects.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.RdxSave

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV
open CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHi

/-- `x` reads `RDX`, as an operand or as the implicit source of a widening multiply at any
    width tag. -/
def readsRdxB (x : LinstrR) : Bool :=
  (symReads x).contains "RDX" || match x with
    | .Lopn _ opn _ => stripWidthTag opn == "MULX" || stripWidthTag opn == "MULXMEM"
    | _ => false

/-- `x` is a `MULXHI` that needs a save of `RDX`, when `live` tells whether `RDX` is live
    after it: `RDX` is live or is the second source. -/
def siteNeedsB (live : Bool) : LinstrR → Bool
  | .Lopn _ opn srcs => isMulHiMnem opn && (live || srcs[1]? == some (.reg "RDX"))
  | _ => false

/-- Whether `RDX` is read before it is overwritten in the body, and whether some `MULXHI` of
    the body needs a save; `RDX` is dead at the end. -/
def rdxScan : Lcmd → Bool × Bool
  | [] => (false, false)
  | i :: is =>
      (readsRdxB i.li_i || ((rdxScan is).1 && pureWrDst? i.li_i != some "RDX"),
        siteNeedsB (rdxScan is).1 i.li_i || (rdxScan is).2)

/-- **The test for the mode of the fusion.** It is `false` on the empty body and on a body
    that is straight-line up to a final return and has no `MULXHI` that needs a save. -/
def saveRdxB (b : Lcmd) : Bool :=
  match b.getLast? with
  | some r => !(r.li_i == .Lret && b.dropLast.all (fun i => straightR i.li_i)
      && !(rdxScan b.dropLast).2)
  | none => false

/-- The high-product fusion of a body, in the mode `saveRdxB` selects. -/
def fuseRdxBody (b : Lcmd) : Lcmd := fuseMulHiBody b (saveRdxB b)

/-- **The high-product fusion of a program**, in the mode `saveRdxB` selects per function. -/
def fuseRdxLprog (P : Lprog) : Lprog := LprogOptPipeline.mapBodies fuseRdxBody P

/-! ## Facts of the test -/

/-- When `RDX` is not live at the start of a body, every read of it comes after a pure write
    of it. -/
theorem rdxScan_live : ∀ {L m₁ m₂ : Lcmd} {j : Linstr}, (rdxScan L).1 = false →
    L = m₁ ++ j :: m₂ → readsRdxB j.li_i = true →
    ∃ k ∈ m₁, pureWrDst? k.li_i = some "RDX"
  | L, [], m₂, j, h, he, hr => by
      subst he
      simp [rdxScan, hr] at h
  | L, k :: m₁, m₂, j, h, he, hr => by
      subst he
      by_cases hk : pureWrDst? k.li_i = some "RDX"
      · exact ⟨k, by simp, hk⟩
      · have h' : (rdxScan (m₁ ++ j :: m₂)).1 = false := by simp_all [rdxScan]
        have := rdxScan_live h' rfl hr
        grind

/-- When no `MULXHI` needs a save, `RDX` is not live after any `MULXHI` and is not its second
    source. -/
theorem rdxScan_site : ∀ {L m₁ m₂ : Lcmd} {j : Linstr}, (rdxScan L).2 = false →
    L = m₁ ++ j :: m₂ → siteNeedsB (rdxScan m₂).1 j.li_i = false
  | L, [], m₂, j, h, he => by
      subst he
      simp_all [rdxScan]
  | L, k :: m₁, m₂, j, h, he => by
      subst he
      have h' : (rdxScan (m₁ ++ j :: m₂)).2 = false := by simp_all [rdxScan]
      exact rdxScan_site h' rfl

/-- **What the test decides.** A nonempty body at which `saveRdxB` is `false` is a
    straight-line body with a final return; at every `MULXHI` of it, `RDX` is not the second
    source, and a later read of `RDX` comes after a pure write of it. -/
theorem saveRdxB_eq_false {b : Lcmd} (hb : b ≠ []) (h : saveRdxB b = false) :
    ∃ c r, b = c ++ [r] ∧ r.li_i = .Lret ∧ (∀ i ∈ c, straightR i.li_i = true) ∧
      ∀ m₁ m₂ i d opn s₁ s₂, c = m₁ ++ i :: m₂ →
        i.li_i = .Lopn [.reg d] opn [.reg s₁, .reg s₂] → isMulHiMnem opn = true →
        s₂ ≠ "RDX" ∧ ∀ n₁ n₂ j, m₂ = n₁ ++ j :: n₂ → readsRdxB j.li_i = true →
          ∃ k ∈ n₁, pureWrDst? k.li_i = some "RDX" := by
  have hl : b.getLast? = some (b.getLast hb) := List.getLast?_eq_some_getLast hb
  have hs : b.dropLast ++ [b.getLast hb] = b := List.dropLast_append_getLast hb
  simp only [saveRdxB, hl, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨b.dropLast, b.getLast hb, hs.symm, h.1.1, h.1.2, ?_⟩
  intro m₁ m₂ i d opn s₁ s₂ hc hi hm
  have hn := rdxScan_site h.2 hc
  have hp : (rdxScan m₂).1 = false ∧ s₂ ≠ "RDX" := by simpa [siteNeedsB, hi, hm] using hn
  exact ⟨hp.2, fun n₁ n₂ j he hr => rdxScan_live hp.1 he hr⟩

/-- A body with an instruction before its last one that is no straight-line instruction (a
    label, a jump, a call) is fused in the mode that saves `RDX`. -/
theorem saveRdxB_of_not_straight {b : Lcmd} {i : Linstr} (hi : i ∈ b.dropLast)
    (h : straightR i.li_i = false) : saveRdxB b = true := by
  have hb : b ≠ [] := by grind
  by_contra hf
  obtain ⟨c, r, rfl, -, hc, -⟩ := saveRdxB_eq_false hb (by simpa using hf)
  have := hc i (by simpa using hi)
  grind

/-! ## Facts of the fusion in the selected mode -/

/-- The fusion without saves writes no `MOVQ`: every instruction of its output is an instruction
    of the body or an operation with another mnemonic. The save and the restore of `RDX` are
    `MOVQ` instructions. -/
theorem mem_fuseMulHiAux_false : ∀ (b : Lcmd) (env : ScratchEnv) (pend : List (String × String)),
    ∀ y ∈ fuseMulHiAux false env pend b,
      y ∈ b ∨ ∃ ds o ss, y.li_i = .Lopn ds o ss ∧ o ≠ "MOVQ" := by
  intro b
  induction b with
  | nil => intro env pend y hy; simp [fuseMulHiAux] at hy
  | cons i rest ih =>
    intro env pend y hy
    have hR : ∀ env' pend', y ∈ fuseMulHiAux false env' pend' rest →
        y ∈ i :: rest ∨ ∃ ds o ss, y.li_i = .Lopn ds o ss ∧ o ≠ "MOVQ" := by grind
    rw [fuseMulHiAux] at hy
    dsimp only at hy
    repeat' split at hy
    all_goals
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hy
      grind

/-- Every instruction of the fused body is an instruction of the body or no `MOVQ`, when
    `saveRdxB` is `false`. -/
theorem mem_fuseRdxBody {b : Lcmd} (h : saveRdxB b = false) {y : Linstr}
    (hy : y ∈ fuseRdxBody b) :
    y ∈ b ∨ ∃ ds o ss, y.li_i = .Lopn ds o ss ∧ o ≠ "MOVQ" := by
  rw [fuseRdxBody, h] at hy
  exact mem_fuseMulHiAux_false b [] [] y hy

/-- When `saveRdxB` is `true` at every function, the fusion is that of the mode that saves
    `RDX`. -/
theorem fuseRdxLprog_eq {P : Lprog} (h : ∀ nf ∈ P.lp_funcs, saveRdxB nf.2.lfd_body = true) :
    fuseRdxLprog P = fuseMulHiLprog P (saveRdx := true) := by
  simp only [fuseRdxLprog, LprogOptPipeline.mapBodies, fuseMulHiLprog, Lprog.mk.injEq, true_and]
  exact List.map_congr_left fun nf hnf => by simp [fuseRdxBody, h nf hnf]

end CatCrypt.Crypto.SecureCompilation.X86Backend.RdxSave
