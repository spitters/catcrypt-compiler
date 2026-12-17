/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontFields
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionBackend
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionStages

/-!
# Refusal completeness of `compileA` on the field domain

The field domain of the Lean front is the set of typed expressions that are one tagged call
`m#p<p>` of a prime-ir method on word-array operands of `n < 2^60` words, at a modulus
`p ≥ 2^64` with a wide template, under the layout `fieldAbi k n` with its frame range.
`fieldDomB'` decides membership by reading the expression and the layout; no stage of the
compiler runs. `fieldDomB` is the same decision without the frame range and the bound on `n`;
a member of `fieldDomB'` is a member of `fieldDomB` (`fieldDomB_of_fieldDomB'`), and the
stage lemmas stated on `fieldDomB` apply to the members of `fieldDomB'` through it.

`compileA_isSome_of_fieldDom` states that `compileA` accepts every member, under the
hypothesis `S : FieldDomStages`. The fields of `FieldDomStages` are the stage facts, one per
refusing stage of the compiler; the docstring of each field states the fact and, where one
exists, names a theorem that proves it, on this domain or under a stated condition. The
proof composes them in pipeline order: the front stages (`haxToNF`, `extChain`,
`regionExportableB`, `narrowPrep`, the legalised gate, `exportR`, the callee table, the
allocation `regionLprogC`, the first printed body, the gated encoder), the 21 conjuncts of the
gate `regionCoB` as named by `regionCoStage` (`gateStages`, from `coClass` to `cellRegions`),
and the three conjuncts of the constant-time gate `regionCtB` (`regionLeakB`, `printedAddrWB`,
`imgGateCW`). The two bridges
`regionCoB_of_regionCoStage_eq_none` and `compileRegion_isSome_of_stages` connect the stage
facts to the definitions of the gate and of the back half.

## Main definitions

* `fieldLit` — the tagged call of a method at a modulus on the operands of `ctxK k`.
* `fieldDomE` — the field expressions, with their numbers of operands and of words.
* `fieldDomB` — the field expressions under a layout that is `fieldAbi k n` field by field.
* `fieldFrameB` — the frame range of the layout is that of `fieldAbi k n`.
* `fieldDomB'` — the field domain, as a decision on a typed expression and a layout.
* `FieldBody` — the printed body, the webs and the certificate that the stages of `compileA`
  produce on a member of the domain.

## Main results

* `fieldDomE_wide` — a field expression is the lift of `fieldLit` at a modulus with a wide
  template.
* `fieldDomB_of_fieldDomB'` — a member of `fieldDomB'` is a member of `fieldDomB`.
* `fieldDomB'_fieldAbi` — a field expression of `n < 2 ^ 60` words is a member under its
  layout `fieldAbi k n`.
* `regionCoB_of_regionCoStage_eq_none` — no refusing stage of the gate means the gate passes.
* `compileRegion_isSome_of_stages` — the back half accepts when each of its stages does.
* `compileA_isSome_of_fieldDom` — `compileA` accepts every member of the field domain.
* `<row>_fieldDom` — the twenty field rows of `LeanFrontFields` are members.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem (LinstrRM)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldRoute (fieldAbi)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldWideInline (wideTemplateOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontFields (ctx1 ctx2)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddrW (printedAddrWB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCidx (imgGateCW)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode (regionGateExp regionGateOkB
  regionFrameOkB regionFrameRoots)
open CatCrypt.Crypto.Hax (HaxModule)
open _root_.Hax (ImpExpr ImpType)
open _root_.Hax.FieldTag (FieldMethod fieldHead fieldTag? fieldLimbs)

/-! ## 1. The field domain -/

/-- The operand types of a field call with `k` distinct operands of `n` words: `ctx2 n` for
    two operands, `ctx1 n` otherwise. -/
def ctxK (k n : Nat) : List (String × ImpType) := if k = 2 then ctx2 n else ctx1 n

/-- The literal of a tagged field call of the method `m` at the modulus `p` on the operands of
    `ctxK k`, as `reifyField%` reads it: `let t := m#p<p>(x, y); t` for two operands, and the
    call on `x, x` otherwise. -/
def fieldLit (m : FieldMethod) (p k : Nat) : ImpExpr :=
  .letBind "t"
    (.app (fieldHead m p) (if k = 2 then [.var "x", .var "y"] else [.var "x", .var "x"]))
    (.var "t")

/-- The methods of the field domain with their numbers of distinct operands: the sum, the
    difference and the product of two operands, and the square as the product of one operand
    with itself. -/
def fieldMethods : List (FieldMethod × Nat) := [(.add, 2), (.sub, 2), (.mul, 2), (.mul, 1)]

/-- The length of a word-array type. -/
def wordArrLen? : ImpType → Option Nat
  | .array (.uint .w64) n => some n
  | _ => none

/-- The register and the length of a result read back as words. -/
def resultWords? : ResultKind → Option (String × Nat)
  | .words r n => some (r, n)
  | _ => none

/-- The layout is `fieldAbi k n`, decided field by field. -/
def fieldAbiB (σ : AbiLayout) (k n : Nat) : Bool :=
  decide (σ.args = (fieldAbi k n).args) && σ.consts.isEmpty
    && resultWords? σ.result == some ("%rdi", n) && σ.bounds.isEmpty
    && σ.pubWords.isEmpty && σ.widths.isEmpty

/-- **The field expressions of the Lean front**, with their number `k` of distinct operands
    and their number `n` of words: the typed expression is `let t := f(x, y); t` (`k = 2`) or
    `let t := f(x, x); t` (`k = 1`) for a tagged head `f = m#p<p>` (with `p` in decimal,
    `fieldHead`), every node of type an array of `n = fieldLimbs p` words; the method and `k`
    are in `fieldMethods`; and `2^64 ≤ p`, `p` is odd and `n < 2^64`, so that `p` has a wide
    template (`fieldDomE_wide`). `none` on every other expression. -/
def fieldDomE (e : _root_.Hax.TExpr) : Option (Nat × Nat) :=
  match e with
  | ⟨.letBind v ⟨.app f [⟨.var a, ta⟩, ⟨.var b, tb⟩], tr⟩ ⟨.var w, tw⟩, te⟩ =>
      match fieldTag? f with
      | some (m, p) =>
          let n := fieldLimbs p
          let k := if b = "y" then 2 else 1
          if (fieldMethods.contains (m, k)
              && f.toList == m.nameChars ++ '#' :: 'p' :: _root_.Hax.FieldTag.decDigits p
              && v == "t" && w == "t" && a == "x" && (b == "y" || b == "x")
              && wordArrLen? ta == some n && wordArrLen? tb == some n
              && wordArrLen? tr == some n && wordArrLen? tw == some n
              && wordArrLen? te == some n
              && decide (2 ^ 64 ≤ p) && decide (p % 2 = 1) && decide (n < 2 ^ 64)) = true then
            some (k, n)
          else none
      | none => none
  | _ => none

/-- **The field domain of the Lean front**: a field expression (`fieldDomE`) with `k`
    distinct operands of `n` words, under the layout `fieldAbi k n`. -/
def fieldDomB (e : _root_.Hax.TExpr) (σ : AbiLayout) : Bool :=
  match fieldDomE e with
  | some (k, n) => fieldAbiB σ k n
  | none => false

/-- The layout `fieldAbi k n` passes `fieldAbiB` at `k` and `n`. -/
theorem fieldAbiB_fieldAbi (k n : Nat) : fieldAbiB (fieldAbi k n) k n = true := by
  simp [fieldAbiB, fieldAbi, resultWords?]

/-- A field expression with `k` operands of `n` words is in the field domain under
    `fieldAbi k n`. -/
theorem fieldDomB_fieldAbi {e : _root_.Hax.TExpr} {k n : Nat} (h : fieldDomE e = some (k, n)) :
    fieldDomB e (fieldAbi k n) = true := by
  simp only [fieldDomB, h, fieldAbiB_fieldAbi]

/-- The frame range of the layout `σ` is that of `fieldAbi k n`. -/
def fieldFrameB (σ : AbiLayout) (k n : Nat) : Bool :=
  σ.frameLo == (fieldAbi k n).frameLo && σ.frameHi == (fieldAbi k n).frameHi

/-- **The field domain at the frame range and the region length of the gate**: a field
    expression (`fieldDomE`) with `k` distinct operands of `n < 2 ^ 60` words, under a layout
    that is `fieldAbi k n` field by field (`fieldAbiB`) and has its frame range
    (`fieldFrameB`). -/
def fieldDomB' (e : _root_.Hax.TExpr) (σ : AbiLayout) : Bool :=
  match fieldDomE e with
  | some (k, n) => fieldAbiB σ k n && fieldFrameB σ k n && decide (n < 2 ^ 60)
  | none => false

/-- **A member of `fieldDomB'` is a member of `fieldDomB`.** -/
theorem fieldDomB_of_fieldDomB' {e : _root_.Hax.TExpr} {σ : AbiLayout}
    (h : fieldDomB' e σ = true) : fieldDomB e σ = true := by
  unfold fieldDomB' at h
  unfold fieldDomB
  split at h
  · rename_i k n hE
    simp only [hE, Bool.and_eq_true] at h ⊢
    exact h.1.1
  · cases h

/-- The layout `fieldAbi k n` has the frame range of `fieldAbi k n`. -/
theorem fieldFrameB_fieldAbi (k n : Nat) : fieldFrameB (fieldAbi k n) k n = true := by
  simp [fieldFrameB]

/-- A field expression with `k` operands of `n < 2 ^ 60` words is in `fieldDomB'` under
    `fieldAbi k n`. -/
theorem fieldDomB'_fieldAbi {e : _root_.Hax.TExpr} {k n : Nat} (h : fieldDomE e = some (k, n))
    (hn : n < 2 ^ 60) : fieldDomB' e (fieldAbi k n) = true := by
  simp only [fieldDomB', h, fieldAbiB_fieldAbi, fieldFrameB_fieldAbi, hn, decide_true,
    Bool.and_self]

/-! ## 2. The bridges -/

/-- A step of the stage chain of the gate: when `if c = false then some s else x` is `none`,
    `c` holds and `x` is `none`. -/
theorem ite_false_eq_none {c : Bool} {s : String} {x : Option String}
    (h : (if c = false then some s else x) = none) : c = true ∧ x = none := by
  cases c <;> simp_all

/-- A step of the stage chain of the gate: when `if c = false then some s' else x` is
    `some s`, either `c` fails and `s` is `s'`, or `x` is `some s`. -/
theorem ite_false_eq_some {c : Bool} {s s' : String} {x : Option String}
    (h : (if c = false then some s' else x) = some s) : (c = false ∧ s' = s) ∨ x = some s := by
  cases c <;> simp_all

/-- **No refusing stage of the gate means the gate passes**: when `regionCoStage` names no
    conjunct, `regionCoB` holds. -/
theorem regionCoB_of_regionCoStage_eq_none {σ : AbiLayout} {nm : String → String} {body : Lcmd}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {cert : List (String × String)}
    {callee : Option CalleeTab} {fn : String}
    (h : regionCoStage σ nm body t code res cert callee fn = none) :
    regionCoB σ nm body t code res cert callee fn = true := by
  dsimp only [regionCoStage] at h
  obtain ⟨h1, h⟩ := ite_false_eq_none h
  obtain ⟨h2, h⟩ := ite_false_eq_none h
  obtain ⟨h3, h⟩ := ite_false_eq_none h
  obtain ⟨h4, h⟩ := ite_false_eq_none h
  obtain ⟨h5, h⟩ := ite_false_eq_none h
  obtain ⟨h6, h⟩ := ite_false_eq_none h
  obtain ⟨h7, h⟩ := ite_false_eq_none h
  obtain ⟨h8, h⟩ := ite_false_eq_none h
  obtain ⟨h9, h⟩ := ite_false_eq_none h
  obtain ⟨h10, h⟩ := ite_false_eq_none h
  obtain ⟨h11, h⟩ := ite_false_eq_none h
  obtain ⟨-, h⟩ := ite_false_eq_none h
  obtain ⟨h13, h⟩ := ite_false_eq_none h
  obtain ⟨h14, h⟩ := ite_false_eq_none h
  obtain ⟨h15, h⟩ := ite_false_eq_none h
  obtain ⟨h16, h⟩ := ite_false_eq_none h
  obtain ⟨-, h⟩ := ite_false_eq_none h
  obtain ⟨h18, h⟩ := ite_false_eq_none h
  obtain ⟨h19, h⟩ := ite_false_eq_none h
  obtain ⟨h20, h⟩ := ite_false_eq_none h
  obtain ⟨h21, h⟩ := ite_false_eq_none h
  obtain ⟨h22, h⟩ := ite_false_eq_none h
  obtain ⟨h23, -⟩ := ite_false_eq_none h
  simp only [regionCoB, renImageB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h14,
    h15, h16, h18, h19, h20, h21, h22, h23, Bool.and_self]

/-- The stages of the gate `regionCoStage` at no callee table, from `coClass` to `cellRegions`,
    in the order of its definition. -/
def gateStages : List String :=
  ["coClass", "coCfgB", "coEntryFix", "renB", "coResultName", "coResultCopy", "regionResultB",
    "regMerge", "regionNopB", "fuseOKL", "fuseResultName", "regionFoldB", "ownedCheckMC",
    "idxInvCheckB", "regionPrintedB", "physImgB", "regionImgB", "frameOkB", "entryB",
    "cellNamesRB", "cellRegions"]

/-- At no callee table every stage `regionCoStage` names is in `gateStages`. -/
theorem regionCoStage_mem {σ : AbiLayout} {nm : String → String} {body : Lcmd}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {cert : List (String × String)}
    {fn : String} {s : String} (h : regionCoStage σ nm body t code res cert none fn = some s) :
    s ∈ gateStages := by
  dsimp only [regionCoStage] at h
  rcases ite_false_eq_some h with ⟨hc, -⟩ | h
  · simp only [Option.all_none, Bool.true_eq_false] at hc
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨hc, -⟩ | h
  · simp only [Option.all_none, Bool.true_eq_false] at hc
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  rcases ite_false_eq_some h with ⟨-, hs⟩ | h
  · simp [← hs, gateStages]
  cases h

/-- At no callee table, the gate names no refusing stage when it names none of `gateStages`. -/
theorem regionCoStage_eq_none_of_ne {σ : AbiLayout} {nm : String → String} {body : Lcmd}
    {t : JasminTy} {code : List LinstrRM} {res : List LOperand} {cert : List (String × String)}
    {fn : String} (h : ∀ s ∈ gateStages, regionCoStage σ nm body t code res cert none fn ≠ some s) :
    regionCoStage σ nm body t code res cert none fn = none := by
  cases hc : regionCoStage σ nm body t code res cert none fn with
  | none => rfl
  | some s => exact absurd hc (h s (regionCoStage_mem hc))

/-- **The back half accepts when each of its stages does**: on a program `p` that passes
    `regionExportableB`, has no `call`, and whose narrow-word stages return `q`, when the
    legalised `q` passes `regionExportableB`, its export is `r0`, its allocation is `(P, cert)`,
    the first printed body of `P` is `b`, the gated encoder accepts `b`, the side conditions
    `regionFrameOkB` of the frame renaming of the webs of `r0` hold, and at the export the gate
    checks (`regionGateExp`) the gate names no refusing stage and the constant-time gate passes,
    `compileRegion` returns a result. -/
theorem compileRegion_isSome_of_stages {σ : AbiLayout} {a : AbiNames} {Γ : Ctxt jasminDialect}
    {t : JasminTy} {p : NFProg jasminDialect Γ [t]}
    {q : NFProg jasminDialect (Γ.map NarrowWords.wideTy) [NarrowWords.wideTy t]} {r0 : Exported}
    {P : Lprog} {cert : List (String × String)} {b : Lcmd}
    (hE : regionExportableB p = true) (hcf : p.callFree = true)
    (hq : NarrowWords.narrowPrep p = some q)
    (hL : regionExportableB (legalizeRegion q) = true)
    (hr0 : exportR (Γ.map NarrowWords.wideTy).length a.fname (legalizeRegion q)
      (Γ.map NarrowWords.wideTy).length 0 = some r0)
    (hP : regionLprogC a (legalizeRegion q) none (regionWebsEx σ exportReg) = some (P, cert))
    (hb : firstBody (regionPrinted P) = some b)
    (hbs : (X86Backend.LprogBytes.encodeLfundefBytesChecked b).isSome = true)
    (hok : regionFrameOkB σ a none (NarrowWords.wideTy t)
      (regionWebsAt (regionWebsEx σ exportReg) none r0) = true)
    (hco : regionCoStage σ exportReg b (NarrowWords.wideTy t)
      (regionGateExp a none (NarrowWords.wideTy t)
        (regionWebsAt (regionWebsEx σ exportReg) none r0)).code
      (regionGateExp a none (NarrowWords.wideTy t)
        (regionWebsAt (regionWebsEx σ exportReg) none r0)).res cert none a.fname = none)
    (hct : regionCtB σ exportReg b (NarrowWords.wideTy t)
      (regionGateExp a none (NarrowWords.wideTy t)
        (regionWebsAt (regionWebsEx σ exportReg) none r0)).code
      (regionGateExp a none (NarrowWords.wideTy t)
        (regionWebsAt (regionWebsEx σ exportReg) none r0)).res cert = true) :
    (compileRegion σ a p).isSome = true := by
  have hcq : q.callFree = true := (NarrowWords.callFree_narrowPrep hq).trans hcf
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hbs
  unfold compileRegion regionBack
  simp only [hE, hq, hL, hr0, ite_true, Option.bind_some,
    regionCallee_of_callFree (legalizeRegion_callFree hcq), hP, regionEncode, hb,
    calleeBytes_none, hbs, regionGateOkB, hok, regionCoB_of_regionCoStage_eq_none hco,
    calleeCtB, hct, Bool.and_self, Option.isSome_some]

/-! ## 3. The front stages on the field domain -/

/-- On a member of the field domain the layout narrows no register and reads its result as
    words. -/
theorem fieldDomB_abi {e : _root_.Hax.TExpr} {σ : AbiLayout} (h : fieldDomB e σ = true) :
    σ.widths = [] ∧ ∃ r n, σ.result = .words r n := by
  unfold fieldDomB at h
  split at h
  · simp only [fieldAbiB, Bool.and_eq_true] at h
    refine ⟨List.isEmpty_iff.mp h.2, ?_⟩
    have hr := h.1.1.1.2
    cases hres : σ.result <;> simp [hres, resultWords?] at hr ⊢
  · cases h

/-- **A field expression is the call `fieldLit m p k` at a modulus with a wide template**,
    with `n = fieldLimbs p` words. -/
theorem fieldDomE_wide {e : _root_.Hax.TExpr} {k n : Nat} (h : fieldDomE e = some (k, n)) :
    ∃ m p, (m, k) ∈ fieldMethods ∧ 2 ^ 64 ≤ p ∧ (wideTemplateOf p).isSome = true
      ∧ n = fieldLimbs p ∧ e.erase = fieldLit m p k := by
  unfold fieldDomE at h
  split at h
  · rename_i v f a ta b tb tr w tw te
    split at h
    · rename_i m p hf
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
        Bool.or_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hfl⟩, rfl⟩, rfl⟩, rfl⟩, hb⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h64⟩, hp⟩, hn⟩,
        rfl, rfl⟩ := h
      obtain rfl : f = fieldHead m p :=
        String.toList_inj.mp (by rw [hfl]; simp [fieldHead])
      obtain ⟨W, hW⟩ := FieldWideInline.wideTemplateOf_isSome h64 hp hn
      refine ⟨m, p, hm, h64, by simp [hW], rfl, ?_⟩
      rcases hb with rfl | rfl <;> simp [_root_.Hax.TExpr.erase, fieldLit]
    · cases h
  · cases h

/-- The entry step: on the field domain `compileA` is the hax entry at no linked function, since
    the layout narrows no register and has no pair tail. -/
theorem fieldDom_compileA_eq {e : _root_.Hax.TExpr} {σ : AbiLayout} (fname : String)
    (h : fieldDomB e σ = true) :
    compileA e σ fname = haxEntry.compileR (HaxModule.single e) σ fname := by
  obtain ⟨hw, r, n, hr⟩ := fieldDomB_abi h
  rw [pairTailOf_none_compileA_eq (by simp [pairTailOf, hr]) fname (by simp [narrowOk, hw])]
  exact linkedNil_compileARegion_eq rfl σ fname

/-- **The printed body of a member of the field domain**: `b` is the first printed body, `r`
    the webs of the export and `cert` the allocation certificate that the stages of `compileA`
    produce on `e` under `σ` and the symbol `fname`, at the result type `t` of the widened
    program. -/
def FieldBody (e : _root_.Hax.TExpr) (σ : AbiLayout) (fname : String) (b : Lcmd)
    (t : JasminTy) (r : Exported) (cert : List (String × String)) : Prop :=
  ∃ (t0 : JasminTy) (q : NFProg jasminDialect (nfCtx σ) [t0])
    (q' : NFProg jasminDialect ((nfCtx σ).map NarrowWords.wideTy) [NarrowWords.wideTy t0])
    (r0 : Exported) (P : Lprog),
    haxEntry.chainNF (HaxModule.single e) σ = some ⟨t0, q⟩
      ∧ NarrowWords.narrowPrep q = some q'
      ∧ exportR ((nfCtx σ).map NarrowWords.wideTy).length fname (legalizeRegion q')
          ((nfCtx σ).map NarrowWords.wideTy).length 0 = some r0
      ∧ r = regionWebsAt (regionWebsEx σ exportReg) none r0
      ∧ regionLprogC (nfAbiNames fname σ) (legalizeRegion q') none (regionWebsEx σ exportReg)
          = some (P, cert)
      ∧ firstBody (regionPrinted P) = some b
      ∧ t = NarrowWords.wideTy t0

/-- **The stage facts of `compileA` on the field domain**, one field per refusing stage in
    pipeline order: the front stages, the 21 conjuncts of the gate `regionCoB` as named by
    `regionCoStage`, and the three conjuncts of the constant-time gate `regionCtB`. The
    docstring of each field states the fact and, where one exists, names a theorem that proves
    it, on this domain or under a stated condition; `fieldDomB''` and `FieldDomOpen` are those
    of `Haxc/FieldDomAssemble.lean`. The fields `exportRSome`,
    `regionLprogCSome` and `firstBodySome` are the export, the allocation and the first printed
    body; their names carry a suffix because later field types mention `exportR`,
    `regionLprogC` and `firstBody`. -/
structure FieldDomStages : Prop where
  /-- The translation check: `haxToNF` refuses nothing on the field domain (`crateArrOk`,
      `haxFrontShapeOk`, `linkNameOk`). Proved as `fieldDom_refusal`
      (`Haxc/FieldDomFrontRefusal.lean`). -/
  refusal {e : _root_.Hax.TExpr} {σ : AbiLayout} (h : fieldDomB' e σ = true) :
    (HaxModule.single e).refusal? σ = none
  /-- The chain check: on a module `refusal?` accepts, the translation and the chain `extChain`
      return a program. Proved as `fieldDom_chainNF` (`Haxc/FieldDomFront.lean`) from
      `HaxModule.refusal?_eq_none_imp_extChain_isSome`. -/
  chainNF {m : HaxModule} {σ : AbiLayout} (hr : m.refusal? σ = none) :
    ∃ x, haxEntry.chainNF m σ = some x
  /-- The export test: the output of the chain on a module `refusal?` accepts passes
      `regionExportableB`. Proved as `fieldDom_exportable` (`Haxc/FieldDomFront.lean`) from
      `HaxModule.refusal?_eq_none_imp_export_isSome`. -/
  exportable {m : HaxModule} {σ : AbiLayout} {t : JasminTy}
    {q : NFProg jasminDialect (nfCtx σ) [t]} (hr : m.refusal? σ = none)
    (hq : haxEntry.chainNF m σ = some ⟨t, q⟩) : regionExportableB q = true
  /-- The narrow-word preparation is `NarrowWords.narrowPrep_of_exportable`. The legalisation:
      the legalised program passes `regionExportableB`. Proved as `fieldDom_legalize`
      (`Haxc/FieldDomFront.lean`) from `regionExportableB_legalizeRegion` and
      `regionExportableRorB_eq`. -/
  legalize {Γ : Ctxt jasminDialect} {t : JasminTy}
    {q : NFProg jasminDialect Γ [t]} (hq : regionExportableB q = true) :
    regionExportableB (legalizeRegion q) = true
  /-- The export: it returns code on a program that passes `regionExportableB`. Proved
      as `fieldDom_exportRSome` (`Haxc/FieldDomFront.lean`) from
      `exportR_isSome_of_regionExportableB`. -/
  exportRSome {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    {q : NFProg jasminDialect Γ ts} (hq : regionExportableB q = true) (nArgs : Nat)
    (fn : String) (d n : Nat) : ∃ r0, exportR nArgs fn q d n = some r0
  /-- The call-freeness check: the output of the chain on the field domain has no `call`, so the
      callee table is empty (`regionCallee_of_callFree`). Proved as `fieldDom_callFree`
      (`Haxc/FieldDomFrontRefusal.lean`). -/
  callFree {e : _root_.Hax.TExpr} {σ : AbiLayout} {t : JasminTy}
    {q : NFProg jasminDialect (nfCtx σ) [t]} (h : fieldDomB' e σ = true)
    (hq : haxEntry.chainNF (HaxModule.single e) σ = some ⟨t, q⟩) : q.callFree = true
  /-- The allocation: `regionLprogC` returns a program when the export does. Proved
      as `fieldDom_regionLprogCSome` (`Haxc/FieldDomFront.lean`), as in
      `regionLprog_isSome_iff_exportR`. -/
  regionLprogCSome {a : AbiNames} {Γ : Ctxt jasminDialect} {t : JasminTy}
    {q : NFProg jasminDialect Γ [t]} {r0 : Exported} (ex : List String)
    (hr0 : exportR Γ.length a.fname q Γ.length 0 = some r0) :
    ∃ P cert, regionLprogC a q none ex = some (P, cert)
  /-- The first printed body: the printed program of an allocation has a first body. Proved as
      `fieldDom_firstBodySome` (`Haxc/FieldDomFront.lean`). -/
  firstBodySome {a : AbiNames} {Γ : Ctxt jasminDialect} {t : JasminTy}
    {q : NFProg jasminDialect Γ [t]} {ex : List String} {P : Lprog}
    {cert : List (String × String)} (hP : regionLprogC a q none ex = some (P, cert)) :
    ∃ b, firstBody (regionPrinted P) = some b
  /-- The gated encoder accepts the printed body of the field domain. On `fieldDomB''` it
      follows from the field `printedAddrWB` of `FieldDomOpen` (`fieldDom_encode_open`, through
      `encodable_of_printedAddrWB`). -/
  encode {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    (X86Backend.LprogBytes.encodeLfundefBytesChecked b).isSome = true
  /-- The frame roots: the allocation of the webs of the export has no frame root
      (`regionFrameRoots`), so the export the gate checks is the webs
      (`regionGateExp_of_roots_nil`) and the side conditions of the frame renaming hold
      (`regionFrameOkB_of_roots_nil`). Proved as `fieldDom_frameRoots`
      (`Haxc/FieldDomNoFrameRoots.lean`). -/
  frameRoots {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionFrameRoots (nfAbiNames fname σ) none [t] r = []
  /-- The class check `coClass`: the code with the result copies is in the class `clsB` and free of
      `mulx`. Proved as `fieldDom_coClass` (`Haxc/FieldDomExport.lean`). -/
  coClass {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "coClass"
  /-- The coalescing check `coCfgB`. Proved as `fieldDom_coCfgB'`
      (`Haxc/FieldDomChainField.lean`). -/
  coCfgB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "coCfgB"
  /-- The entry-name check `coEntryFix`: the entry names are fixed by the alias map.
      Proved as `fieldDom_coEntryFix'` (`Haxc/FieldDomChainField.lean`). -/
  coEntryFix {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "coEntryFix"
  /-- The renaming check `renB`. Proved as `fieldDom_renB` (`Haxc/FieldDomRenB.lean`). -/
  renB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "renB"
  /-- The result-name check `coResultName`: the observed arrays are names of the coalesced code.
      Proved as `fieldDom_coResultName` (`Haxc/FieldDomResultName.lean`). -/
  coResultName {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "coResultName"
  /-- The result-copy check `coResultCopy`: the result copy names are names of the coalesced
      code, fixed by the renaming. Proved as `fieldDom_coResultCopy` (`Haxc/FieldDomRenB.lean`). -/
  coResultCopy {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "coResultCopy"
  /-- The result check `regionResultB`. Proved as `fieldDom_regionResultB`
      (`Haxc/FieldDomResult.lean`). -/
  regionResultB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "regionResultB"
  /-- The merge check `regionMergeB`. Proved as `fieldDom_regMerge`
      (`Haxc/FieldDomMerge.lean`). -/
  regMerge {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "regMerge"
  /-- The liveness check `regionNopB`. Proved as `fieldDom_regionNopB`
      (`Haxc/FieldDomNop.lean`). -/
  regionNopB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "regionNopB"
  /-- The fusion check `fuseOKL`. For the sum and the difference it is proved as
      `fieldDom_fuseOKL_addSub` (`Haxc/FieldDomHiFree.lean`); for the product and the square it is
      the field `fuseOKL_mul` of `FieldDomOpen`, on `fieldDomB''`. -/
  fuseOKL {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "fuseOKL"
  /-- The fusion sites check `regionSitesB`. Proved as `fieldDom_fuseResultName`
      (`Haxc/FieldDomSites.lean`). -/
  fuseResultName {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "fuseResultName"
  /-- The cell fold check `regionFoldB`. `fieldDom_regionFoldB_of_foldPos`
      (`Haxc/FieldDomFoldPos.lean`) proves it from the fold positions `FoldPos` of the fused code,
      the field `foldPos` of `FieldDomOpen`. -/
  regionFoldB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "regionFoldB"
  /-- The translation validation `ownedCheckMC` of the reference against the cell
      image of the printed body. A field of `FieldDomOpen`, on `fieldDomB''`;
      `ownedCheckMC_of_res` (`X86Backend/OwnedLprogTVCheckedComplete.lean`) is a completeness
      theorem of the check for straight-line bodies. -/
  ownedCheckMC {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "ownedCheckMC"
  /-- The index invariant check `idxInvCheckB`. A field of `FieldDomOpen`, on `fieldDomB''`;
      `fieldDom_idxInvCheckB_of_ownedCheckMC` (`Haxc/FieldDomG14.lean`) derives it from
      `ownedCheckMC`, a straight-line cell fold and the index obligations. -/
  idxInvCheckB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "idxInvCheckB"
  /-- The printed-class check: the printed body is in the class `regionPrintedB`
      (`printedAddrWB`). On `fieldDomB''` it follows from the field `printedAddrWB` of
      `FieldDomOpen` (`fieldDom_regionPrintedB_open`). -/
  regionPrintedB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "regionPrintedB"
  /-- The physical image check `physImgB`. A field of `FieldDomOpen`, on `fieldDomB''`;
      `fieldDom_physImgB_of_side` (`Haxc/FieldDomPhysImg.lean`) proves it under
      `FieldPhysImgSide`. -/
  physImgB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "physImgB"
  /-- The image gate `calleeImgBT none`. A field of `FieldDomOpen`, on `fieldDomB''`;
      `imgGateBW_of_legal` (`X86Backend/ImgGateOfLegal.lean`) proves the gate `imgGateBW` from
      legal instruction forms. -/
  regionImgB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "regionImgB"
  /-- The frame check `frameOkB`. Proved on `fieldDomB''` as `fieldDom_frameOkB`
      (`Haxc/FieldDomAssemble.lean`). -/
  frameOkB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "frameOkB"
  /-- The entry check `entryB`. `fieldDom_entryB_of_argReaders`
      (`Haxc/FieldDomEntrySlot.lean`) proves it from `ArgReaders`, which holds on `fieldDomB''`
      (`argReaders_of_fieldArgReadersB`). -/
  entryB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "entryB"
  /-- The cell names check `cellNamesRB`. Proved as `fieldDom_cellNamesRB'`
      (`Haxc/FieldDomInputAcc.lean`). -/
  cellNamesRB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "cellNamesRB"
  /-- The cell regions check. Proved as `fieldDom_cellRegions` (`Haxc/FieldDomCells.lean`). -/
  cellRegions {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname ≠ some "cellRegions"
  /-- The leak check `regionLeakB`. Its first four conjuncts are proved as
      `fieldDom_regionLeakB_head` (`Haxc/FieldDomExport.lean`); the fifth, the leak validation
      `ownedCheckML`, is a field of `FieldDomOpen`, on `fieldDomB''`. -/
  regionLeakB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionLeakB σ exportReg b t r.code r.res cert = true
  /-- The printed-body check: the printed body passes `printedAddrWB`. A field of
      `FieldDomOpen`, on `fieldDomB''`. -/
  printedAddrWB {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd}
    {t : JasminTy} {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) : printedAddrWB b = true
  /-- The constant-time image gate `imgGateCW`. On `fieldDomB''`, `fieldDom_imgGateCW_open`
      (`Haxc/FieldDomAssemble.lean`) derives it from `FieldDomOpen`, as a conjunct of the image
      gate `regionImgB`. -/
  imgGateCW {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
    {r : Exported} {cert : List (String × String)} (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    imgGateCW (X86Backend.ImageStraightCells.frameMarkC
        (regionCoParts σ exportReg b t r.code r.res cert).cells b)
      (regionSl σ exportReg b (regionCoParts σ exportReg b t r.code r.res cert))
      (X86Backend.ImageAddrCells.cellBody
        (regionSl σ exportReg b (regionCoParts σ exportReg b t r.code r.res cert)) b)
      = true

/-! ## 4. The gate stages on the field domain -/

section Gate

variable {e : _root_.Hax.TExpr} {σ : AbiLayout} {fname : String} {b : Lcmd} {t : JasminTy}
  {r : Exported} {cert : List (String × String)}

/-- The gate names no refusing stage on the field domain: all 21 conjuncts of `gateStages`. -/
theorem fieldDom_regionCoStage (S : FieldDomStages) (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCoStage σ exportReg b t r.code r.res cert none fname = none := by
  refine regionCoStage_eq_none_of_ne fun s hs => ?_
  simp only [gateStages, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [S.coClass h hB, S.coCfgB h hB, S.coEntryFix h hB,
    S.renB h hB, S.coResultName h hB, S.coResultCopy h hB,
    S.regionResultB h hB, S.regMerge h hB, S.regionNopB h hB,
    S.fuseOKL h hB, S.fuseResultName h hB, S.regionFoldB h hB,
    S.ownedCheckMC h hB, S.idxInvCheckB h hB, S.regionPrintedB h hB,
    S.physImgB h hB, S.regionImgB h hB, S.frameOkB h hB,
    S.entryB h hB, S.cellNamesRB h hB, S.cellRegions h hB]

/-- The constant-time gate passes on the field domain: `regionLeakB`, `printedAddrWB`,
    `imgGateCW`. -/
theorem fieldDom_regionCtB (S : FieldDomStages) (h : fieldDomB' e σ = true)
    (hB : FieldBody e σ fname b t r cert) :
    regionCtB σ exportReg b t r.code r.res cert = true := by
  simp only [regionCtB, S.regionLeakB h hB, S.printedAddrWB h hB,
    S.imgGateCW h hB, Bool.and_self]

end Gate

/-! ## 5. The composition -/

/-- **`compileA` accepts every member of the field domain.** The stages of `compileA` in
    pipeline order: the entry step (`fieldDom_compileA_eq`), the translation, chain and export
    tests of the front, the narrow-word preparation (`NarrowWords.narrowPrep_of_exportable`),
    the legalised gate, the export, the empty callee table, the allocation, the first printed
    body, the encoder, the frame roots (none, so the export the gate checks is the webs), the
    gate (`fieldDom_regionCoStage`) and the constant-time gate (`fieldDom_regionCtB`),
    assembled by `compileRegion_isSome_of_stages`. -/
theorem compileA_isSome_of_fieldDom (S : FieldDomStages) {e : _root_.Hax.TExpr}
    {σ : AbiLayout} (fname : String)
    (h : fieldDomB' e σ = true) : (compileA e σ fname).isSome = true := by
  rw [fieldDom_compileA_eq fname (fieldDomB_of_fieldDomB' h)]
  unfold NFEntry.compileR
  have hr := S.refusal h
  obtain ⟨⟨t0, q⟩, hq⟩ := S.chainNF hr
  rw [hq, Option.bind_some]
  have hE := S.exportable hr hq
  obtain ⟨q', hq', hE'⟩ := NarrowWords.narrowPrep_of_exportable q hE
  have hL := S.legalize hE'
  obtain ⟨r0, hr0⟩ := S.exportRSome hL ((nfCtx σ).map NarrowWords.wideTy).length fname
    ((nfCtx σ).map NarrowWords.wideTy).length 0
  obtain ⟨P, cert, hP⟩ := S.regionLprogCSome (a := nfAbiNames fname σ)
    (regionWebsEx σ exportReg) hr0
  obtain ⟨b, hb⟩ := S.firstBodySome hP
  have hB : FieldBody e σ fname b (NarrowWords.wideTy t0)
      (regionWebsAt (regionWebsEx σ exportReg) none r0) cert :=
    ⟨t0, q, q', r0, P, hq, hq', hr0, rfl, hP, hb, rfl⟩
  have hfr := S.frameRoots h hB
  have hco := fieldDom_regionCoStage S h hB
  have hct := fieldDom_regionCtB S h hB
  rw [← RegionFrameCode.regionGateExp_of_roots_nil hfr] at hco hct
  rw [show compileRegionRO σ (haxEntry.names fname σ) (⟨t0, q⟩ : (t : _) × _).snd =
      compileRegion σ (haxEntry.names fname σ) q from
    compileRegionRO_of_callFree _ _ (S.callFree h hq) []]
  exact compileRegion_isSome_of_stages hE (S.callFree h hq) hq' hL hr0 hP hb
    (S.encode h hB) (RegionFrameCode.regionFrameOkB_of_roots_nil σ hfr) hco hct

/-! ## 6. The field rows of `LeanFrontFields` -/

section Rows

open CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontFields

/-- The product at the P-256 base prime is in the field domain. -/
theorem p256Mul_fieldDom : fieldDomB' p256MulTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The square at the P-256 base prime is in the field domain. -/
theorem p256Sqr_fieldDom : fieldDomB' p256SqrTE (fieldAbi 1 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The sum at the P-256 base prime is in the field domain. -/
theorem p256Add_fieldDom : fieldDomB' p256AddTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The difference at the P-256 base prime is in the field domain. -/
theorem p256Sub_fieldDom : fieldDomB' p256SubTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The product at the secp256k1 base prime is in the field domain. -/
theorem secp256k1Mul_fieldDom : fieldDomB' secp256k1MulTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The square at the secp256k1 base prime is in the field domain. -/
theorem secp256k1Sqr_fieldDom : fieldDomB' secp256k1SqrTE (fieldAbi 1 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The sum at the secp256k1 base prime is in the field domain. -/
theorem secp256k1Add_fieldDom : fieldDomB' secp256k1AddTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The difference at the secp256k1 base prime is in the field domain. -/
theorem secp256k1Sub_fieldDom : fieldDomB' secp256k1SubTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The product at the P-384 base prime is in the field domain. -/
theorem p384Mul_fieldDom : fieldDomB' p384MulTE (fieldAbi 2 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The square at the P-384 base prime is in the field domain. -/
theorem p384Sqr_fieldDom : fieldDomB' p384SqrTE (fieldAbi 1 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The sum at the P-384 base prime is in the field domain. -/
theorem p384Add_fieldDom : fieldDomB' p384AddTE (fieldAbi 2 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The difference at the P-384 base prime is in the field domain. -/
theorem p384Sub_fieldDom : fieldDomB' p384SubTE (fieldAbi 2 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The product at the BN254 base prime is in the field domain. -/
theorem bn254Mul_fieldDom : fieldDomB' bn254MulTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The square at the BN254 base prime is in the field domain. -/
theorem bn254Sqr_fieldDom : fieldDomB' bn254SqrTE (fieldAbi 1 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The sum at the BN254 base prime is in the field domain. -/
theorem bn254Add_fieldDom : fieldDomB' bn254AddTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The difference at the BN254 base prime is in the field domain. -/
theorem bn254Sub_fieldDom : fieldDomB' bn254SubTE (fieldAbi 2 4) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The product at the BLS12-381 base prime is in the field domain. -/
theorem bls12381Mul_fieldDom : fieldDomB' bls12381MulTE (fieldAbi 2 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The square at the BLS12-381 base prime is in the field domain. -/
theorem bls12381Sqr_fieldDom : fieldDomB' bls12381SqrTE (fieldAbi 1 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The sum at the BLS12-381 base prime is in the field domain. -/
theorem bls12381Add_fieldDom : fieldDomB' bls12381AddTE (fieldAbi 2 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

/-- The difference at the BLS12-381 base prime is in the field domain. -/
theorem bls12381Sub_fieldDom : fieldDomB' bls12381SubTE (fieldAbi 2 6) = true :=
  fieldDomB'_fieldAbi (by decide +kernel) (by norm_num)

end Rows

end CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomComplete
