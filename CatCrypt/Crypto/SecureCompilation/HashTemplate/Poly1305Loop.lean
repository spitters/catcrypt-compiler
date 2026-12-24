/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LeanFrontLinked
public import CatCrypt.Crypto.SecureCompilation.Haxc.CTTotality
public import CatCrypt.Crypto.Hax.HaxRuntimeWordBuiltins
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Blocks

/-!
# The Poly1305 block loop over a message of run-time length

The entry `entryP` computes Poly1305 over a message of `L` bytes, one byte per word of `m`, in `n`
blocks, by calls of the linked step `Poly1305Linked.polyKernel`. The parameter `B` of the entry is
the number of blocks for which `m` has room. A word `past`, carried through
the loops, becomes `1` at the byte index `L`; the padded byte is `1` at `L`, `0` after it and
`m[p]` before, and the pad word of a block is `1` when `past` is still `0` after the block. The
entry has equality tests only, since an unsigned `<` is refused in a calling body.

The source semantics is computed by the weakest-precondition rules of `HaxAscent.Ascent.Wp`, one
invariant per loop.

## Main definitions

* `entryP`, `abiP`, `modP`: the block loop, its layout, and the module with the linked step.

## Main results

* `entryP_wp`: the entry returns the five words `polyMac` of the key and message bytes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Loop

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked (polyKCICheck polyKernel
  polyKernel_sem)
open CatCrypt.Crypto.Primitives.Poly1305 (bytesToNat blockToNat)
open CatCrypt.Crypto.Hax (HaxModule linkBi hax64WExit hax64Exit_of_scalarAdmit
  hax64WExit_of_ne arrayOps_hax64WExit exitScalarRes)
open _root_.Hax (TExpr ImpType ImpExpr Value Env Builtins)
open _root_.Hax.Ascent (Eval EvalArgs wp)

/-! ## 1. The entry -/

/-- The type `u64`. -/
abbrev u64T : ImpType := .uint .w64

/-- The type `usize`. -/
abbrev usz : ImpType := .uint .wsize

/-- The type of an array of `k` words. -/
abbrev arrT (k : Nat) : ImpType := .array (.uint .w64) k

/-- A variable of type `t`. -/
def v (x : String) (t : ImpType) : TExpr := .mk (.var x) t

/-- An integer literal of type `t`. -/
def lit (n : Nat) (t : ImpType) : TExpr := .mk (.lit (.int n)) t

/-- A call of `f` with result type `t`. -/
def ap (f : String) (as : List TExpr) (t : ImpType) : TExpr := .mk (.app f as) t

/-- The statement `x = e;` at the type `t` of `x`, in the shape of the extraction. -/
def asg (x : String) (t : ImpType) (e : TExpr) : TExpr :=
  .mk (.seq (.mk (.letBind x e (.mk (.var x) t)) t) (.mk .unitVal .unit)) .unit

/-- The sequence of statements. -/
def sq (a b : TExpr) : TExpr := .mk (.seq a b) .unit

/-- The statement `a[i] = e;` on the array `a` of type `t`. -/
def upd (a : String) (t : ImpType) (i e : TExpr) : TExpr :=
  asg a t (ap "array_update" [v a t, i, e] t)

/-- The counted loop `for i in lo..hi { body }`. -/
def forL (i : String) (lo hi body : TExpr) : TExpr := .mk (.forFold i lo hi body) .unit

/-- The binding `let x = e; body` of result type `t`. -/
def letIn (x : String) (e body : TExpr) (t : ImpType) : TExpr := .mk (.letBind x e body) t

/-- `a + b` on indices. -/
def addS (a b : TExpr) : TExpr := ap "wrapping_add#size" [a, b] usz

/-- `a * b` on indices. -/
def mulS (a b : TExpr) : TExpr := ap "wrapping_mul#size" [a, b] usz

/-- The word `a[i]`. -/
def idx (a : String) (k : Nat) (i : TExpr) : TExpr := ap "index" [v a (arrT k), i] u64T

/-- `if a = b then x else y`, as a select. -/
def selEq (a b x y : TExpr) : TExpr := ap "select" [ap "Eq" [a, b] .bool, x, y] u64T

/-- The call of the linked step, `o = poly1305_block(o, s);` -/
def callK : TExpr :=
  asg "o" (arrT 5) (ap "poly1305_block" [v "o" (arrT 5), v "s" (arrT 10)] (arrT 5))

/-- The copy loop `for i in 0..3 { s[i] = o[i] }` of the accumulator. -/
def copyAcc : TExpr :=
  forL "i" (lit 0 usz) (lit 3 usz) (upd "s" (arrT 10) (v "i" usz) (idx "o" 5 (v "i" usz)))

/-- The padded byte at `p` from the flag `past` of the indices before `p`. -/
def padByte (B : Nat) : TExpr :=
  selEq (v "p" usz) (v "L" usz) (lit 1 u64T)
    (selEq (v "past" u64T) (lit 1 u64T) (lit 0 u64T) (idx "m" (16 * B) (v "p" usz)))

/-- The index `p = 16 b + 8 j + k`. -/
def idxP : TExpr :=
  addS (addS (mulS (lit 16 usz) (v "b" usz)) (mulS (lit 8 usz) (v "j" usz))) (v "k" usz)

/-- The update `w = (w >> 8) | (byte << 56)`. -/
def stepW (B : Nat) : TExpr :=
  asg "w" u64T (ap "BitOr#64" [ap "Shr#64" [v "w" u64T, lit 8 u64T] u64T,
    ap "Shl#64" [padByte B, lit 56 u64T] u64T] u64T)

/-- The update of `past`: it becomes `1` at the index `L`. -/
def stepPast : TExpr :=
  asg "past" u64T (selEq (v "p" usz) (v "L" usz) (lit 1 u64T) (v "past" u64T))

/-- The loop of the eight bytes of a word. -/
def wordLoop (B : Nat) : TExpr :=
  forL "k" (lit 0 usz) (lit 8 usz) (letIn "p" idxP (sq (stepW B) stepPast) .unit)

/-- The word `j` of block `b`, stored at `s[5 + j]`. -/
def padWord (B : Nat) : TExpr :=
  letIn "w" (lit 0 u64T)
    (sq (wordLoop B) (upd "s" (arrT 10) (addS (lit 5 usz) (v "j" usz)) (v "w" u64T))) .unit

/-- The store of the pad word of a block. -/
def storePad : TExpr :=
  upd "s" (arrT 10) (lit 7 usz) (selEq (v "past" u64T) (lit 1 u64T) (lit 0 u64T) (lit 1 u64T))

/-- The body of the block loop. -/
def blockP (B : Nat) : TExpr :=
  sq copyAcc (sq (forL "j" (lit 0 usz) (lit 2 usz) (padWord B)) (sq storePad callK))

/-- The loop that clears the accumulator words. -/
def initAcc : TExpr :=
  forL "i" (lit 0 usz) (lit 3 usz) (upd "o" (arrT 5) (v "i" usz) (lit 0 u64T))

/-- The loop that stores the tag of the empty message. -/
def initTag : TExpr :=
  forL "i" (lit 0 usz) (lit 2 usz)
    (upd "o" (arrT 5) (addS (lit 3 usz) (v "i" usz)) (idx "s" 10 (addS (lit 8 usz) (v "i" usz))))

/-- **The block loop**: the accumulator `0` and the tag `s` of the empty message in `o`, then
    `n` steps. -/
def entryP (B : Nat) : TExpr :=
  letIn "o" (v "o" (arrT 5)) (letIn "s" (v "s" (arrT 10)) (letIn "past" (lit 0 u64T)
    (.mk (.seq (sq initAcc (sq initTag (forL "b" (lit 0 usz) (v "n" usz) (blockP B))))
      (v "o" (arrT 5))) (arrT 5)) (arrT 5)) (arrT 5)) (arrT 5)

/-- `o` (5 words) at `%rdi`; `s` (10 words) at `%rsi`, with `r` in the words `3, 4` and the key
    half `s` in the words `8, 9`; `m` (`16 B` bytes, one per word) at `%rdx`; the length `L` in
    `%rcx`; the count `n ≤ B` in `%r8`. -/
def abiP (B : Nat) : AbiLayout :=
  { args := [⟨"o", "%rdi", .words 5⟩, ⟨"s", "%rsi", .words 10⟩, ⟨"m", "%rdx", .words (16 * B)⟩,
      ⟨"L", "%rcx", .scalar⟩, ⟨"n", "%r8", .scalar⟩]
    consts := [], result := .words "%rdi" 5, bounds := [("%r8", B)], frameLo := -16384,
    frameHi := -8 }

/-- The module of `entryP` with the linked step. -/
def modP (B : Nat) (hc : polyKCICheck = true) : HaxModule := ⟨entryP B, [], 0, [polyKernel hc]⟩

/-! ## 2. The builtin table of the module -/

/-- The table of the module: the linked step over `hax64WExit`. -/
abbrev tab (hc : polyKCICheck = true) : Builtins := linkBi [polyKernel hc] hax64WExit

/-- At every name other than that of the step the table is `hax64WExit`. -/
theorem tab_ne (hc : polyKCICheck = true) {g : String} (hg : g ≠ "poly1305_block")
    (vals : List Value) : tab hc g vals = hax64WExit g vals := by
  rw [tab, CatCrypt.Crypto.Hax.linkBi_cons]
  exact ite_eq_right fun h => hg h.symm

/-- The value of an array of words. -/
def arr {n : Nat} (a : Fin n → BitVec 64) : Value :=
  .array (List.ofFn fun i => .int ((a i).toNat : Int))

/-- `arr` is the value `arrVal` of a denotation. -/
theorem arr_eq_arrVal {n : Nat} (a : Fin n → BitVec 64) : arr a = arrVal a := by
  unfold arr arrVal
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_ofFn] at h1
  cases n with
  | zero => omega
  | succ n =>
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range,
        VIR.JasminDialect.stackGet, Nat.mod_eq_of_lt h1]

/-- The value of an array of words decodes as the array. -/
theorem dec_arr {n : Nat} (a : Fin n → BitVec 64) :
    CatCrypt.Crypto.Hax.ImpToNF.dec (.arr n (.word 64)) (arr a) = some a := by
  rw [arr_eq_arrVal, FieldWideDecl.arrVal_eq_wordsOf]
  exact FieldWideDecl.dec_wordsOf a

/-- The step in the table. -/
theorem tab_step (hc : polyKCICheck = true) (O : Fin 5 → BitVec 64) (S : Fin 10 → BitVec 64) :
    tab hc "poly1305_block" [arr O, arr S] = some (arr (polyStep S)) := by
  rw [tab, CatCrypt.Crypto.Hax.linkBi_cons, arr_eq_arrVal (polyStep S)]
  exact (ite_eq_left rfl).trans (polyKernel_sem hc O S (dec_arr O) (dec_arr S))

/-- The word of an array in the table. -/
theorem tab_index (hc : polyKCICheck = true) {n : Nat} (a : Fin n → BitVec 64) {i : Nat}
    (hi : i < n) : tab hc "index" [arr a, .int i] = some (.int (a ⟨i, hi⟩).toNat) := by
  rw [tab_ne hc (by decide), arr, arrayOps_hax64WExit.index _ i (by simpa using hi) (by simp)]
  simp

/-- The update of an array in the table. -/
theorem tab_update (hc : polyKCICheck = true) {n : Nat} (a : Fin n → BitVec 64) {i x : Nat}
    (hi : i < n) (hx : x < 2 ^ 64) : tab hc "array_update" [arr a, .int i, .int x] =
      some (arr (Function.update a ⟨i, hi⟩ (BitVec.ofNat 64 x))) := by
  rw [tab_ne hc (by decide), arr, arrayOps_hax64WExit.update _ i _ (by simpa using hi), arr]
  refine congrArg (fun l => some (Value.array l)) ?_
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, Function.update_self, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  · have : (⟨j, by simpa using h2⟩ : Fin n) ≠ ⟨i, hi⟩ := by simp [Ne.symm h]
    rw [ite_eq_right h, Function.update_of_ne this]

/-- The word operations of the entry in the table, from their value in the `u64` table. -/
theorem tab_word (hc : polyKCICheck = true) {f : String}
    (hf : f = "BitOr#64" ∨ f = "Shl#64" ∨ f = "Shr#64" ∨ f = "wrapping_add#size" ∨
      f = "wrapping_mul#size") {g : Nat → Nat → Option Nat}
    (hwo : ∀ a b : Int, _root_.Hax.hax64WordOps f [.int a, .int b] = _root_.Hax.u64BinOp a b g)
    {a b r : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hg : g a b = some r) (hr : r < 2 ^ 64) :
    tab hc f [.int a, .int b] = some (.int r) := by
  have hbi := CTTotality.hax64Builtins_u64 hwo ha hb hg
  have hto : CatCrypt.Crypto.Hax.exitMarshalOk (CatCrypt.Crypto.Hax.towerOfCallName f) =
      CatCrypt.Crypto.Hax.exitMarshalOk (CatCrypt.Crypto.Hax.towerOfCallName_default f) := rfl
  rw [tab_ne hc (by rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide)]
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
  refine CTTotality.hax64WExit_word (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) ?_ ?_ ha hb hr hbi <;> (try rw [hto]) <;>
    simp [exitScalarRes, CatCrypt.Crypto.Hax.exitScalarCall, CatCrypt.Crypto.Hax.exitScalarCalls,
      CatCrypt.Crypto.Hax.towerOfCallName_default, CatCrypt.Crypto.Hax.arrCtorLen,
      CatCrypt.Crypto.Hax.exitMarshalOk, CatCrypt.Crypto.Jasmin.LowCT.TowerType.storageBytes]

/-- `a + b` on indices in the table. -/
theorem tab_add (hc : polyKCICheck = true) {a b : Nat} (h : a + b < 2 ^ 64) :
    tab hc "wrapping_add#size" [.int a, .int b] = some (.int (a + b : Nat)) :=
  tab_word hc (by simp) _root_.Hax.hax64WordOps_wrapping_addSize (by omega) (by omega)
    (by rw [Nat.mod_eq_of_lt h]) h

/-- `a * b` on indices in the table. -/
theorem tab_mul (hc : polyKCICheck = true) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : a * b < 2 ^ 64) :
    tab hc "wrapping_mul#size" [.int a, .int b] = some (.int (a * b : Nat)) :=
  tab_word hc (by simp) _root_.Hax.hax64WordOps_wrapping_mulSize ha hb
    (by rw [Nat.mod_eq_of_lt h]) h

/-- The equality test in the table. -/
theorem tab_eq (hc : polyKCICheck = true) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    tab hc "Eq" [.int a, .int b] = some (.bool (decide (a = b))) := by
  have hto : CatCrypt.Crypto.Hax.exitMarshalOk (CatCrypt.Crypto.Hax.towerOfCallName "Eq") =
      CatCrypt.Crypto.Hax.exitMarshalOk (CatCrypt.Crypto.Hax.towerOfCallName_default "Eq") := rfl
  rw [tab_ne hc (by decide),
    hax64WExit_of_ne (by decide) (by decide) (by decide) (by decide)]
  refine hax64Exit_of_scalarAdmit (r := .bool (decide (a = b))) ?_ rfl ?_
  · unfold _root_.Hax.hax64Builtins
    rw [_root_.Hax.hax64WordOps_Eq]
    have : ((a : Int) == (b : Int)) = decide (a = b) := by
      rw [Bool.eq_iff_iff]
      simp
    rw [this]
    rfl
  · unfold CatCrypt.Crypto.Hax.hax64ScalarAdmit CatCrypt.Crypto.Hax.hax64ArgsShape
    rw [hto]
    cases CatCrypt.Crypto.Hax.hax64ScalarOp "Eq" <;>
    simp [exitScalarRes, CatCrypt.Crypto.Hax.exitScalarCall, CatCrypt.Crypto.Hax.exitScalarCalls,
      CatCrypt.Crypto.Hax.towerOfCallName_default, CatCrypt.Crypto.Hax.arrCtorLen,
      CatCrypt.Crypto.Hax.hax64IntArgs, CatCrypt.Crypto.Hax.scalarValNB,
      CatCrypt.Crypto.Hax.exitMarshalOk,
      CatCrypt.Crypto.Jasmin.LowCT.TowerType.storageBytes] <;> omega

/-- The select in the table. -/
theorem tab_select (hc : polyKCICheck = true) (k : Bool) (x y : Nat) :
    tab hc "select" [.bool k, .int x, .int y] = some (.int (if k then x else y : Nat)) := by
  rw [tab_ne hc (by decide), CatCrypt.Crypto.Hax.hax64WExit_select_bool k rfl rfl]
  cases k <;> rfl

/-! ## 3. Evaluation of expressions without effects -/

/-- The expression `e` returns the plain value `x` and keeps the environment. -/
def Ev (bi : Builtins) (e : TExpr) (env : Env) (x : Value) : Prop :=
  Eval bi e.erase env x env ∧ x.isControlFlow = false

variable {bi : Builtins} {env : Env}

/-- A variable. -/
theorem ev_v {x : String} {t : ImpType} {w : Value} (h : env x = some w)
    (hw : w.isControlFlow = false) : Ev bi (v x t) env w :=
  ⟨_root_.Hax.Ascent.Eval_var_iff.mpr ⟨h, rfl⟩, hw⟩

/-- A literal. -/
theorem ev_lit (n : Nat) (t : ImpType) : Ev bi (lit n t) env (.int n) :=
  ⟨_root_.Hax.Ascent.Eval_lit_iff.mpr ⟨rfl, rfl⟩, rfl⟩

/-- A call of two arguments. -/
theorem ev_ap2 {f : String} {a b : TExpr} {t : ImpType} {x y w : Value} (ha : Ev bi a env x)
    (hb : Ev bi b env y) (hf : bi f [x, y] = some w) (hw : w.isControlFlow = false) :
    Ev bi (ap f [a, b] t) env w := by
  refine ⟨?_, hw⟩
  have he : (ap f [a, b] t).erase = .app f [a.erase, b.erase] := by
    simp [ap, TExpr.erase, TExpr.erase.eraseList]
  rw [he]
  exact _root_.Hax.Ascent.Eval_app_iff.mpr ⟨[x, y],
    _root_.Hax.Ascent.EvalArgs_cons_iff.mpr ⟨x, env, [y], ha.1, ha.2,
      _root_.Hax.Ascent.EvalArgs_cons_iff.mpr ⟨y, env, [], hb.1, hb.2,
        _root_.Hax.Ascent.EvalArgs_nil_iff.mpr ⟨rfl, rfl⟩, rfl⟩, rfl⟩, hf⟩

/-- A call of three arguments. -/
theorem ev_ap3 {f : String} {a b c : TExpr} {t : ImpType} {x y z w : Value}
    (ha : Ev bi a env x) (hb : Ev bi b env y) (hc : Ev bi c env z)
    (hf : bi f [x, y, z] = some w) (hw : w.isControlFlow = false) :
    Ev bi (ap f [a, b, c] t) env w := by
  refine ⟨?_, hw⟩
  have he : (ap f [a, b, c] t).erase = .app f [a.erase, b.erase, c.erase] := by
    simp [ap, TExpr.erase, TExpr.erase.eraseList]
  rw [he]
  exact _root_.Hax.Ascent.Eval_app_iff.mpr ⟨[x, y, z],
    _root_.Hax.Ascent.EvalArgs_cons_iff.mpr ⟨x, env, [y, z], ha.1, ha.2,
      _root_.Hax.Ascent.EvalArgs_cons_iff.mpr ⟨y, env, [z], hb.1, hb.2,
        _root_.Hax.Ascent.EvalArgs_cons_iff.mpr ⟨z, env, [], hc.1, hc.2,
          _root_.Hax.Ascent.EvalArgs_nil_iff.mpr ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hf⟩

variable {hc : polyKCICheck = true}

/-- A sum of indices. -/
theorem ev_addS {a b : TExpr} {x y : Nat} (ha : Ev (tab hc) a env (.int x))
    (hb : Ev (tab hc) b env (.int y)) (h : x + y < 2 ^ 64) :
    Ev (tab hc) (addS a b) env (.int (x + y : Nat)) :=
  ev_ap2 ha hb (tab_add hc h) rfl

/-- A product of indices. -/
theorem ev_mulS {a b : TExpr} {x y : Nat} (ha : Ev (tab hc) a env (.int x))
    (hb : Ev (tab hc) b env (.int y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : x * y < 2 ^ 64) : Ev (tab hc) (mulS a b) env (.int (x * y : Nat)) :=
  ev_ap2 ha hb (tab_mul hc hx hy h) rfl

/-- A read of an array. -/
theorem ev_idx {a : String} {n : Nat} {A : Fin n → BitVec 64} {i : TExpr} {x : Nat}
    (hA : env a = some (arr A)) (hi : Ev (tab hc) i env (.int x)) (hx : x < n) :
    Ev (tab hc) (idx a n i) env (.int (A ⟨x, hx⟩).toNat) :=
  ev_ap2 (ev_v hA rfl) hi (tab_index hc A hx) rfl

/-- A select on an equality test. -/
theorem ev_selEq {a b c d : TExpr} {x y z w : Nat} (ha : Ev (tab hc) a env (.int x))
    (hb : Ev (tab hc) b env (.int y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hz : Ev (tab hc) c env (.int z)) (hw : Ev (tab hc) d env (.int w)) :
    Ev (tab hc) (selEq a b c d) env (.int (if x = y then z else w : Nat)) := by
  refine ev_ap3 (ev_ap2 ha hb (tab_eq hc hx hy) rfl) hz hw ?_ rfl
  rw [tab_select]
  simp

/-! ## 4. Statements -/

variable {Φ Ψ : Value → Env → Prop}

/-- A binding. -/
theorem wp_letIn {x : String} {e b : TExpr} {t : ImpType} {w : Value} (he : Ev bi e env w)
    (hb : wp bi b.erase Φ Ψ (env.extend x w)) : wp bi (letIn x e b t).erase Φ Ψ env := by
  have h : (letIn x e b t).erase = .letBind x e.erase b.erase := by simp [letIn, TExpr.erase]
  rw [h, _root_.Hax.Ascent.wp_letBind]
  exact ⟨w, env, he.1, .inl ⟨he.2, hb⟩⟩

/-- An assignment. -/
theorem wp_asg {x : String} {e : TExpr} {t : ImpType} {w : Value} (he : Ev bi e env w)
    (hb : Φ .unit (env.extend x w)) : wp bi (asg x t e).erase Φ Ψ env := by
  have h : (asg x t e).erase = .seq (.letBind x e.erase (.var x)) .unitVal := by
    simp [asg, TExpr.erase]
  rw [h, _root_.Hax.Ascent.wp_seq, _root_.Hax.Ascent.wp_letBind]
  exact ⟨w, env, he.1, .inl ⟨he.2, _root_.Hax.Ascent.wp_var.mpr
    ⟨w, by simp [Env.extend], .inl ⟨he.2, _root_.Hax.Ascent.wp_unitVal.mpr hb⟩⟩⟩⟩

/-- A sequence. -/
theorem wp_sq {a b : TExpr} (h : wp bi a.erase (fun _ s => wp bi b.erase Φ Ψ s) Ψ env) :
    wp bi (sq a b).erase Φ Ψ env := by
  have he : (sq a b).erase = .seq a.erase b.erase := by simp [sq, TExpr.erase]
  rw [he, _root_.Hax.Ascent.wp_seq]
  exact h

/-- An update of an array. -/
theorem wp_upd {a : String} {n : Nat} {A : Fin n → BitVec 64} {i e : TExpr} {x y : Nat}
    (hA : env a = some (arr A)) (hi : Ev (tab hc) i env (.int x))
    (he : Ev (tab hc) e env (.int y)) (hx : x < n) (hy : y < 2 ^ 64)
    (hb : Φ .unit (env.extend a (arr (Function.update A ⟨x, hx⟩ (BitVec.ofNat 64 y))))) :
    wp (tab hc) (upd a (arrT n) i e).erase Φ Ψ env :=
  wp_asg (ev_ap3 (ev_v hA rfl) hi he (tab_update hc A hx hy) rfl) hb

/-- **A counted loop** from `a` to `b ≥ a`, by an invariant indexed by the counter. -/
theorem wp_forL {i : String} {lo hi body : TExpr} {a b : Nat} (hab : a ≤ b)
    (Inv : Nat → Env → Prop) (hlo : Ev bi lo env (.int a)) (hhi : Ev bi hi env (.int b))
    (h0 : Inv a env)
    (hstep : ∀ k s, a ≤ k → k < b → Inv k s →
      wp bi body.erase (fun _ s' => Inv (k + 1) s') (fun _ _ => False) (s.extend i (.int k)))
    (hend : ∀ s, Inv b s → Φ .unit s) : wp bi (forL i lo hi body).erase Φ Ψ env := by
  have he : (forL i lo hi body).erase = .forFold i lo.erase hi.erase body.erase := by
    simp [forL, TExpr.erase]
  rw [he]
  refine _root_.Hax.Ascent.wp_forFold (a := a) (b := b)
    (fun j s => ∃ k : Nat, j = k ∧ Inv k s) ?_ ?_ ?_
  · exact ⟨_, env, hlo.1, .inl ⟨hlo.2, rfl, _, env, hhi.1, .inl ⟨hhi.2, rfl, a, rfl, h0⟩⟩⟩
  · rintro _ s h1 h2 ⟨k, rfl, hI⟩
    exact _root_.Hax.Ascent.wp_mono (hstep k s (by omega) (by omega) hI)
      (fun _ s' _ h => ⟨k + 1, by push_cast; rfl, h⟩) (fun _ _ _ h => h.elim)
  · rintro s ⟨k, hk, hI⟩
    obtain rfl : k = b := by omega
    exact hend s hI

/-! ## 5. The state of the loops -/

/-- The flag `past` before the index `p`: `1` after the end of the message. -/
def pastAt (msg : List UInt8) (p : Nat) : Nat := if p ≤ msg.length then 0 else 1

/-- The environment holds the arrays `o` and `s`, the message words `M`, the length, the block
    count and the flag. -/
structure St {B : Nat} (M : Fin (16 * B) → BitVec 64) (len n : Nat) (env : Env)
    (o : Fin 5 → BitVec 64) (s : Fin 10 → BitVec 64) (past : Nat) : Prop where
  o : env "o" = some (arr o)
  s : env "s" = some (arr s)
  m : env "m" = some (arr M)
  L : env "L" = some (.int len)
  n : env "n" = some (.int n)
  past : env "past" = some (.int past)

/-- A lookup at another name. -/
theorem extend_ne {x y : String} {w : Value} (h : y ≠ x) : env.extend x w y = env y := by
  simp [Env.extend, h]

/-- A lookup at the name. -/
theorem extend_self {x : String} {w : Value} : env.extend x w x = some w := by
  simp [Env.extend]

variable {B : Nat} {M : Fin (16 * B) → BitVec 64} {len n : Nat} {o o' : Fin 5 → BitVec 64}
  {S S' : Fin 10 → BitVec 64} {past past' : Nat}

/-- A binding of another name keeps the state. -/
theorem St.ext (h : St M len n env o S past) {x : String} {w : Value}
    (hx : x ∉ ["o", "s", "m", "L", "n", "past"] := by decide) :
    St M len n (env.extend x w) o S past := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  exact ⟨(extend_ne (Ne.symm h1)).trans h.o, (extend_ne (Ne.symm h2)).trans h.s,
    (extend_ne (Ne.symm h3)).trans h.m, (extend_ne (Ne.symm h4)).trans h.L,
    (extend_ne (Ne.symm h5)).trans h.n, (extend_ne (Ne.symm h6)).trans h.past⟩

/-- A new array `o`. -/
theorem St.setO (h : St M len n env o S past) : St M len n (env.extend "o" (arr o')) o' S past :=
  ⟨extend_self, (extend_ne (by decide)).trans h.s, (extend_ne (by decide)).trans h.m,
    (extend_ne (by decide)).trans h.L, (extend_ne (by decide)).trans h.n,
    (extend_ne (by decide)).trans h.past⟩

/-- A new array `s`. -/
theorem St.setS (h : St M len n env o S past) : St M len n (env.extend "s" (arr S')) o S' past :=
  ⟨(extend_ne (by decide)).trans h.o, extend_self, (extend_ne (by decide)).trans h.m,
    (extend_ne (by decide)).trans h.L, (extend_ne (by decide)).trans h.n,
    (extend_ne (by decide)).trans h.past⟩

/-- A new flag. -/
theorem St.setPast (h : St M len n env o S past) :
    St M len n (env.extend "past" (.int past')) o S past' :=
  ⟨(extend_ne (by decide)).trans h.o, (extend_ne (by decide)).trans h.s,
    (extend_ne (by decide)).trans h.m, (extend_ne (by decide)).trans h.L,
    (extend_ne (by decide)).trans h.n, extend_self⟩

/-- An update that brings one more entry of an array to its target. -/
theorem update_target {k : Nat} {A t : Fin k → BitVec 64} {P P' : Nat → Prop} {q : Nat}
    (hq : q < k) {x : BitVec 64} (h : ∀ i : Fin k, P i.1 → A i = t i) (hx : x = t ⟨q, hq⟩)
    (hP : ∀ i, P' i → P i ∨ i = q) (i : Fin k) (hi : P' i.1) :
    Function.update A ⟨q, hq⟩ x i = t i := by
  by_cases he : i = ⟨q, hq⟩
  · subst he
    rw [Function.update_self, hx]
  · rw [Function.update_of_ne he]
    exact h i ((hP _ hi).resolve_right fun h => he (Fin.ext h))

/-! ## 6. The loops -/

variable {key msg : List UInt8}

/-- One byte into a word: the shift by a byte and the new top byte. -/
theorem step_word {k V c : Nat} (hk : k < 8) (hV : V < 2 ^ (8 * k)) (hc : c < 256) :
    ((V * 2 ^ (64 - 8 * k)) % 2 ^ 64) >>> 8 % 2 ^ 64 ||| (c % 2 ^ 64) <<< 56 % 2 ^ 64 % 2 ^ 64 =
      (V + c * 2 ^ (8 * k)) * 2 ^ (64 - 8 * (k + 1)) := by
  have hor : ∀ a : Nat, a < 72057594037927936 →
      a ||| c * 72057594037927936 = a + c * 72057594037927936 := fun a ha => by
    have h := Nat.shiftLeft_add_eq_or_of_lt (i := 56) (b := a) ha c
    rw [Nat.shiftLeft_eq] at h
    rw [Nat.or_comm, Nat.add_comm]
    exact h.symm
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := c) (by omega),
    Nat.mod_mod, Nat.mod_eq_of_lt (a := c * 2 ^ 56) (by omega)]
  interval_cases k <;>
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at hV ⊢ <;>
    rw [hor _ (by omega)] <;> omega

/-- The value of the update of `w`, from the values of `w` and of the padded byte. -/
theorem ev_stepW {V c r : Nat} (hw : env "w" = some (.int V))
    (hp : Ev (tab hc) (padByte B) env (.int c)) (hV : V < 2 ^ 64) (hc256 : c < 256)
    (hr : (V % 2 ^ 64) >>> 8 % 2 ^ 64 ||| (c % 2 ^ 64) <<< 56 % 2 ^ 64 % 2 ^ 64 = r)
    (hr' : r < 2 ^ 64) :
    Ev (tab hc) (ap "BitOr#64" [ap "Shr#64" [v "w" u64T, lit 8 u64T] u64T,
      ap "Shl#64" [padByte B, lit 56 u64T] u64T] u64T) env (.int r) := by
  have h1 : (V % 2 ^ 64) >>> 8 < 2 ^ 64 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have h2 : (c % 2 ^ 64) <<< 56 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have e1 : tab hc "Shr#64" [.int V, .int (8 : Nat)] = some (.int ((V % 2 ^ 64) >>> 8 : Nat)) :=
    tab_word hc (.inr (.inr (.inl rfl))) _root_.Hax.hax64WordOps_shr hV (by omega)
      (ite_eq_left (by omega)) h1
  have e2 : tab hc "Shl#64" [.int c, .int (56 : Nat)] =
      some (.int ((c % 2 ^ 64) <<< 56 % 2 ^ 64 : Nat)) :=
    tab_word hc (.inr (.inl rfl)) _root_.Hax.hax64WordOps_shl (by omega) (by omega)
      (ite_eq_left (by omega)) h2
  generalize (V % 2 ^ 64) >>> 8 = x at *
  generalize (c % 2 ^ 64) <<< 56 % 2 ^ 64 = y at *
  exact ev_ap2 (ev_ap2 (ev_v hw rfl) (ev_lit 8 _) e1 rfl) (ev_ap2 hp (ev_lit 56 _) e2 rfl)
    (tab_word hc (.inl rfl)
      (fun _ _ => CatCrypt.Crypto.Hax.WordOpsSim.hax64WordOps_bitOr64) h1 h2
      (congrArg some hr) hr') rfl

/-- **The loop of the eight bytes of a word**: `w` ends as the number of the eight padded bytes
    from `a = 16 b + 8 j`. -/
theorem wordLoop_wp (hM : ∀ p (h : p < 16 * B), p < msg.length →
      (M ⟨p, h⟩).toNat = (msg.getD p 0).toNat) {b j : Nat} (hb : b < B) (hj : j < 2)
    (hB : 16 * B < 2 ^ 64) (hlen : msg.length ≤ 16 * B)
    (h : St M msg.length n env o S (pastAt msg (16 * b + 8 * j)))
    (hwe : env "w" = some (.int (0 : Nat))) (hbe : env "b" = some (.int b))
    (hje : env "j" = some (.int j))
    (hend : ∀ s, St M msg.length n s o S (pastAt msg (16 * b + 8 * j + 8)) →
      s "w" = some (.int (padSum msg (16 * b + 8 * j) 8)) → s "b" = some (.int b) →
      s "j" = some (.int j) → Φ .unit s) :
    wp (tab hc) (wordLoop B).erase Φ Ψ env := by
  refine wp_forL (a := 0) (b := 8) (by omega) (fun k s =>
    St M msg.length n s o S (pastAt msg (16 * b + 8 * j + k)) ∧
      s "w" = some (.int (padSum msg (16 * b + 8 * j) k * 2 ^ (64 - 8 * k) : Nat)) ∧
      s "b" = some (.int b) ∧ s "j" = some (.int j)) (ev_lit 0 _) (ev_lit 8 _)
    ⟨h, by simpa [padSum] using hwe, hbe, hje⟩ ?_ ?_
  · rintro k s - hk ⟨hs, hw, hsb, hsj⟩
    obtain ⟨a, ha⟩ : ∃ a, a = 16 * b + 8 * j := ⟨_, rfl⟩
    rw [← ha] at hs hw ⊢
    have hp64 : a + k < 16 * B := by omega
    have hp : Ev (tab hc) idxP (s.extend "k" (.int k)) (.int (a + k : Nat)) := by
      rw [ha]
      exact ev_addS (ev_addS
        (ev_mulS (ev_lit 16 _) (ev_v ((extend_ne (by decide)).trans hsb) rfl) (by omega)
          (by omega) (by omega))
        (ev_mulS (ev_lit 8 _) (ev_v ((extend_ne (by decide)).trans hsj) rfl) (by omega)
          (by omega) (by omega)) (by omega)) (ev_v extend_self rfl) (by omega)
    refine wp_letIn hp (wp_sq ?_)
    have hs1 := (hs.ext (x := "k") (w := .int k)).ext (x := "p") (w := .int (a + k : Nat))
    have hw1 : ((s.extend "k" (.int k)).extend "p" (.int (a + k : Nat))) "w" =
        some (.int (padSum msg a k * 2 ^ (64 - 8 * k) : Nat)) :=
      (extend_ne (by decide)).trans ((extend_ne (by decide)).trans hw)
    have hb1 : ((s.extend "k" (.int k)).extend "p" (.int (a + k : Nat))) "b" = some (.int b) :=
      (extend_ne (by decide)).trans ((extend_ne (by decide)).trans hsb)
    have hj1 : ((s.extend "k" (.int k)).extend "p" (.int (a + k : Nat))) "j" = some (.int j) :=
      (extend_ne (by decide)).trans ((extend_ne (by decide)).trans hsj)
    have hp1 : ((s.extend "k" (.int k)).extend "p" (.int (a + k : Nat))) "p" =
        some (.int (a + k : Nat)) := extend_self
    generalize (s.extend "k" (.int k)).extend "p" (.int (a + k : Nat)) = s1 at *
    have hV := padSum_lt msg a k
    have hc256 := padByteAt_lt msg (a + k)
    have hpad : Ev (tab hc) (padByte B) s1 (.int (padByteAt msg (a + k))) := by
      have h1 := ev_selEq (hc := hc) (ev_v (t := usz) hp1 rfl) (ev_v (t := usz) hs1.L rfl)
        (by omega) (by omega) (ev_lit 1 u64T)
        (ev_selEq (ev_v (t := u64T) hs1.past rfl) (ev_lit 1 u64T)
          (by unfold pastAt; split <;> omega) (by omega) (ev_lit 0 u64T)
          (ev_idx hs1.m (ev_v (t := usz) hp1 rfl) hp64))
      have h2 : (if a + k = msg.length then 1 else if pastAt msg (a + k) = 1 then 0
          else (M ⟨a + k, hp64⟩).toNat) = padByteAt msg (a + k) := by
        unfold pastAt padByteAt
        rcases Nat.lt_trichotomy (a + k) msg.length with h | h | h
        · rw [ite_eq_right (by omega), ite_eq_left (by omega : a + k ≤ msg.length),
            ite_eq_right (by omega), ite_eq_left h, hM _ _ h]
        · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left h]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega : ¬ a + k ≤ msg.length),
            ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [h2] at h1
      exact h1
    have hW : padSum msg a k * 2 ^ (64 - 8 * k) < 2 ^ 64 := by
      calc _ < 2 ^ (8 * k) * 2 ^ (64 - 8 * k) := Nat.mul_lt_mul_of_pos_right hV (by positivity)
        _ = 2 ^ 64 := by rw [← pow_add, show 8 * k + (64 - 8 * k) = 64 by omega]
    have hnew : (padSum msg a k + padByteAt msg (a + k) * 2 ^ (8 * k)) *
        2 ^ (64 - 8 * (k + 1)) < 2 ^ 64 := by
      have h3 := padSum_lt msg a (k + 1)
      rw [padSum] at h3
      calc _ < 2 ^ (8 * (k + 1)) * 2 ^ (64 - 8 * (k + 1)) :=
            Nat.mul_lt_mul_of_pos_right h3 (by positivity)
        _ = 2 ^ 64 := by
          rw [← pow_add, show 8 * (k + 1) + (64 - 8 * (k + 1)) = 64 by omega]
    refine wp_asg (ev_stepW hw1 hpad hW hc256 (step_word hk hV hc256) hnew) ?_
    have hs2 := hs1.ext (x := "w") (w := .int ((padSum msg a k + padByteAt msg (a + k) *
      2 ^ (8 * k)) * 2 ^ (64 - 8 * (k + 1)) : Nat))
    have hpe := ev_selEq (hc := hc) (ev_v (t := usz) ((extend_ne (by decide)).trans hp1) rfl)
      (ev_v (t := usz) hs2.L rfl) (by omega) (by omega) (ev_lit 1 u64T)
      (ev_v (t := u64T) hs2.past rfl)
    have hpv : (if a + k = msg.length then 1 else pastAt msg (a + k)) = pastAt msg (a + (k + 1)) := by
      unfold pastAt
      split_ifs <;> omega
    rw [hpv] at hpe
    refine wp_asg hpe ⟨hs2.setPast, ?_, ?_, ?_⟩
    · exact (extend_ne (by decide)).trans extend_self
    · exact (extend_ne (by decide)).trans ((extend_ne (by decide)).trans hb1)
    · exact (extend_ne (by decide)).trans ((extend_ne (by decide)).trans hj1)
  · rintro s ⟨hs, hw, hsb, hsj⟩
    exact hend s hs (by simpa using hw) hsb hsj

/-- The block `b` of a message. -/
def blk (msg : List UInt8) (b : Nat) : List UInt8 := (msg.drop (16 * b)).take 16

/-- The words of a block at the message slots: the two words of its 16 padded bytes. -/
theorem slots_msg (o : Fin 5 → BitVec 64) {b : Nat} (hb : 16 * b < msg.length) :
    ∀ j (h : 5 + j < 10), j < 2 →
      BitVec.ofNat 64 (padSum msg (16 * b + 8 * j) 8) =
        polySlots key o (blk msg b) ⟨5 + j, h⟩ := by
  intro j h hj
  have hB := blockToNat_padSum msg b hb
  rw [padSum_split] at hB
  have h0 := padSum_lt msg (16 * b) 8
  have h1 := padSum_lt msg (16 * b + 8) 8
  obtain ⟨c, hcdef⟩ : ∃ c, c = if 16 * b + 16 ≤ msg.length then 1 else 0 := ⟨_, rfl⟩
  rw [← hcdef] at hB
  interval_cases j
  · change _ = BitVec.ofNat 64 (blockToNat ((msg.drop (16 * b)).take 16))
    rw [hB]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]
    omega
  · change _ = BitVec.ofNat 64 (blockToNat ((msg.drop (16 * b)).take 16) / 2 ^ 64)
    rw [hB]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_one]
    omega

/-- The pad word of a block, from the flag after the block. -/
theorem slots_pad (o : Fin 5 → BitVec 64) {b : Nat} (hb : 16 * b < msg.length) :
    BitVec.ofNat 64 (if pastAt msg (16 * b + 16) = 1 then 0 else 1) =
      polySlots key o (blk msg b) ⟨7, by decide⟩ := by
  change _ = BitVec.ofNat 64 (blockToNat ((msg.drop (16 * b)).take 16) / 2 ^ 128)
  have h0 := padSum_lt msg (16 * b) 16
  rw [blockToNat_padSum msg b hb]
  congr 1
  unfold pastAt
  by_cases h : 16 * b + 16 ≤ msg.length
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by decide)]
    omega
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]
    omega

/-- **The key words**: `r` in the slots `3, 4`, `s` in the slots `8, 9`, and `0` elsewhere. -/
def keySlots (key : List UInt8) : Fin 10 → BitVec 64 :=
  ![0, 0, 0, BitVec.ofNat 64 (bytesToNat (key.take 16)),
    BitVec.ofNat 64 (bytesToNat (key.take 16) / 2 ^ 64), 0, 0, 0,
    BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16)),
    BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16) / 2 ^ 64)]

/-- The array `S` holds the key words in the slots `3, 4, 8, 9`. -/
def KeyAt (key : List UInt8) (S : Fin 10 → BitVec 64) : Prop :=
  ∀ i : Fin 10, (i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 8 ∨ i.1 = 9) → S i = keySlots key i

/-- The key slots of the input of a step are the key words. -/
theorem slots_key (o : Fin 5 → BitVec 64) (l : List UInt8) (i : Fin 10)
    (hi : i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 8 ∨ i.1 = 9) :
    keySlots key i = polySlots key o l i := by
  obtain ⟨i, h⟩ := i
  simp only at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact (rfl : _ = BitVec.ofNat 64 (bytesToNat (key.take 16))).trans
      (rfl : polySlots key o l ⟨3, h⟩ = _).symm
  · exact (rfl : _ = BitVec.ofNat 64 (bytesToNat (key.take 16) / 2 ^ 64)).trans
      (rfl : polySlots key o l ⟨4, h⟩ = _).symm
  · exact (rfl : _ = BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16))).trans
      (rfl : polySlots key o l ⟨8, h⟩ = _).symm
  · exact (rfl : _ = BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16) / 2 ^ 64)).trans
      (rfl : polySlots key o l ⟨9, h⟩ = _).symm

/-- **The body of the block loop** makes one step at the next block. -/
theorem blockP_wp (hM : ∀ p (h : p < 16 * B), p < msg.length →
      (M ⟨p, h⟩).toNat = (msg.getD p 0).toNat) {b : Nat} (hb : 16 * b < msg.length)
    (hB : 16 * B < 2 ^ 64) (hlen : msg.length ≤ 16 * B) (hS : KeyAt key S)
    (h : St M msg.length n env o S (pastAt msg (16 * b))) (hbe : env "b" = some (.int b))
    (hend : ∀ s S', St M msg.length n s (polyStep (polySlots key o (blk msg b))) S'
      (pastAt msg (16 * b + 16)) → KeyAt key S' → Φ .unit s) :
    wp (tab hc) (blockP B).erase Φ Ψ env := by
  obtain ⟨t, ht⟩ : ∃ t, t = polySlots key o (blk msg b) := ⟨_, rfl⟩
  have hb4 : b < B := by omega
  have hS0 : ∀ i : Fin 10, (i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 8 ∨ i.1 = 9) → S i = t i := fun i hi => by
    rw [hS i hi, ht]
    exact slots_key o _ i hi
  refine wp_sq (wp_forL (a := 0) (b := 3) (by omega) (fun k s => ∃ S',
    St M msg.length n s o S' (pastAt msg (16 * b)) ∧ s "b" = some (.int b) ∧
      ∀ i : Fin 10, (i.1 < k ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 8 ∨ i.1 = 9) → S' i = t i)
    (ev_lit 0 _) (ev_lit 3 _) ⟨S, h, hbe, fun i hi => hS0 i (by omega)⟩ ?_ ?_)
  · rintro k s - hk ⟨S', hs, hsb, hS'⟩
    have hs1 := hs.ext (x := "i") (w := .int k)
    refine wp_upd hs1.s (ev_v extend_self rfl)
      (ev_idx hs1.o (ev_v extend_self rfl) (show k < 5 by omega)) (show k < 10 by omega)
      (BitVec.isLt _) ⟨_, hs1.setS, ?_, ?_⟩
    · exact (extend_ne (by decide)).trans ((extend_ne (by decide)).trans hsb)
    · refine update_target (P := fun i => i < k ∨ i = 3 ∨ i = 4 ∨ i = 8 ∨ i = 9)
        (P' := fun i => i < k + 1 ∨ i = 3 ∨ i = 4 ∨ i = 8 ∨ i = 9) _ hS' ?_
        fun i hi => by omega
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ht]
      interval_cases k <;> rfl
  rintro s ⟨S1, hs, hsb, hS1⟩
  refine wp_sq (wp_forL (a := 0) (b := 2) (by omega) (fun j s => ∃ S',
    St M msg.length n s o S' (pastAt msg (16 * b + 8 * j)) ∧ s "b" = some (.int b) ∧
      ∀ i : Fin 10, (i.1 < 5 + j ∨ i.1 = 8 ∨ i.1 = 9) → S' i = t i)
    (ev_lit 0 _) (ev_lit 2 _) ⟨S1, hs, hsb, fun i hi => hS1 i (by omega)⟩ ?_ ?_)
  · rintro j s - hj ⟨S', hs, hsb, hS'⟩
    refine wp_letIn (ev_lit 0 _) (wp_sq (wordLoop_wp hM hb4 hj hB hlen
      ((hs.ext (x := "j")).ext (x := "w")) extend_self
      ((extend_ne (by decide)).trans ((extend_ne (by decide)).trans hsb))
      ((extend_ne (by decide)).trans extend_self) ?_))
    intro s' hs' hw' hb' hj'
    refine wp_upd hs'.s (ev_addS (ev_lit 5 _) (ev_v hj' rfl) (by omega)) (ev_v hw' rfl)
      (show 5 + j < 10 by omega) (padSum_lt msg _ 8) ⟨_, hs'.setS,
        (extend_ne (by decide)).trans hb',
        update_target (P := fun i => i < 5 + j ∨ i = 8 ∨ i = 9)
          (P' := fun i => i < 5 + (j + 1) ∨ i = 8 ∨ i = 9) _ hS' ?_ fun i hi => by omega⟩
    rw [ht]
    exact slots_msg o hb j _ hj
  rintro s ⟨S2, hs, hsb, hS2⟩
  replace hs : St M msg.length n s o S2 (pastAt msg (16 * b + 16)) := hs
  have hsel := ev_selEq (hc := hc) (ev_v (t := u64T) hs.past rfl) (ev_lit 1 u64T)
    (by unfold pastAt; split <;> omega) (by omega) (ev_lit 0 u64T) (ev_lit 1 u64T)
  refine wp_sq (wp_upd hs.s (ev_lit 7 _) hsel (by decide) (by split <;> omega) ?_)
  have hset : Function.update S2 ⟨7, by decide⟩
      (BitVec.ofNat 64 (if pastAt msg (16 * b + 16) = 1 then 0 else 1)) =
        polySlots key o (blk msg b) := by
    funext i
    rw [← ht]
    exact update_target (P := fun i => i < 7 ∨ i = 8 ∨ i = 9) (P' := fun i => i < 10)
      (by decide) hS2 (by rw [ht]; exact slots_pad o hb) (fun i hi => by omega) i i.2
  rw [hset]
  have hs3 := hs.setS (S' := polySlots key o (blk msg b))
  exact wp_asg (ev_ap2 (ev_v hs3.o rfl) (ev_v hs3.s rfl) (tab_step hc _ _) rfl)
    (hend _ _ hs3.setO fun i hi => (slots_key o (blk msg b) i hi).symm)

/-! ## 7. The entry -/

/-- The words of the empty message: the accumulator `0` and the key half `s`. -/
theorem polyOut_zero (hs : bytesToNat ((key.drop 16).take 16) < 2 ^ 128) :
    polyOut 0 (bytesToNat ((key.drop 16).take 16)) =
      ![0, 0, 0, keySlots key 8, keySlots key 9] := by
  generalize h : bytesToNat ((key.drop 16).take 16) = s at *
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change BitVec.ofNat 64 ((0 + s) % 2 ^ 128) =
      BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16))
    rw [h, Nat.zero_add, Nat.mod_eq_of_lt hs]
  · change BitVec.ofNat 64 ((0 + s) % 2 ^ 128 / 2 ^ 64) =
      BitVec.ofNat 64 (bytesToNat ((key.drop 16).take 16) / 2 ^ 64)
    rw [h, Nat.zero_add, Nat.mod_eq_of_lt hs]

/-- **The block loop computes Poly1305.** From an environment with the key words in the slots
    `3, 4, 8, 9` of `s`, the bytes of a message of at most `16 B` bytes in the words of `m`, its
    length in `L` and the number of its blocks in `n`, the entry returns the words `polyMac`. The
    words of `m` after the message are arbitrary. -/
theorem entryP_wp (hM : ∀ p (h : p < 16 * B), p < msg.length →
      (M ⟨p, h⟩).toNat = (msg.getD p 0).toNat) (hB : 16 * B < 2 ^ 64)
    (hlen : msg.length ≤ 16 * B) (hS : KeyAt key S)
    (ho : env "o" = some (arr o)) (hs : env "s" = some (arr S)) (hm : env "m" = some (arr M))
    (hL : env "L" = some (.int msg.length))
    (hn : env "n" = some (.int ((msg.length + 15) / 16 : Nat))) :
    wp (tab hc) (entryP B).erase (fun w _ => w = arr (polyMac key msg)) (fun _ _ => False) env := by
  have hs128 : bytesToNat ((key.drop 16).take 16) < 2 ^ 128 :=
    bytesToNat_lt16 (List.length_take_le _ _)
  obtain ⟨t, ht⟩ : ∃ t, t = polyOut 0 (bytesToNat ((key.drop 16).take 16)) := ⟨_, rfl⟩
  have ht' := ht.trans (polyOut_zero hs128)
  refine wp_letIn (ev_v ho rfl) (wp_letIn (ev_v ((extend_ne (by decide)).trans hs) rfl)
    (wp_letIn (ev_lit 0 _) ?_))
  have h0 : St M msg.length ((msg.length + 15) / 16)
      (((env.extend "o" (arr o)).extend "s" (arr S)).extend "past" (.int (0 : Nat))) o S
      (pastAt msg (16 * 0)) := by
    refine ⟨rfl, rfl, hm, hL, hn, ?_⟩
    simp [pastAt]
  generalize ((env.extend "o" (arr o)).extend "s" (arr S)).extend "past" (.int (0 : Nat)) = e0 at *
  have he : (TExpr.mk (.seq (sq initAcc (sq initTag (forL "b" (lit 0 usz) (v "n" usz) (blockP B))))
      (v "o" (arrT 5))) (arrT 5)).erase =
      .seq (sq initAcc (sq initTag (forL "b" (lit 0 usz) (v "n" usz) (blockP B)))).erase (.var "o") := by
    simp [TExpr.erase, v]
  rw [he, _root_.Hax.Ascent.wp_seq]
  refine wp_sq (wp_forL (a := 0) (b := 3) (by omega) (fun k s => ∃ o',
    St M msg.length ((msg.length + 15) / 16) s o' S (pastAt msg (16 * 0)) ∧
      ∀ i : Fin 5, i.1 < k → o' i = t i)
    (ev_lit 0 _) (ev_lit 3 _) ⟨o, h0, fun i hi => absurd hi (by omega)⟩ ?_ ?_)
  · rintro k s - hk ⟨o', hs, ho'⟩
    have hs1 := hs.ext (x := "i") (w := .int k)
    refine wp_upd hs1.o (ev_v extend_self rfl) (ev_lit 0 _) (show k < 5 by omega) (by omega)
      ⟨_, hs1.setO, update_target (P := fun i => i < k) (P' := fun i => i < k + 1) _ ho' ?_
        fun i hi => by omega⟩
    rw [ht']
    interval_cases k <;> rfl
  rintro s ⟨o1, hs1, ho1⟩
  refine wp_sq (wp_forL (a := 0) (b := 2) (by omega) (fun k s => ∃ o',
    St M msg.length ((msg.length + 15) / 16) s o' S (pastAt msg (16 * 0)) ∧
      ∀ i : Fin 5, i.1 < 3 + k → o' i = t i)
    (ev_lit 0 _) (ev_lit 2 _) ⟨o1, hs1, fun i hi => ho1 i (by omega)⟩ ?_ ?_)
  · rintro k s - hk ⟨o', hs, ho'⟩
    have hs1 := hs.ext (x := "i") (w := .int k)
    refine wp_upd hs1.o (ev_addS (ev_lit 3 _) (ev_v extend_self rfl) (by omega))
      (ev_idx hs1.s (ev_addS (ev_lit 8 _) (ev_v extend_self rfl) (by omega))
        (show 8 + k < 10 by omega)) (show 3 + k < 5 by omega) (BitVec.isLt _)
      ⟨_, hs1.setO, update_target (P := fun i => i < 3 + k) (P' := fun i => i < 3 + (k + 1)) _
        ho' ?_ fun i hi => by omega⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, ht', hS _ (by simp only; omega)]
    interval_cases k <;> rfl
  rintro s ⟨o2, hs2, ho2⟩
  have ho2' : o2 = polyIter key msg 0 := by
    funext i
    rw [ho2 i (by omega), ht]
    rfl
  rw [ho2'] at hs2
  refine wp_forL (a := 0) (b := (msg.length + 15) / 16) (by omega) (fun b s => ∃ S',
    St M msg.length ((msg.length + 15) / 16) s (polyIter key msg b) S' (pastAt msg (16 * b)) ∧
      KeyAt key S') (ev_lit 0 _) (ev_v hs2.n rfl) ⟨S, hs2, hS⟩ ?_ ?_
  · rintro b s - hb ⟨S', hs, hS'⟩
    refine blockP_wp hM (by omega) hB hlen hS' (hs.ext (x := "b")) extend_self ?_
    intro s' S'' hs' hS''
    refine ⟨S'', ?_, hS''⟩
    rw [polyIter_succ]
    exact hs'
  · rintro s ⟨S', hs, -⟩
    refine _root_.Hax.Ascent.wp_var.mpr ⟨_, hs.o, .inl ⟨rfl, ?_⟩⟩
    rw [polyMac_eq_iter]

end CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Loop
