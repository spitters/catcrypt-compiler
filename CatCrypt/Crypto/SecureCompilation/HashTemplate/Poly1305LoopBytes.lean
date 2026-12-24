/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeCTAt
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Loop

/-!
# The compiled Poly1305 block loop

The bytes that `compileA` returns for the module `Poly1305Loop.modP B` compute the Poly1305 of
RFC 8439 of a message of at most `16 B` bytes, and leak the same trace at every two entry states
that agree on the public registers: the stack register, the pointers and the block count. The key
words and the message words are secret, and the trace depends on the length only through the block
count.

The equations `polyKCICheck = true` (the compiled step) and `polyLoopCheck B hc = true` (the
compiled loop with room for `B` blocks) are closed Booleans at each numeral `B`. The Lean kernel
does not reduce them, so the theorems take them as arguments; `Poly1305Checked` proves them by
compiled evaluation, the second at `B = 1100`.

The message is held with one byte in each 64-bit word of the array at `%rdx` (`PolyEntry`).

## Main definitions

* `PolyEntry`: the entry state holds a key and a message.
* `polyLoopCheck`: `compileA` succeeds on the loop, and the translated loop keeps its call.

## Main results

* `polyLoop_haxRuns`: the source run of the loop returns the words `polyMac`.
* `polyLoop_correct`: **the compiled bytes compute the tag of RFC 8439.**
* `polyLoop_ct`: **the compiled bytes are constant time** in the key and the message.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Loop

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked (polyKCICheck polyKernel
  polyKernel_linked)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (HaltsC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState read64)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open CatCrypt.Crypto.Primitives.Poly1305 (poly1305)
open CatCrypt.Crypto.Hax (hax64WExit spineLamFree)
open _root_.Hax (Value)

/-! ## 1. The entry state -/

/-- The word `i` of the array at the address in the register `r`. -/
def wordAt (sa : AState) (r : String) (i : Nat) : BitVec 64 :=
  read64 sa.mem (sa.regs r + BitVec.ofNat 64 (8 * i))

/-- **The entry state holds a key and a message of at most `16 B` bytes**: the key half `r` in the
    words `3, 4` and the key half `s` in the words `8, 9` of the array at `%rsi`, the bytes of the
    message in the words at `%rdx`, the length in `%rcx` and the number of blocks in `%r8`. -/
structure PolyEntry (B : Nat) (key msg : List UInt8) (sa : AState) : Prop where
  len : msg.length ≤ 16 * B
  keyWords : ∀ i : Fin 10, (i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 8 ∨ i.1 = 9) →
    wordAt sa "%rsi" i.1 = keySlots key i
  msgWords : ∀ p, p < msg.length → (wordAt sa "%rdx" p).toNat = (msg.getD p 0).toNat
  lenReg : sa.regs "%rcx" = BitVec.ofNat 64 msg.length
  blocksReg : sa.regs "%r8" = BitVec.ofNat 64 ((msg.length + 15) / 16)

/-- The value of the words at an address is the value of the array of these words. -/
theorem array_wordsAt (sa : AState) (r : String) (n : Nat) :
    Value.array (wordsAt sa.mem (sa.regs r) n) = arr fun i : Fin n => wordAt sa r i.1 := by
  unfold arr wordsAt wordAt
  refine congrArg Value.array (List.ext_getElem (by simp) fun i h1 h2 => ?_)
  simp

/-! ## 2. The source run -/

variable {B : Nat}

/-- The statement spine of the entry binds no closure. -/
theorem entryP_spine : spineLamFree (entryP B).erase = true := by
  rfl

/-- The names of the layout are distinct. -/
theorem abiP_names : (abiP B).envNames.Nodup := by
  change ["o", "s", "m", "L", "n"].Nodup
  decide

/-- **The source run of the loop** from an entry state that holds a key and a message returns the
    words `polyMac`. -/
theorem polyLoop_haxRuns (hc : polyKCICheck = true) (hB : 16 * B < 2 ^ 64) {key msg : List UInt8}
    {sa : AState} (h : PolyEntry B key msg sa) :
    haxRuns (abiP B) (modP B hc) sa (arr (polyMac key msg)) := by
  have hl := h.len
  have hw := entryP_wp (hc := hc) (env := (abiP B).canonEnv sa) (key := key) (msg := msg)
    (M := fun i => wordAt sa "%rdx" i.1) (o := fun i => wordAt sa "%rdi" i.1)
    (S := fun i => wordAt sa "%rsi" i.1) (fun p _ hp => h.msgWords p hp) hB h.len h.keyWords
    (congrArg some (array_wordsAt sa "%rdi" 5)) (congrArg some (array_wordsAt sa "%rsi" 10))
    (congrArg some (array_wordsAt sa "%rdx" (16 * B)))
    (by
      change some (Value.int ((sa.regs "%rcx").toNat : Int)) = _
      rw [h.lenReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    (by
      change some (Value.int ((sa.regs "%r8").toNat : Int)) = _
      rw [h.blocksReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨w, env', ⟨fuel, hrun⟩, ⟨hcf, rfl⟩ | ⟨-, hf⟩⟩ := hw
  · rw [haxRuns_iff_of_widths_nil rfl]
    refine ⟨(abiP B).canonEnv sa, fuel, 0, env', (abiP B).envOf_canonEnv abiP_names sa, ?_, hcf⟩
    rw [show (modP B hc).entry = entryP B from rfl, denoteSpine_eq_denote' _ _ _ entryP_spine,
      modP, table_entryLinked]
    exact hrun fuel (Nat.le_refl _)
  · exact hf.elim

/-! ## 3. The compiled bytes -/

/-- The linked functions of the module are linked kernels. -/
theorem modP_linked (hc : polyKCICheck = true) :
    ∀ l ∈ (modP B hc).linked, LinkedKernel l := by
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact polyKernel_linked hc

/-- **The check of the compiled loop**: `compileA` succeeds on the module, and the output of the
    front keeps the call of the step. -/
def polyLoopCheck (B : Nat) (hc : polyKCICheck = true) : Bool :=
  (compileA (modP B hc) (abiP B) "poly1305_varlen").isSome &&
    (haxEntry.chainNF (pairStage (modP B hc) (abiP B)).1 (pairStage (modP B hc) (abiP B)).2).any
      fun x => !x.2.callFree

/-- **The compiled block loop computes the Poly1305 of RFC 8439.** `compileA` returns a program
    and bytes on the module, and at every entry state that satisfies `(abiP B).Regions` and holds
    a key and a message of at most `16 B` bytes the bytes decode to a program that, between any
    instruction lists, halts with the five words `polyMac` at `%rdi`, of which the words `3, 4`
    are the tag `poly1305` of the key and the message, with the entry stack register, and with the
    entry memory outside the stack words and the arrays of the layout. -/
theorem polyLoop_correct (hc : polyKCICheck = true) (hl : polyLoopCheck B hc = true)
    (hB : 16 * B < 2 ^ 64) :
    ∃ P bytes, compileA (modP B hc) (abiP B) "poly1305_varlen" = some (P, bytes) ∧
      ∀ (pre post : List RInstr) (sa : AState) (key msg : List UInt8), (abiP B).Regions sa →
        PolyEntry B key msg sa →
        ∃ prog, decodeLprog bytes = some prog ∧
          ∃ sa', HaltsC aMachine (pre ++ shiftProg pre.length prog ++ post) pre.length sa sa' ∧
            (∀ i : Fin 5, read64 sa'.mem (sa.regs "%rdi" + BitVec.ofNat 64 (8 * i.1)) =
              polyMac key msg i) ∧
            (read64 sa'.mem (sa.regs "%rdi" + BitVec.ofNat 64 24)).toNat +
              2 ^ 64 * (read64 sa'.mem (sa.regs "%rdi" + BitVec.ofNat 64 32)).toNat =
                poly1305 key msg ∧
            sa'.regs "%rsp" = sa.regs "%rsp" ∧
            ∀ x, SepLogic.X86.Loc.mem x ∉ wordsLocs
                (frameWords (sa.regs "%rsp") (abiP B).frameLo (abiP B).frameHi) →
              (∀ p ∈ (abiP B).regions,
                SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
              sa'.mem x = sa.mem x := by
  obtain ⟨⟨P, bytes⟩, hcomp⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hl).1
  refine ⟨P, bytes, hcomp, fun pre post sa k msg hR hE => ?_⟩
  obtain ⟨prog, hd, sa', hh, hres, hsp, hfr⟩ := compileA_correct_at (modP B hc) (abiP B)
    "poly1305_varlen" P bytes hcomp (List.nodup_singleton _) (modP_linked hc) pre post sa hR _
    (polyLoop_haxRuns hc hB hE)
  have hw : ∀ i : Fin 5, read64 sa'.mem (sa.regs "%rdi" + BitVec.ofNat 64 (8 * i.1)) =
      polyMac k msg i := by
    intro i
    have h1 : arr (polyMac k msg) = Value.array (wordsAt sa'.mem (sa.regs "%rdi") 5) := hres
    unfold arr wordsAt at h1
    have h2 := congrArg (fun l : List Value => l[i.1]?) (Value.array.inj h1)
    simp only [List.getElem?_ofFn, i.2, dite_eq_left, List.getElem?_map, List.getElem?_range,
      Option.map_some, Option.some.injEq, Value.int.injEq, Int.natCast_inj] at h2
    exact (BitVec.eq_of_toNat_eq h2).symm
  refine ⟨prog, hd, sa', hh, hw, ?_, hsp, hfr⟩
  rw [← polyMac_tag]
  exact congrArg₂ (fun a b : BitVec 64 => a.toNat + 2 ^ 64 * b.toNat) (hw 3) (hw 4)

/-- **The compiled block loop is constant time.** Two runs of the bytes of `compileA`, between any
    instruction lists, from entry states that satisfy `(abiP B).Regions`, each holds a key and a
    message, and that agree on `%rsp`, on the three pointers and on the block count in `%r8`, have
    equal leakage traces under the regime `doitm`. The key and message words of the two states are
    arbitrary, and so are their lengths within the common block count. -/
theorem polyLoop_ct (hc : polyKCICheck = true) (hl : polyLoopCheck B hc = true)
    (hB : 16 * B < 2 ^ 64) {P : Lprog} {bytes : List (BitVec 8)}
    (hcomp : compileA (modP B hc) (abiP B) "poly1305_varlen" = some (P, bytes))
    {prog : List RInstr} (hd : decodeLprog bytes = some prog) (pre post : List RInstr)
    {s₁ s₂ e₁ e₂ : AState} {t₁ t₂ : List CT.CTLeak} {k₁ k₂ m₁ m₂ : List UInt8}
    (hR₁ : (abiP B).Regions s₁) (hR₂ : (abiP B).Regions s₂) (h₁ : PolyEntry B k₁ m₁ s₁)
    (h₂ : PolyEntry B k₂ m₂ s₂)
    (hpub : ∀ r ∈ ["%rsp", "%rdi", "%rsi", "%rdx", "%r8"], s₁.regs r = s₂.regs r)
    (hrun₁ : RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post) pre.length
      s₁ t₁ e₁)
    (hrun₂ : RunL .doitm (fun _ _ => True) (pre ++ shiftProg pre.length prog ++ post) pre.length
      s₂ t₂ e₂) : t₁ = t₂ := by
  have hag : (abiP B).PubAgree s₁ s₂ := AbiLayout.PubAgree.of_pubWords_nil rfl
    (hpub _ (by simp)) fun a ha hp => by
      simp only [abiP, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl
      · exact hpub _ (by simp)
      · exact hpub _ (by simp)
      · exact hpub _ (by simp)
      · exact Bool.noConfusion (show false = true from hp)
      · exact hpub _ (by simp)
  refine ComposeCTAt.compileA_ct_at hcomp (List.nodup_singleton _) (modP_linked hc) hd
    (fun hcf => ?_) pre post s₁ s₂ t₁ t₂ e₁ e₂ hR₁ hR₂ ⟨_, polyLoop_haxRuns hc hB h₁⟩
    ⟨_, polyLoop_haxRuns hc hB h₂⟩ hag hrun₁ hrun₂
  have hn := (Bool.and_eq_true_iff.mp hl).2
  generalize haxEntry.chainNF (pairStage (modP B hc) (abiP B)).1
    (pairStage (modP B hc) (abiP B)).2 = c at hn hcf
  cases c with
  | none => cases hn
  | some x =>
    have hn' : (!x.2.callFree) = true := hn
    rw [hcf x rfl] at hn'
    cases hn'

end CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Loop