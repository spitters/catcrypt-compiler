/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Universal
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256Linked
public meta import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Universal
public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256Linked

/-!
# The universal correctness theorem at a module with a linked SHA-256 kernel

The hypotheses of `r3FA_compileA` are jointly satisfiable at a module that calls a linked
kernel. The entry takes an array `o` of 8 words and an array `s` of 24 words, fills `o` with
the first 8 words of `s` in a loop, and then replaces `o` by `sha256_compress(o, s)`, the
linked function `Sha256Linked.sha256Kernel`. The module has no function besides the entry.

## Main definitions

* `sha256Entry`, `sha256EntryAbi`: the extraction of the entry and its layout.
* `sha256Module`: the module of the entry with the linked SHA-256 kernel.
* `sha256ModuleLit`: the same module with the kernel at its literal code, at which `compileA`
  is evaluated.

## Main results

* `sha256Module_eq_lit`: `sha256Module` is `sha256ModuleLit`.
* `sha256Module_compiles`: `compileA` succeeds on the module.
* `sha256Module_r3Concl`: `compileA` returns a program and bytes for which `R3Concl` holds.
* `sha256Module_correct_at`: `compileA_correct_at` at the module, at any position of the decoded
  program in a larger one.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.R3ULinkedInstance

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256Linked
  (sha256Kernel sha256KernelLit sha256Kernel_eq_lit sha256Kernel_linked)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog RInstr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (HaltsC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesLink (shiftProg)
open CatCrypt.Crypto.SecureCompilation.SepLogic.X86 (wordsLocs frameWords regionWords)
open CatCrypt.Crypto.Hax (HaxModule)
open _root_.Hax (TExpr ImpType)

/-- The type of an array of 8 words. -/
abbrev arr8 : ImpType := .array (.uint .w64) 8

/-- The type of an array of 24 words. -/
abbrev arr24 : ImpType := .array (.uint .w64) 24

/-- The type of the array indices. -/
abbrev usz : ImpType := .uint .wsize

/-- The entry: `for i in 0..8 { o[i] = s[i] }; o = sha256_compress(o, s); o`. -/
def sha256Entry : TExpr :=
  .mk (.letBind "o" (.mk (.var "o") arr8)
    (.mk (.letBind "s" (.mk (.var "s") arr24)
      (.mk (.seq
        (.mk (.forFold "i" (.mk (.lit (.int 0)) usz) (.mk (.lit (.int 8)) usz)
          (.mk (.seq
            (.mk (.seq
              (.mk (.letBind "o"
                (.mk (.app "array_update" [.mk (.var "o") arr8, .mk (.var "i") usz,
                  .mk (.app "index" [.mk (.var "s") arr24, .mk (.var "i") usz]) (.uint .w64)])
                  arr8)
                (.mk (.var "o") arr8)) arr8)
              (.mk .unitVal .unit)) .unit)
            (.mk .unitVal .unit)) .unit)) .unit)
        (.mk (.seq
          (.mk (.seq
            (.mk (.letBind "o"
              (.mk (.app "sha256_compress" [.mk (.var "o") arr8, .mk (.var "s") arr24]) arr8)
              (.mk (.var "o") arr8)) arr8)
            (.mk .unitVal .unit)) arr8)
          (.mk (.var "o") arr8)) .unit)) .unit)) .unit)) .unit

/-- The layout of the entry: `o` (8 words) at `%rdi`, `s` (24 words) at `%rsi`, the result the
    8 words at `%rdi`. -/
def sha256EntryAbi : AbiLayout :=
  AbiLayout.mk [⟨"o", "%rdi", .words 8⟩, ⟨"s", "%rsi", .words 24⟩] [] (.words "%rdi" 8) []
    (-16384) (-8) [] []

/-- The module of `sha256Entry` with the linked SHA-256 compression kernel. -/
def sha256Module : HaxModule := ⟨sha256Entry, [], 0, [sha256Kernel]⟩

/-- The module of `sha256Entry` with the linked SHA-256 compression kernel at its literal
    code. -/
def sha256ModuleLit : HaxModule := ⟨sha256Entry, [], 0, [sha256KernelLit]⟩

/-- The module with the linked kernel is the module with the kernel at its literal code. -/
theorem sha256Module_eq_lit : sha256Module = sha256ModuleLit := by
  rw [sha256Module, sha256Kernel_eq_lit, sha256ModuleLit]

set_option linter.style.native false in
/-- `compileA` succeeds on `sha256Module`. -/
theorem sha256Module_compiles :
    (compileA sha256Module sha256EntryAbi "sha256_entry").isSome = true := by
  rw [sha256Module_eq_lit]
  native_decide

/-- **The universal correctness theorem at a module with a linked kernel**: `compileA` returns a
    program `P` and bytes `bytes` on `sha256Module`, and `R3Concl` holds of the bytes. -/
theorem sha256Module_r3Concl :
    ∃ P bytes, compileA sha256Module sha256EntryAbi "sha256_entry" = some (P, bytes) ∧
      R3UNarrow.R3Concl sha256Module sha256EntryAbi bytes := by
  obtain ⟨⟨P, bytes⟩, hc⟩ := Option.isSome_iff_exists.mp sha256Module_compiles
  refine ⟨P, bytes, hc, NFCallTreeR3Universal.r3FA_compileA hc (List.nodup_singleton _) ?_ rfl⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact sha256Kernel_linked

/-- **The correctness theorem at any position, at a module with a linked kernel**: `compileA`
    returns a program `P` and bytes `bytes` on `sha256Module`, and the bytes decode to a program
    that, between any instruction lists `pre` and `post` and from every entry state that satisfies
    `sha256EntryAbi.Regions` and has a source run to `v`, halts in a state from which the layout
    reads back `v`, with the entry stack register and the entry memory outside the frame and the
    two regions. It is `compileA_correct_at` at `sha256Module`. -/
theorem sha256Module_correct_at :
    ∃ P bytes, compileA sha256Module sha256EntryAbi "sha256_entry" = some (P, bytes) ∧
      ∀ (pre post : List RInstr) (sa : AState), sha256EntryAbi.Regions sa →
        ∀ v : _root_.Hax.Value, haxRuns sha256EntryAbi sha256Module sa v →
          ∃ prog, decodeLprog bytes = some prog ∧
            ∃ sa', HaltsC aMachine (pre ++ shiftProg pre.length prog ++ post) pre.length sa sa'
              ∧ sha256EntryAbi.ResultOf sa sa' v ∧ sa'.regs "%rsp" = sa.regs "%rsp"
              ∧ ∀ x, SepLogic.X86.Loc.mem x ∉ wordsLocs
                  (frameWords (sa.regs "%rsp") sha256EntryAbi.frameLo sha256EntryAbi.frameHi) →
                (∀ p ∈ sha256EntryAbi.regions,
                  SepLogic.X86.Loc.mem x ∉ wordsLocs (regionWords (sa.regs p.1) p.2)) →
                sa'.mem x = sa.mem x := by
  obtain ⟨⟨P, bytes⟩, hc⟩ := Option.isSome_iff_exists.mp sha256Module_compiles
  refine ⟨P, bytes, hc, fun pre post sa hsep v hrun =>
    compileA_correct_at sha256Module sha256EntryAbi "sha256_entry" P bytes hc
      (List.nodup_singleton _) ?_ pre post sa hsep v hrun⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact sha256Kernel_linked

end CatCrypt.Crypto.SecureCompilation.Haxc.R3ULinkedInstance
