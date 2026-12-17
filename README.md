# CatCrypt compiler

A verified compiler for cryptographic code, written in Lean 4, in the tradition of Jasmin and
CT-CompCert. Its sources are Rust, through hax, Lean, and Jasmin, through an [importer](JINC_IMPORT.md). The
[overview](OVERVIEW.md) follows one function from source to machine code.

The code was written by AI under human guidance. Its theorems are machine-checked, and its emitted
code is tested against reference implementations.

## Main theorem

For a program the compiler accepts, the emitted bytes decode to a program that computes the value
of the source on a model of x86-64
([`haxc_correct_auto`](CatCrypt/Crypto/SecureCompilation/Haxc/RegionLinkCall.lean)), and two runs
that agree on public inputs have equal leakage traces
([`haxc_ct_proved_all`](CatCrypt/Crypto/SecureCompilation/Haxc/ComposeCTStraight.lean)). Both
theorems are about the decoded bytes, so the trusted base has no assembler. The correctness
theorem holds for the code placed at any address, between arbitrary code before and after it
([`compileA_correct_at`](CatCrypt/Crypto/SecureCompilation/Haxc/RegionLinkCall.lean)).

```mermaid
flowchart LR
    R["Rust"] -->|"hax"| H["typed hax module"]
    L["Lean function"] -->|"relational compilation"| N
    H --> N["typed dialects"]
    N --> J["Jasmin dialect"]
    J -->|"register allocation, leakage check, encoder"| B["x86-64 bytes"]
```

## Compiler

The compiler takes Rust through hax or Aeneas, and Lean functions;
[PIPELINE.md](PIPELINE.md) describes each front and its theorem.

Every intermediate language is a typed SSA dialect with a Lean denotation, in the style of
lean-mlir.

The compiler is verified. Register allocation uses translation validation, as in CompCert: a
verified checker accepts or rejects the result of an untrusted allocator
([`ownedCheckMC_sound`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTVChecked.lean)).

A run has a trace of branch outcomes, memory addresses and the operands of variable-time
instructions, under a named hardware timing regime
([`ConstantTimeRel`](CatCrypt/Crypto/SecureCompilation/CT/Leakage.lean)). The compiler also satisfies
robust compilation ([`haxc_rc_proved_all`](CatCrypt/Crypto/SecureCompilation/Haxc/RCInstance.lean)).

## Kernels

The compiler compiles orchestration: control flow and calls to field operations. Kernels (bignum
loops, carry chains, symmetric primitives and NTTs) are linked code, called under a
[contract](CatCrypt/Crypto/SecureCompilation/Haxc/LinkedKernel.lean). A kernel is produced in one of
four ways; the first three come with a theorem about the kernel's own code, not a compilation of its
source. A template, as in Fiat Cryptography, is a Lean function from parameters to a program, with
one denotation theorem over all parameters and a checked certificate per instance; we extend the
method from curve fields to
[lattice transforms](CatCrypt/Crypto/SecureCompilation/VIR/NegacyclicNttTemplate.lean),
[hash functions](CatCrypt/Crypto/SecureCompilation/HashTemplate/), GHASH and extension towers
([FIAT_TEMPLATES.md](FIAT_TEMPLATES.md)).
[Relational compilation](CatCrypt/Crypto/SecureCompilation/RelationalFront.lean), in the style of
Rupicola, derives a kernel from a functional specification in Lean. Existing optimised code, such as
s2n-bignum and CryptOpt output, is taken as given and proved correct by
[ascent](ASCENT_OVERVIEW_HIGHLEVEL.md). The [Jasmin importer](JINC_IMPORT.md) reads Jasmin source
with its own front end, a parser and a partial evaluator, which are trusted as `jasminc`'s front end
is, and compiles the resulting program through this compiler's back end; a theorem about an imported
kernel is a theorem about that program, such as constant time for formosa-keccak's permutation
([`keccakF1600_constant_time`](CatCrypt/Crypto/Jasmin/KeccakJincEmit.lean)). The three ways Jasmin
meets the framework are stated in [CORRECTNESS.md](CORRECTNESS.md#jasmin-in-the-framework).

A call-free module compiled by `compileA` is itself a kernel that meets the contract
([`linkedKernel_ofRegion_of_compile`](CatCrypt/Crypto/SecureCompilation/Haxc/RegionKernelCompiled.lean)). Across a call of a
linked kernel, the memory of the caller outside the frame of the callee and the result locations
keeps its bytes ([`regionBack_linked_keep_at`](CatCrypt/Crypto/SecureCompilation/Haxc/LinkKeep.lean)), and so do the input
regions other than the result when no store and no linked call writes them
([`regionBack_linked_keep_ro`](CatCrypt/Crypto/SecureCompilation/Haxc/LinkKeepRO.lean)).

## Descent, ascent and transfer

Correctness proofs use [three techniques](CORRECTNESS.md), which compose.

[Descent](CORRECTNESS.md#descent-the-verified-compiler) compiles a source to bytes and proves each
pass correct.

[Ascent](ASCENT_OVERVIEW_HIGHLEVEL.md) proves that given code computes a Lean function, by verified
decompilation in the line of Myreen's decompilation into logic and AutoCorres. Its results include
s2n-bignum's Montgomery multiplication
([`s2nMontmulP384_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/Demos/S2nMontmulP384Addr.lean))
and CryptOpt's Curve25519 multiplication
([`carryMul_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/CryptOptAddr.lean)). The same
technique applies to Rust extracted by hax
([`hax_ascend`](HaxAscent/Ascent/Coverage.lean)) and by Aeneas.

[Transfer](CORRECTNESS.md#transfer-parametricity-across-representations) proves a fact across a
change of representation, by parametricity.

The techniques compose as refinement squares. Compilation of a module with linked kernels is a
square ([`compileLinked_sq`](CatCrypt/Crypto/SecureCompilation/Haxc/CompileSquaresLinked.lean)), and a correspondence proved
against the table of a module's dependencies carries over to linked kernels that return the
values of that table, so the correctness of the compiled bytes is the pasting of the two squares
([`leanFront_correct_deps`](CatCrypt/Crypto/SecureCompilation/Haxc/LeanFrontDepsWeld.lean)).

## Quantum circuits

The compiler has an optimizer for quantum circuits whose every level preserves the channel of a
circuit ([`fullOptimize_unitaryCorrect`](CatCrypt/Quantum/Optimization/UnitarySoundCapstone.lean))
and refines it in the sense of [refinement-wp](https://github.com/spitters/refinement-wp)
([`fullOptimize_passRefines`](CatCrypt/Quantum/Optimization/PassRefinesWP.lean)). The
[quantum README](CatCrypt/Quantum/README.md) states the results on the ZX-calculus, the Hoare logic
of programs with measurement-guarded loops, stabilizer circuits and error-correcting codes. The
circuit compiler `catq-compile` ([QRUNCH.md](QRUNCH.md)) optimizes OpenQASM 2 circuits and has a
Qrisp-like layer in Lean.

## Applications

- [lean4lean](https://github.com/spitters/lean4lean) is a Lean kernel with verified limb arithmetic
  for natural numbers.
- [Verified native evaluation](https://github.com/spitters/catcrypt-verified-eval) is a Lean
  package whose tactic `verified_decide`, in place of `native_decide`, proves a closed decidable
  proposition from one run of this compiler's x86 machine model (`runBlockA`). A verified
  compiler for a fragment of Lean emits the bytes, and the decoder of `roundtrip_block6` reads
  them back, so Lean's code generator never runs the decision procedure.
- [Lean with verified mpn](https://github.com/spitters/lean4/tree/catcrypt-mpn-4.36.0) is Lean
  v4.36.0 whose non-GMP runtime runs bignum addition, subtraction, comparison, multiplication,
  bitwise operations and shifts on kernels emitted by this compiler.

## Example

```rust
pub fn incr_array(mut x: &mut [u32; 2]) { x[0] += 1 }
```

This function from the Aeneas test suite compiles to 120 bytes through the Aeneas front, with
[correctness and constant-time theorems](CatCrypt/Crypto/SecureCompilation/AeneasFront/Demo/Compiled.lean)
for a secret array, laid out with one 64-bit word per element.

## Trusted base

The trusted base is the Lean kernel; the x86-64 model and decoder, transcribed from Jasmin's
semantics and the Sail model; the semantics of the source reading in hax-lean; the hax extractor; and
the contract of each linked kernel.

The trusted base of a theorem proved by `native_decide` also contains Lean's compiler and runtime:
the theorem depends on an axiom, added by the tactic, that records the result of a compiled
evaluation. That evaluation runs the `implemented_by` replacements of definitions, which carry no
proof of equality with the definitions they replace, such as the pointer-equality tests of the
compiled [fusion check](CatCrypt/Crypto/SecureCompilation/VIR/JasminLsemFuseMulHiFast.lean).
Theorems of this kind include the compile checks of [`LeanFrontFields`](CatCrypt/Crypto/SecureCompilation/Haxc/LeanFrontFields.lean),
[`FieldDomAssemble`](CatCrypt/Crypto/SecureCompilation/Haxc/FieldDomAssemble.lean) and
[`LeanFrontMixed`](CatCrypt/Crypto/SecureCompilation/Haxc/LeanFrontMixed.lean), which evaluate `compileA`, and the closed
checks of the linked kernels [`Sha256Linked`](CatCrypt/Crypto/SecureCompilation/HashTemplate/Sha256Linked.lean),
[`ChaChaLinked`](CatCrypt/Crypto/SecureCompilation/HashTemplate/ChaChaLinked.lean),
[`Gf128Linked`](CatCrypt/Crypto/SecureCompilation/HashTemplate/Gf128Linked.lean) and
[`Blake2sLinked`](CatCrypt/Crypto/SecureCompilation/HashTemplate/Blake2sLinked.lean).

A theorem proved by `bv_decide` depends in the same way on axioms that record the result of a
compiled check of the solver's certificate; the end-to-end theorem `com_arm_e2e` is of this kind.

## Further reading

- [OVERVIEW.md](OVERVIEW.md): a worked example and related work.
- [HEADLINES.md](HEADLINES.md): each theorem with its hypotheses.
- [PIPELINE.md](PIPELINE.md): the stages, each with its check and theorem.
- [BENCHMARKS.md](BENCHMARKS.md): timings against production implementations and `jasminc`.
- [NAVIGATION.md](NAVIGATION.md): where each subsystem lives.
