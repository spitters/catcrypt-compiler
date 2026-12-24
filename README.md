# CatCrypt compiler

A verified compiler for cryptographic code, written in Lean 4, in the tradition of Jasmin and
CT-CompCert. It takes as input a subset of Rust (through hax), Lean, or Jasmin, through an [importer](JINC_IMPORT.md). The
[overview](OVERVIEW.md) follows one function from source to machine code.

The code was written by AI under human guidance. Its theorems are machine-checked, and its emitted
code is extensively tested and benchmarked against reference implementations.
All the code is verified. We have applied extra AI-review on the correctness of the specs, 
and many of these specs are connected to security proofs of protocols in [CatCrypt](https://github.com/spitters/catcrypt-core/).

## Main theorem

For a program the compiler accepts, the emitted bytes decode to a program that computes the value
of the source on a model of x86-64
([`haxc_correct_auto`](CatCrypt/Crypto/SecureCompilation/Haxc/RegionLinkCall.lean)). If the translated
source is constant time and terminates, two runs of the bytes that agree on public inputs have equal
leakage traces
([`haxc_ct_proved_all`](CatCrypt/Crypto/SecureCompilation/Haxc/ComposeCTStraight.lean)).
The assembler is also verified. The correctness and constant-time
theorems hold for the code placed at any address, between arbitrary code before and after it
([`compileA_correct_at`](CatCrypt/Crypto/SecureCompilation/Haxc/RegionLinkCall.lean),
[`compileA_ct_at`](CatCrypt/Crypto/SecureCompilation/Haxc/ComposeCTAt.lean)).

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
([`ConstantTimeRel`](CatCrypt/Crypto/SecureCompilation/CT/Leakage.lean)). For sources that pass the
constant-time check and terminate, the compiler also satisfies robust compilation
([`haxc_rc_proved_all`](CatCrypt/Crypto/SecureCompilation/Haxc/RCInstance.lean)).

## Kernels

The compiler compiles orchestration: control flow and calls to field operations. Kernels (bignum
loops, carry chains, symmetric primitives and NTTs) are linked code, called under a
[contract](CatCrypt/Crypto/SecureCompilation/Haxc/LinkedKernel.lean). A kernel is produced in one of
five ways; the first four come with a theorem about the kernel's own code. A template, as in Fiat Cryptography, is a Lean function from parameters to a program, with
one denotation theorem over all parameters and a checked certificate per instance; we extend the
method from curve fields to
[lattice transforms](CatCrypt/Crypto/SecureCompilation/VIR/NegacyclicNttTemplate.lean),
[hash functions](CatCrypt/Crypto/SecureCompilation/HashTemplate/), GHASH and extension towers
([FIAT_TEMPLATES.md](FIAT_TEMPLATES.md)).
[Relational compilation](CatCrypt/Crypto/SecureCompilation/RelationalFront.lean), in the style of
Rupicola, derives a kernel from a functional specification in Lean. A word program written in Lean,
such as a [multi-precision loop](CatCrypt/Crypto/SecureCompilation/X86Backend/MPN.md) whose length is an
argument, descends to machine code through the verified lowering. Existing optimised code, such as
s2n-bignum and CryptOpt output, is taken as given and proved correct by
[ascent](ASCENT_OVERVIEW_HIGHLEVEL.md). The [Jasmin importer](JINC_IMPORT.md) reads Jasmin source
with its own front end, a parser and a partial evaluator, which are trusted as `jasminc`'s front end
is, and compiles the resulting program through this compiler's back end; a theorem about an imported
kernel is a theorem about that program, such as constant time for formosa-keccak's permutation
([`keccakF1600_constant_time`](CatCrypt/Crypto/Jasmin/KeccakJincEmit.lean)). The three ways Jasmin
meets the framework are stated in [CORRECTNESS.md](CORRECTNESS.md#jasmin-in-the-framework).

The contract, the checks at a call of a linked kernel and the theorems on the memory and
registers a call keeps are stated in the [Haxc README](CatCrypt/Crypto/SecureCompilation/Haxc/README.md).
The [hash templates](CatCrypt/Crypto/SecureCompilation/HashTemplate/README.md) and the
[X25519 ladder template](CatCrypt/Crypto/SecureCompilation/CurveTemplate/README.md) have their own documents.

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

The techniques compose as squares of relations; the squares at linked kernels are in the
[Haxc README](CatCrypt/Crypto/SecureCompilation/Haxc/README.md#composition).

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

The trusted base is the Lean kernel; the x86-64 model and decoder (transcribed from Jasmin's
semantics and the Sail model); the semantics of the source reading in hax-lean; the hax extractor; and
the contract of each linked kernel.

## Performance

Kernels from parametric templates are competitive with other parametric and portable implementations. Our field arithmetic
takes about a fifth of the time of Fiat Cryptography compiled with CompCert, the comparable method whose proof reaches the
assembly. Our hash functions and lattice transforms take 0.6 to 2.8 times the time of portable C and Rust.

Code tuned for one processor is faster. Our field multiplication and squaring take about 1.6 times as long as CryptOpt's
code, which a randomized search finds, and our prime-field arithmetic takes 1.5 to 3.2 times as long as the hand-written
assembly of blst and OpenSSL. A program can link such code as a kernel once [ascent](ASCENT_OVERVIEW_HIGHLEVEL.md) proves it
correct; s2n-bignum's P-384 Montgomery multiplication and CryptOpt's Curve25519 multiplication are proved in this way. The
comparisons are in [BENCHMARKS.md](BENCHMARKS.md).

## Further reading

- [OVERVIEW.md](OVERVIEW.md): a worked example and related work.
- [HEADLINES.md](HEADLINES.md): each theorem with its hypotheses.
- [PIPELINE.md](PIPELINE.md): the stages, each with its check and theorem.
- [BENCHMARKS.md](BENCHMARKS.md): timings against verified and unverified implementations.
- [NAVIGATION.md](NAVIGATION.md): where each subsystem lives.
- [Quantum README](CatCrypt/Quantum/README.md): the optimizer and compiler for quantum circuits.
