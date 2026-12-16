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
theorems are about the decoded bytes, so the trusted base has no assembler.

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

## Quantum circuits

The compiler has an optimizer for quantum circuits. Every level of the optimizer, and every list
of its passes, preserves the channel of a circuit
([`fullOptimize_unitaryCorrect`](CatCrypt/Quantum/Optimization/UnitarySoundCapstone.lean),
[`runNamed_unitaryCorrect`](CatCrypt/Quantum/Optimization/PassPipeline.lean)). Through the
[weakest precondition of channels](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Refinement/RRelWRPQuantum.lean)
in CatCrypt-core, each circuit and its optimized circuit refine each other in the sense of
[refinement-wp](https://github.com/spitters/refinement-wp), on arbitrary nonnegative observations
of states ([`fullOptimize_passRefines`](CatCrypt/Quantum/Optimization/PassRefinesWP.lean),
[`runNamed_passRefines`](CatCrypt/Quantum/Optimization/PassRefinesWP.lean)). A pass refines
exactly when it preserves channels
([`passRefines_iff`](CatCrypt/Quantum/Optimization/PassRefinesWP.lean)), and composition of passes
is pasting of refinements
([`runPasses_passRefines`](CatCrypt/Quantum/Optimization/PassRefinesWP.lean)).

The ZX-calculus is used both to reason about and to optimize circuits. The translation of a circuit
to a ZX diagram denotes its matrix up to a nonzero scalar, so circuits on `m + 3` wires whose diagrams
are ZX-equivalent have the same channel
([`unitaryDenote_eq_of_circuitToZX_equiv`](CatCrypt/Quantum/Optimization/ZXBridge.lean)). On graph-like
diagrams, with a denotation that depends on every edge and phase
([`graphDenote`](CatCrypt/Quantum/ZXGraphDenote.lean)), local complementation at a vertex of phase π/2
and pivoting preserve the denotation up to a nonzero scalar, under the stated conditions on phases and
neighbours
([`localComplementLC_preserves_clifford`](CatCrypt/Quantum/ZXGraphDenote.lean),
[`pivotLC_preserves`](CatCrypt/Quantum/ZXGraphDenote.lean)). The circuit extractor is sound: the graph
denotes a nonzero multiple of the matrix of the circuit it extracts
([`extractFrontier_sound`](CatCrypt/Quantum/ZXExtractSound.lean)), and circuits whose reduced graphs
agree have the same channel
([`unitaryDenote_eq_of_zxEquivCheckReduced`](CatCrypt/Quantum/ZXEquivCheck.lean)). The ZX pass of the
optimizer preserves channels and does not increase the T-count
([`zxPass_unitaryCorrect`](CatCrypt/Quantum/Optimization/ZXGraphPass.lean),
[`tCount_zxPass_le`](CatCrypt/Quantum/ZXTCountPass.lean)).

Quantum programs with measurement-guarded loops have a Hoare logic over effects: a total-correctness
triple is the Löwner inequality against the weakest precondition of the instrument
([`qTotal_iff_le_wpQComp`](CatCrypt/Quantum/QHLTotal.lean)), a loop has a partial-correctness rule from an
invariant ([`qwhile_partial`](CatCrypt/Quantum/Loop/While.lean)) and a total-correctness rule from a ranking
function ([`qwhile_total_of_isRanking`](CatCrypt/Quantum/Loop/Total.lean)), and a loop terminates exactly when it
has a ranking function ([`qwhileTerminates_iff_exists_isRanking`](CatCrypt/Quantum/Loop/Ranking.lean)). The
language of QPL programs with such loops embeds the loop-free language with its denotation
([`denote_toQPLW`](CatCrypt/Quantum/QPLLoop.lean)). Dynamic circuits, with measurements, classically controlled
gates and loops on a classical bit, have a weakest precondition that agrees with that of their denotation
([`wp_eq_wpQComp_denoteCP`](CatCrypt/Quantum/DynCircuitWP.lean)), an unfolding of the loop
([`wp_whileBit_unfold`](CatCrypt/Quantum/DynCircuitWP.lean)), a loop rule from an invariant
([`le_wlp_whileBit`](CatCrypt/Quantum/DynCircuitWP.lean)) and a frame rule
([`wp_lift`](CatCrypt/Quantum/DynCircuitWP.lean)); a QPL program with loops translates to a dynamic circuit
with the same denotation ([`denoteCP_ofQPLW`](CatCrypt/Quantum/QPLWToDyn.lean)).

The path-wise weakest precondition of QPL programs in the
[Iris bridge of CatCrypt-core](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/Bridges/IrisBridge/README.md)
extends to programs with measurement-guarded loops. The loop rule takes an invariant, a program with
a loop satisfies it on every terminating run ([`qwpW_whileMeas`](CatCrypt/Crypto/Bridges/IrisBridge/QuantumPathWPLoop.lean)),
and with projector invariants it gives the partial-correctness conclusion of the loop rule of the
Hoare logic above ([`qPartial_whileMeas_of_qwpW`](CatCrypt/Crypto/Bridges/IrisBridge/QuantumPathWPLoop.lean)).
For a program without `fail`, a separation-logic triple on projectors gives the total-correctness
triple ([`qTotal_denote_of_qslTriple`](CatCrypt/Crypto/Bridges/IrisBridge/QuantumPathWPTotal.lean)), and for
every program it gives the upper-bound triple at the orthosupplements
([`qHoare_orthosupp_denote_of_qslTriple`](CatCrypt/Crypto/Bridges/IrisBridge/QuantumPathWPTotal.lean)). A
measurement-free program is refined, in the separating refinement of the bridge, by its circuit and by its
optimized circuit under any frame ([`swrp_fullOptimize_frame`](CatCrypt/Quantum/QuantumSWRP.lean)), so a
separation-logic triple of the program holds of the optimized circuit
([`qslTriple_fullOptimize`](CatCrypt/Quantum/QuantumSWRP.lean)).

Stabilizer circuits are simulated on a tableau: the tableau of a Clifford circuit on `|0…0⟩` denotes its state
([`Tableau.state_applyGate`](CatCrypt/Quantum/StabilizerTableau.lean)), a gate costs at most `36 n` entry updates
([`applyGateM_cost_le`](CatCrypt/Quantum/StabilizerTableau.lean)), and the branch of a measurement at outcome `b`
is the weighted sum of the states of the runs with outcome `b`
([`Tableau.measQubitPM_branch_state`](CatCrypt/Quantum/StabilizerMeasure.lean)). The outcome probability of a
Clifford circuit on a qubit is `0`, `1/2` or `1`, and `1/2` exactly when the measured Pauli string has an `X` part
([`prob0_eq`](CatCrypt/Quantum/GottesmanKnillMeasure.lean)). Pauli polynomials have a sound decision procedure for
equations between operators, with the conjugation of Clifford gates computed on Pauli strings
([`PauliPoly.mat_eq_of_isZero`](CatCrypt/Quantum/PauliPoly.lean),
[`conj_cliff`](CatCrypt/Quantum/PauliPoly.lean)). A CSS code has a Hermitian projector onto its code space fixed
by its stabilizers ([`CSSCode.codeProj_mul_self`](CatCrypt/Quantum/CSSCode.lean)), and a correctable set of Pauli
errors satisfies the Knill–Laflamme condition and has a recovery channel
([`CSSCode.knillLaflamme_of_correctable`](CatCrypt/Quantum/CSSCodeKL.lean),
[`CSSCode.isCorrectableBy_of_correctable`](CatCrypt/Quantum/CSSCodeKL.lean)). A two-level unitary on two basis
states that differ in one bit is a product of `X` gates and one gate controlled on the other qubits
([`twoLevel_flip_isMCtrlProd`](CatCrypt/Quantum/TwoLevelGates.lean)). Amplitude amplification with `k`
iterations succeeds with probability `sin²((2k + 1) θ)`
([`wpQPL_aaSearch_apply_z0`](CatCrypt/Quantum/Programs/AmplitudeAmplification.lean)), and the weakest precondition of
QPL programs has rules for gate lists, sequencing and register measurement
([`wpQPL_applyGates_val`](CatCrypt/Quantum/QPLWPRules.lean), [`wpQPL_bind`](CatCrypt/Quantum/QPLWPRules.lean),
[`wpQPL_measReg_val`](CatCrypt/Quantum/QPLWPRules.lean)).

[The circuit compiler](QRUNCH.md) `catq-compile` optimizes OpenQASM 2 circuits, each stage with a
bound or an equality on the matrix of its output. A [Python adapter](bridge/README.md) sends the
circuits of [Qrisp](https://github.com/eclipse-qrisp/Qrisp) programs through it, and a
[Qrisp-like layer](QRUNCH.md#programs-in-the-qrisp-like-layer) in Lean provides Qrisp's control on
registers and [uncomputation](https://arxiv.org/abs/2307.11417) as a typed
[language](CatCrypt/Quantum/QrispLang.lean) whose elaboration to gates is proved sound
([`elab_sound`](CatCrypt/Quantum/QrispLang.lean)), with these [example programs](CatCrypt/Quantum/Programs/QrispPrograms.lean).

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

```bash
lake exe cache get
lake build CatCrypt.Crypto.SecureCompilation.AeneasFront.Demo.Compiled
lake exe linked-kernel-emit --only aeneas_incr_array
```

[BUILDING.md](BUILDING.md) has every build and check command.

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
[`Blake2sLinked`](CatCrypt/Crypto/SecureCompilation/HashTemplate/Blake2sLinked.lean). They also include
the S-box circuit checks of [`AesBitslice`](CatCrypt/Crypto/SecureCompilation/HashTemplate/AesBitslice.lean)
and [`AesInvBitslice`](CatCrypt/Crypto/SecureCompilation/HashTemplate/AesInvBitslice.lean), and the
compile check of the SHA-256 module in
[`R3ULinkedInstance`](CatCrypt/Crypto/SecureCompilation/Haxc/R3ULinkedInstance.lean).

## Further reading

- [OVERVIEW.md](OVERVIEW.md): a worked example and related work.
- [HEADLINES.md](HEADLINES.md): each theorem with its hypotheses.
- [PIPELINE.md](PIPELINE.md): the stages, each with its check and theorem.
- [BENCHMARKS.md](BENCHMARKS.md): timings against production implementations and `jasminc`.
- [NAVIGATION.md](NAVIGATION.md): where each subsystem lives.