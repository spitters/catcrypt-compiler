# The Qrunch circuit compiler

`catq-compile` optimizes quantum circuits for Kvantify's Qrunch platform. It reads an
OpenQASM 2 file, optimizes and resynthesizes the circuit in Lean over exact angles, and writes
an OpenQASM 2 file over the Qrunch basis {rx, ry, rz, cx, p} together with the global phase that
relates the two. Each stage has a Lean theorem about the matrix of the circuit it returns.

## The main theorem

The resynthesis level returns gates whose matrix is within a computed bound ε of the unitary of
the input circuit, up to a computed global phase, in the operator norm
([`norm_listMatrix_resynth_sub_le`](CatCrypt/Quantum/Optimization/ResynthLevel.lean)), and has
at most as many CNOTs as its input
([`cnotCount_resynth_out_le`](CatCrypt/Quantum/Optimization/ResynthLevel.lean)). The bound
holds for every input, whatever the floating-point fits return.

## The pipeline

```
OpenQASM 2 ─read─▶ qelib1 statements ─cancel blocks─▶ ─elide swaps─▶ ─snap angles─▶
  ─lower─▶ gates over exact angles ─fold phases─▶ ─Level 2─▶ ─KAK on two-qubit blocks─▶
  ─ZYZ/XYX on one-qubit runs─▶ ─Qrunch basis─▶ ─fuse─▶ ─commute back across cx─▶
  ─Clifford frame─▶ ─shorten one-qubit runs─▶ ─fuse─▶ OpenQASM 2, phase and permutation
```

A `cx`, `cz`, `cp`, `ccx` or `ccz` statement moves forward over the statements it commutes with,
at most 128 of them, until it meets an equal statement. The two are deleted, and two `cp` on the
same qubits merge by adding their angles; a Toffoli commutes with diagonal statements on its
controls and with X-type statements on its target. The pass keeps the matrix exactly
([`qelibListMatrix_blockCancelQ`](CatCrypt/Quantum/QrunchBlock.lean)), raises neither the statement
count, the CX count nor the T-cost
([`length_blockCancelQ_le`](CatCrypt/Quantum/QrunchBlock.lean),
[`cxCount_blockCancelQ_le`](CatCrypt/Quantum/QrunchBlock.lean),
[`tCost_blockCancelQ_le`](CatCrypt/Quantum/QrunchBlock.lean)) and adds no qubit pair
([`cxPairs_blockCancelQ_subset`](CatCrypt/Quantum/QrunchBlock.lean)).
Swap statements are removed and the statements after them relabelled; the permutation is
returned with the phase ([`qelibListMatrix_elideQ`](CatCrypt/Quantum/SwapElide.lean)). An angle
within 10⁻¹² of a multiple of π/1024 read from a decimal is replaced by that multiple, and the
distance moved enters the bound
([`norm_qelibListMatrix_snapQ_sub_le`](CatCrypt/Quantum/AngleSnap.lean)). At levels `2` and `2r`
the level runs on the phase-folded circuit: a diagonal rotation is carried backwards as the phase
of a parity through CNOTs, rotations and gates on other wires, and added to the earlier rotation of
the same parity. The fold keeps the unitary, so a stage keeps its bound behind it
([`stageBound_foldStage`](CatCrypt/Quantum/QrunchPhaseFold.lean)), and it keeps the gates that are
not diagonal rotations, in order, hence the CNOT count
([`filter_notRot_phasePolyQPass`](CatCrypt/Quantum/QrunchPhaseFold.lean),
[`cnotCount_phasePolyQPass`](CatCrypt/Quantum/QrunchPhaseFold.lean)). The statements after
the last pass are the input of the next round. Rounds repeat while the CX count, or at equal CX
count the statement count, falls, at most eight times (`--rounds k`); the bounds of the rounds
add up, and so do their exact phases
([`norm_runRounds_sub_le`](CatCrypt/Quantum/QrunchRound.lean)), and the whole run satisfies
`M_in ≈ P_π · e^{i·phase} M_out` within the snapping bound plus the bounds of the rounds
([`norm_compileQGates_sub_le`](CatCrypt/Quantum/QrunchRound.lean)), also behind the block pass
([`norm_compileQGates_blockCancelQ_sub_le`](CatCrypt/Quantum/QrunchBlock.lean)). The bridge applies π by
relabelling later operations and the qubits final measurements read, and appends a swap
network where neither absorbs it.

## Main ideas

Every angle is a + bπ with rational a and b. The rewriting passes therefore add and compare
angles exactly, and their theorems are equalities of matrices.

The KAK and ZYZ angles come from floating-point fits, which the compiler does not trust. With
`--check` a checker on complex ball arithmetic bounds the distance between each block and its
replacement, and the bound of the level is the sum of the checked bounds; a fit within 10⁻¹² of
a multiple of π/4 is taken as that exact angle.

The output passes keep a pending rotation per qubit. Rotations about one axis merge; a rotation
that commutes with a cx passes through it in either direction; rotations by multiples of π/2
collect into a one-qubit Clifford frame, computed exactly over ℤ[e^{iπ/4}], through which the
other rotations are conjugated.

## What is proved

- Each qelib1 statement is lowered to gates whose matrix is its qelib1 matrix times an exact
  phase ([`listMatrix_lowerQ`](CatCrypt/Quantum/Qelib.lean)), and the reader on bytes returns
  what the reader on characters returns, for ASCII sources
  ([`importQB_eq`](CatCrypt/Quantum/OpenQASMBytes.lean)). Statements end at `;`; every statement
  kind reads back from its printed text, a printed list with any whitespace between statements
  reads back as the list, and text after a statement's operands is refused
  ([`parseQ_toQASM`](CatCrypt/Quantum/QrunchExport.lean),
  [`importQ_printAll`](CatCrypt/Quantum/QrunchExport.lean),
  [`parseQ_trailing`](CatCrypt/Quantum/QrunchExport.lean)).
- Every pass of Level 2 preserves the matrix of the circuit exactly, not only its channel
  ([`runNamed_level2_matrixCorrect`](CatCrypt/Quantum/Optimization/MatrixSound.lean)).
- Replacing two-qubit blocks by KAK templates never increases the CNOT count
  ([`cnotCount_kakEmit_le`](CatCrypt/Quantum/Synthesis/KAKPassSmall.lean)), and behind the
  checker it moves the matrix by at most the sum of the checked bounds, up to the sum of the
  checked phases ([`listMatrix_kakEmit_checkedFit`](CatCrypt/Quantum/Synthesis/ApproxEmit.lean)).
- Replacing one-qubit runs by ZYZ or XYX forms keeps the CNOT count
  ([`cnotCount_zyzEmit`](CatCrypt/Quantum/Synthesis/ZYZPass.lean)) and satisfies the same bound
  behind the checker
  ([`listMatrix_zyzEmit_checkedZFit`](CatCrypt/Quantum/Synthesis/ApproxEmit.lean)).
- Every one-qubit unitary is within `ε` of a global phase times a word over `H`, `T`, `T†` of
  length polylogarithmic in `1/ε`, by the Solovay–Kitaev theorem for `SU(2)`
  ([`exists_htWord_approx`](CatCrypt/Quantum/Synthesis/SolovayKitaev.lean)). The pass that
  replaces one-qubit gates by such words takes the words from an untrusted generator
  ([`SKFloat`](CatCrypt/Quantum/Synthesis/SKFloat.lean) proposes them in floating point) and
  keeps a proposal only when the ball checker certifies it; its correctness theorem has no
  hypothesis on the generator
  ([`listMatrix_skReplaceChecked`](CatCrypt/Quantum/Synthesis/SKReplaceChecked.lean)), and the
  errors of the replaced gates add
  ([`norm_listMatrix_flatMap_sub_le_sum`](CatCrypt/Quantum/Synthesis/SynthesisError.lean)).
  `lake exe catq-sk-measure` measures the generator and the checker on one row
  ([`SKMeasure`](CatCrypt/Quantum/Benchmark/SKMeasure.lean)).
- The number the checker returns bounds the operator norm of the difference between a block and
  its replacement ([`norm_sub_le_checkPair`](CatCrypt/Quantum/Synthesis/GateBall.lean)).
- The translation into the Qrunch basis has the matrix of its input times an exact phase
  ([`qelibListMatrix_toQelib`](CatCrypt/Quantum/QrunchBasis.lean)).
- Fusion, backward commutation and the Clifford frame each keep the matrix exactly, up to the
  phase they return, keep the CX count and do not lengthen the program
  ([`qelibListMatrix_fuseQ`](CatCrypt/Quantum/QrunchFuse.lean),
  [`qelibListMatrix_commuteQ`](CatCrypt/Quantum/QrunchCommute.lean),
  [`qelibListMatrix_pauliQ`](CatCrypt/Quantum/QrunchFuse.lean),
  [`cxCount_pauliQ`](CatCrypt/Quantum/QrunchFuse.lean),
  [`length_pauliQ_le`](CatCrypt/Quantum/QrunchFuse.lean)).
- A gate list of our own programs is exported as OpenQASM 2 text, and reading that text back
  gives statements whose matrix is the gate list's matrix times an exact phase
  ([`listMatrix_importGates_exportQASM`](CatCrypt/Quantum/QrunchExport.lean)); `lake exe
  catq-export` writes the QFT, phase estimation and amplitude amplification circuits to
  [`bench/qasm/catcrypt/`](bench/qasm/catcrypt/).

## Measurements

Against Qiskit's `transpile` at optimization level 3 into the same basis, measured by
[`bench/qrunch/compare.py`](bench/qrunch/compare.py) and recorded in
[`bench/qrunch/`](bench/qrunch/); gates and time are ratios ours/Qiskit.

| Suite | Circuits (qubits) | CX count and two-qubit depth | Gates | Time |
|---|---|---|---|---|
| Q-Synth VQE | 12 (8–16) | equal on all | 0.85–1.01, below on 11 | median 1.1 |
| Nam | 30 (5–192) | equal on all | 0.91–1.01, below on 16 | median 0.7 |
| QASMBench small | 12 (2–5) | equal on all | 0.53–1.05, below on 8 | median 0.13 |
| Our programs (`catq-export`) | 5 (2–6) | equal on all | 0.46–1.00, below on 2 | median 0.75 |
| Qrisp's algorithms, with the layout option | 7 (5–13) | equal on all | 0.62–1.02, below on 5 | median 1.9 |

Times are rough (one machine shared with Lean builds; Qiskit uses several cores, catq-compile
one). The Qrisp rows, and six of Qrisp's tutorial programs (TSP, backtracking, HHL, QMCI,
quantum counting, CX equal on all six with the layout option), are in
[`bench/qrunch/qrisp/`](bench/qrunch/qrisp/); MQT Bench's 36 families are in
[`bench/qrunch/mqt/`](bench/qrunch/mqt/) (CX equal in 32, below in one, above in three).

## Measurements and the quantum SSA form

A QPL program with measurements has a unitary circuit on the register and one ancilla qubit per
measurement node: [`deferCirc`](CatCrypt/Quantum/DeferredCircuit.lean) replaces each
measurement by a CNOT onto a fresh ancilla and controls the continuations on it. Outcome `x`
of the program on a state `ρ` is the sum, over the ancilla configurations with outcome `x`, of
the ancilla blocks of the circuit applied to `ρ ⊗ |0…0⟩⟨0…0|`
([`denote_branch_eq_deferCirc`](CatCrypt/Quantum/DeferredCircuit.lean)), and for a program
without `fail` the sum of all outcomes is the partial trace over the ancillas
([`sum_denote_branch_eq_deferCirc`](CatCrypt/Quantum/DeferredCircuit.lean)). One measurement of
a qubit followed by a unitary that depends on the outcome is, outcome by outcome, the CNOT, the
controlled unitary and a measurement of the ancilla
([`measThen_branch_eq_deferOne`](CatCrypt/Quantum/DeferredMeasurement.lean)), which is the
deferred measurement principle of Nielsen and Chuang.

[QuantumSSA](CatCrypt/Quantum/QuantumSSA.lean) is an intrinsically typed single-assignment form
with explicit qubit variables, in the style of the QSSA of Peduri and Bhat. The lowering from a
measurement-free QPL program preserves the channel of the program
([`lowerQPL_unitaryDenote`](CatCrypt/Quantum/QPLToQSSASound.lean)), and so does the lowering of
the single-assignment form to a circuit
([`lowerToCircuit_unitaryDenote`](CatCrypt/Quantum/QSSAToCircuit.lean)); their composite is
[`lowerQPL_lowerToCircuit_unitaryDenote`](CatCrypt/Quantum/QPLToQSSASound.lean). A decidable
checker states that each qubit is used exactly once
([`linearCheck_iff`](CatCrypt/Quantum/QuantumSSALinearity.lean)); the lowering produces linear
programs when every two-qubit gate acts on distinct qubits
([`lowerQPL_wellLinear`](CatCrypt/Quantum/QuantumSSALinearity.lean)). The peephole pass
(Hadamard, Pauli and rotation cancellation and fusion, removal of qubits that are initialized and
discarded) preserves the channel ([`peepholePass_equiv`](CatCrypt/Quantum/QSSAPeephole.lean)),
linearity ([`peepholePass_wellLinear`](CatCrypt/Quantum/QuantumSSALinearity.lean)) and does not
increase the gate count ([`peepholePass_gateCount_le`](CatCrypt/Quantum/QSSAPeephole.lean)).

## On a device

Every stage keeps two-qubit gates on the qubit pairs of its input, so a circuit routed on a
coupling map stays routed
([`cxPairs_compileQGates_subset`](CatCrypt/Quantum/QrunchConnect.lean),
[`routed_compileQGates_blockCancelQ`](CatCrypt/Quantum/QrunchBlock.lean)); swap elision, which relabels, is
off for routed input. The bridge's
[`compile_for_device`](bridge/catq/routing.py) compiles, routes with Qiskit's Sabre router and
compiles again. On IQM Garnet, IQM Aphrodite and IBM Kolkata
([`bench/qrunch/hw-metrics/`](bench/qrunch/hw-metrics/)) this is 1.8–2.2% above Qiskit level 3
given the map on Q-Synth, and 8–15% below it on Qrisp's algorithms; no gate leaves the map.

`--cost tcost-stmts` (also `t`) and `--cost volume` order the rounds by the statement T-cost
first, never raise it
([`tCost_runRounds_le`](CatCrypt/Quantum/QrunchRound.lean)), and keeps a block's KAK or ZYZ
template only where it does not raise the block's T-cost
([`tCostG_resynthT_out_le`](CatCrypt/Quantum/Optimization/ResynthLevel.lean)), since the
floating-point fits turn T gates into arbitrary rotations.

## What is trusted

Qiskit's reading and writing of OpenQASM 2 in the bridge, the segmentation at barriers and at
measurements, resets and classically controlled operations, and the printing in
[`bridge/catq/qasm_io.py`](bridge/catq/qasm_io.py), the Lean compiler and runtime
that run `catq-compile`, and the executable
[`compileFile`](CatCrypt/Quantum/Benchmark/QrunchCompile.lean), which reads and writes the files
and prints the exact phase in floating point; the composition of the stages within a round is
proved ([`norm_round_sub_le`](CatCrypt/Quantum/QrunchRound.lean)). Without `--check` the fits
are not checked and the bound is reported as `unchecked`. For a program written in Qrisp the
trusted base also contains Qrisp's compilation and decomposition and the conversion to Qiskit.

## Programs in the Qrisp-like layer

Programs reach `catq-compile` from [Qrisp](https://github.com/eclipse-qrisp/Qrisp) in two ways. A
program written in Qrisp is compiled by Qrisp and converted by the
[adapter](bridge/catq/qrisp_adapter.py) of the bridge, and the theorems above relate the output of
`catq-compile` to the converted circuit. A program can also be written in Lean, in XQPL with
Qrisp's constructs, and exported.

The Lean layer takes from Qrisp the environments for control on registers, equality tests,
conjugation and uncomputation, and the two properties under which an ancilla can be uncomputed,
qfree and permeable
([Seidel, Tcholtchev, Bock and Hauswirth](https://arxiv.org/abs/2307.11417)). The same discipline of
safe uncomputation is that of [Silq](https://doi.org/10.1145/3385412.3386007) (Bichsel, Baader,
Gehr and Vechev) and [Unqomp](https://doi.org/10.1145/3453483.3454040) (Paradis, Bichsel, Steffen
and Vechev), and the compute, use, uncompute pattern is verified for reversible circuits in
[ReQWIRE](https://arxiv.org/abs/1901.10118) (Rand, Paykin, Lee and Zdancewic). XQPL extends a
language in the style of Selinger's
[QPL](https://doi.org/10.1017/S0960129504004256), and the relative-phase Toffoli of the AND ladder
is [Maslov's](https://doi.org/10.1103/PhysRevA.93.022311).

A program's operations come with exact gate lists
([`OpGateList`, `OpGates`](CatCrypt/Quantum/XQPLGates.lean)); every such program lowers to QPL
with its denotation kept ([`lowerXQPL_denote`](CatCrypt/Quantum/XQPLGates.lean)), and HQPL's
register operations are one instance. On measurement-free programs:

- `adjoint`, `controlled` and `conjGates` have the matrices of the inverse, the controlled
  unitary and U·V·U† ([`unitary_adjoint`](CatCrypt/Quantum/XQPLGates.lean),
  [`unitary_controlled`](CatCrypt/Quantum/XQPLGates.lean),
  [`listMatrix_conjGates`](CatCrypt/Quantum/XQPLGates.lean)); control is defined on the exact
  matrix, which the channel of a program does not determine.
- A predicate computed into a clean ancilla, used as a control and uncomputed, applies the
  body where the predicate holds and restores the ancilla, also when the compute step adds a
  diagonal phase, as the relative-phase Toffoli does
  ([`listMatrix_predAncilla_conj`](CatCrypt/Quantum/AndAncilla.lean),
  [`listMatrix_rtofGates`](CatCrypt/Quantum/AndAncilla.lean)); `mcontrolled` and `with r == v`
  are its instances ([`unitary_mcontrolled`](CatCrypt/Quantum/XQPLEnv.lean),
  [`unitary_withEq`](CatCrypt/Quantum/XQPLEnv.lean)).
- Typed registers place gate lists on their qubits and read basis states as values
  ([`listMatrix_place`](CatCrypt/Quantum/QRegister.lean)); measuring a register on a basis
  state returns its value with probability one
  ([`measReg_trace_basisState`](CatCrypt/Quantum/QRegisterMeas.lean)).
- Uncomputation has a Boolean qfree and permeable check on reversible atoms; a computation
  that passes it is undone by its inverse with the ancilla restored
  ([`computes_of_check`](CatCrypt/Quantum/Uncomputation.lean),
  [`unitary_computeUseUncompute`](CatCrypt/Quantum/XQPLEnv.lean)).
- The exported text of a program reads back as its matrix times an exact phase
  ([`qelibListMatrix_export_xqpl`](CatCrypt/Quantum/XQPLEnv.lean)).

These environments are also the constructors of a language,
[`QProg`](CatCrypt/Quantum/QrispLang.lean): gates, sequencing, control on a register and on a
register value, inversion, conjugation, and compute, use, uncompute. A program is typed against a
pool of clean qubits by a decidable judgement
([`WellTyped`](CatCrypt/Quantum/QrispLang.lean)), has an exact matrix as its denotation
([`den`](CatCrypt/Quantum/QrispLang.lean)) and elaborates to a gate list.

- For a well-typed program the denotation is unitary, and on states where the pool is clean the
  elaborated gate list acts as the denotation
  ([`elab_sound`](CatCrypt/Quantum/QrispLang.lean)); the pool is returned clean
  ([`cleanProj_elab`](CatCrypt/Quantum/QrispLang.lean)), and the XQPL program of the gate list has
  the same property ([`unitary_toXQPL_sound`](CatCrypt/Quantum/QrispLang.lean)).
- A second elaboration computes the control conditions with the AND ladder, under its own typing
  judgement. It is sound for the same denotation
  ([`elabLadder_sound`](CatCrypt/Quantum/QrispLangLadder.lean)), the two agree on states where both
  pools are clean ([`elabLadder_eq_elabGates`](CatCrypt/Quantum/QrispLangLadder.lean)). Its gate
  count is bounded by a function of the syntax in which a control on `w` qubits costs
  `18 (w - 1)` gates plus nineteen times the cost of its body
  ([`length_elabLadder_le`](CatCrypt/Quantum/QrispLangLadder.lean)).
- A matrix acts on a set of qubits when it commutes with every one-qubit operator outside the set
  ([`ActsOn`](CatCrypt/Quantum/ActsOn.lean)), and matrices on disjoint sets commute
  ([`ActsOn.commute`](CatCrypt/Quantum/ActsOn.lean)). The denotation of a program acts on the
  qubits it mentions ([`actsOn_den`](CatCrypt/Quantum/QrispLangFrame.lean)), so a matrix on other
  qubits passes through conjugation by it ([`frame_den`](CatCrypt/Quantum/QrispLangFrame.lean)),
  and on a clean pool through conjugation by the elaborated gate list
  ([`frame_elabGates_clean`](CatCrypt/Quantum/QrispLangFrame.lean)).
- For a well-typed program without real-angle rotations the exported OpenQASM text reads back,
  and on a clean pool the matrix of the compiled output, with its output permutation and phases,
  is within the run's bound of the denotation
  ([`norm_compile_export_sub_den_le`](CatCrypt/Quantum/QrispLangCompile.lean)), for the
  stages with a proved bound; the condition on rotations follows from a Boolean check on the
  program ([`noRz_elabGates`](CatCrypt/Quantum/QrispLangCompile.lean)).
- The four example programs below, written in this syntax, are well typed and elaborate to their
  gate lists ([`QrispLangPrograms`](CatCrypt/Quantum/Programs/QrispLangPrograms.lean)).

Four [example programs](CatCrypt/Quantum/Programs/QrispPrograms.lean) use these environments: a
doubly controlled Fourier addition stage
([`unitary_controlledDraper`](CatCrypt/Quantum/Programs/QrispPrograms.lean)), an oracle written
`with x == 5`, without and with an AND ladder
([`unitary_groverOracle`](CatCrypt/Quantum/Programs/QrispPrograms.lean),
[`unitary_groverOracleLadder`](CatCrypt/Quantum/Programs/QrispPrograms.lean)), and phase estimation
([`unitary_qpeT`](CatCrypt/Quantum/Programs/QrispPrograms.lean)). `lake exe qrisp-export` writes
them to [`bench/qasm/qrisp-programs/`](bench/qasm/qrisp-programs/), with their measurements against
Qiskit in [`results.tsv`](bench/qasm/qrisp-programs/results.tsv).

## Programs and foundations

The programs of [`CatCrypt/Quantum/Programs/`](CatCrypt/Quantum/Programs/) have their
statements proved on matrices: Grover's search among `N` items succeeds with probability
`sin²((2k+1)θ)` after `k` iterations
([`grover_success_prob`](CatCrypt/Quantum/Programs/GroverN.lean),
[`grover_success_prob_optimal`](CatCrypt/Quantum/Programs/GroverN.lean)); Deutsch–Jozsa and
Simon on `n` qubits have the outcome probabilities of the final state
([`DeutschJozsaSimonN`](CatCrypt/Quantum/Programs/DeutschJozsaSimonN.lean)); and the tilted
CHSH inequality gives `⟨A₀⟩² + (S/2)² ≤ 2` for every quantum CHSH strategy
([`tilted_chsh_le`](CatCrypt/Quantum/Programs/TiltedCHSH.lean),
[`CHSHStrategy.sq_add_sq_le_two`](CatCrypt/Quantum/Programs/TiltedCHSH.lean)). The foundations
modules prove the no-communication theorem for trace-preserving maps on one side of a
bipartite state
([`partialTrace₁_aliceLocal`](CatCrypt/Quantum/NoCommunication.lean)), the unitary freedom of
purifications
([`purification_unitary_freedom`](CatCrypt/Quantum/PurificationFreedom.lean)), the
Kochen–Specker theorem in dimension four
([`kochenSpecker_complex`](CatCrypt/Quantum/KochenSpecker.lean)), the Gottesman–Knill tableau
update for `H`, `S` and `CNOT` ([`conj_gate`](CatCrypt/Quantum/GottesmanKnill.lean)) and that
every unitary is a product of two-level unitaries
([`unitary_eq_prod_twoLevel`](CatCrypt/Quantum/TwoLevelUniversality.lean)).

## Where the code is

The reader is [OpenQASMBytes](CatCrypt/Quantum/OpenQASMBytes.lean), specified by the character
reader of [OpenQASMImport](CatCrypt/Quantum/OpenQASMImport.lean); [Qelib](CatCrypt/Quantum/Qelib.lean)
gives each qelib1 statement its matrix and its lowering. Level 2 is a list of named passes in
[PassPipeline](CatCrypt/Quantum/Optimization/PassPipeline.lean), with their matrix theorems in
[MatrixSound](CatCrypt/Quantum/Optimization/MatrixSound.lean). The resynthesis level is
[ResynthLevel](CatCrypt/Quantum/Optimization/ResynthLevel.lean): the KAK templates are in
[KAK](CatCrypt/Quantum/Synthesis/KAK.lean) and [KAKSmall](CatCrypt/Quantum/Synthesis/KAKSmall.lean), the
block pass in [KAKPassSmall](CatCrypt/Quantum/Synthesis/KAKPassSmall.lean), the one-qubit pass in
[ZYZPass](CatCrypt/Quantum/Synthesis/ZYZPass.lean), and the floating-point fits in
[KAKFloat](CatCrypt/Quantum/Synthesis/KAKFloat.lean) and [QrunchFit](CatCrypt/Quantum/Synthesis/QrunchFit.lean).
The checker is built from complex balls in fixed-point dyadics
([CBall](CatCrypt/Quantum/Synthesis/CBall.lean)), enclosures of e^{iθ} at exact angles
([ExpIBall](CatCrypt/Quantum/Synthesis/ExpIBall.lean)) and the per-block bound of
[GateBall](CatCrypt/Quantum/Synthesis/GateBall.lean); [ApproxEmit](CatCrypt/Quantum/Synthesis/ApproxEmit.lean)
adds the bounds over blocks. The output passes are [QrunchBasis](CatCrypt/Quantum/QrunchBasis.lean),
[QrunchFuse](CatCrypt/Quantum/QrunchFuse.lean) and [QrunchCommute](CatCrypt/Quantum/QrunchCommute.lean).

## Try it

```
lake build catq-compile
lake exe catq-compile bench/qasm/qsynth/simple_8q_50o_0.qasm out.qasm 2r --check
cd bridge && uv run python -I ../bench/qrunch/compare.py
```

[`bridge/README.md`](bridge/README.md) describes the adapter to Qrunch's `Compiler` protocol
and the adapter for Qrisp programs; [`bench/qrunch/qrisp/`](bench/qrunch/qrisp/) measures Qrisp's
QPE, Shor, QAOA, VQE, Grover, QFT and Dicke-state circuits and programs of its tutorials.
The Q-Synth and QASMBench circuits are in [`bench/qasm/`](bench/qasm/);
[`bench/qrunch/fetch-nam.sh`](bench/qrunch/fetch-nam.sh) downloads the Nam circuits.
