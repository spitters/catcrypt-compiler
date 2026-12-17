# Quantum circuits

The compiler has an optimizer for quantum circuits. Every level of the optimizer, and every list
of its passes, preserves the channel of a circuit
([`fullOptimize_unitaryCorrect`](Optimization/UnitarySoundCapstone.lean),
[`runNamed_unitaryCorrect`](Optimization/PassPipeline.lean)). Through the
[weakest precondition of channels](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Refinement/RRelWRPQuantum.lean)
in CatCrypt-core, each circuit and its optimized circuit refine each other in the sense of
[refinement-wp](https://github.com/spitters/refinement-wp), on arbitrary nonnegative observations
of states ([`fullOptimize_passRefines`](Optimization/PassRefinesWP.lean),
[`runNamed_passRefines`](Optimization/PassRefinesWP.lean)). A pass refines
exactly when it preserves channels
([`passRefines_iff`](Optimization/PassRefinesWP.lean)), and composition of passes
is pasting of refinements
([`runPasses_passRefines`](Optimization/PassRefinesWP.lean)).

The ZX-calculus is used both to reason about and to optimize circuits. The translation of a circuit
to a ZX diagram denotes its matrix up to a nonzero scalar, so circuits on `m + 3` wires whose diagrams
are ZX-equivalent have the same channel
([`unitaryDenote_eq_of_circuitToZX_equiv`](Optimization/ZXBridge.lean)). On graph-like
diagrams, with a denotation that depends on every edge and phase
([`graphDenote`](ZXGraphDenote.lean)), local complementation at a vertex of phase π/2
and pivoting preserve the denotation up to a nonzero scalar, under the stated conditions on phases and
neighbours
([`localComplementLC_preserves_clifford`](ZXGraphDenote.lean),
[`pivotLC_preserves`](ZXGraphDenote.lean)). The circuit extractor is sound: the graph
denotes a nonzero multiple of the matrix of the circuit it extracts
([`extractFrontier_sound`](ZXExtractSound.lean)), and circuits whose reduced graphs
agree have the same channel
([`unitaryDenote_eq_of_zxEquivCheckReduced`](ZXEquivCheck.lean)). The ZX pass of the
optimizer preserves channels and does not increase the T-count
([`zxPass_unitaryCorrect`](Optimization/ZXGraphPass.lean),
[`tCount_zxPass_le`](ZXTCountPass.lean)).

Quantum programs with measurement-guarded loops have a Hoare logic over effects: a total-correctness
triple is the Löwner inequality against the weakest precondition of the instrument
([`qTotal_iff_le_wpQComp`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Quantum/QHLTotal.lean)), a loop has a partial-correctness rule from an
invariant ([`qwhile_partial`](Loop/While.lean)) and a total-correctness rule from a ranking
function ([`qwhile_total_of_isRanking`](Loop/Total.lean)), and a loop terminates exactly when it
has a ranking function ([`qwhileTerminates_iff_exists_isRanking`](Loop/Ranking.lean)). The
language of QPL programs with such loops embeds the loop-free language with its denotation
([`denote_toQPLW`](QPLLoop.lean)). Dynamic circuits, with measurements, classically controlled
gates and loops on a classical bit, have a weakest precondition that agrees with that of their denotation
([`wp_eq_wpQComp_denoteCP`](DynCircuitWP.lean)), an unfolding of the loop
([`wp_whileBit_unfold`](DynCircuitWP.lean)), a loop rule from an invariant
([`le_wlp_whileBit`](DynCircuitWP.lean)) and a frame rule
([`wp_lift`](DynCircuitWP.lean)); a QPL program with loops translates to a dynamic circuit
with the same denotation ([`denoteCP_ofQPLW`](QPLWToDyn.lean)).

The path-wise weakest precondition of QPL programs in the
[Iris bridge of CatCrypt-core](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/Bridges/IrisBridge/README.md)
extends to programs with measurement-guarded loops. The loop rule takes an invariant, a program with
a loop satisfies it on every terminating run ([`qwpW_whileMeas`](../Crypto/Bridges/IrisBridge/QuantumPathWPLoop.lean)),
and with projector invariants it gives the partial-correctness conclusion of the loop rule of the
Hoare logic above ([`qPartial_whileMeas_of_qwpW`](../Crypto/Bridges/IrisBridge/QuantumPathWPLoop.lean)).
For a program without `fail`, a separation-logic triple on projectors gives the total-correctness
triple ([`qTotal_denote_of_qslTriple`](../Crypto/Bridges/IrisBridge/QuantumPathWPTotal.lean)), and for
every program it gives the upper-bound triple at the orthosupplements
([`qHoare_orthosupp_denote_of_qslTriple`](../Crypto/Bridges/IrisBridge/QuantumPathWPTotal.lean)). A
measurement-free program is refined, in the separating refinement of the bridge, by its circuit and by its
optimized circuit under any frame ([`swrp_fullOptimize_frame`](QuantumSWRP.lean)), so a
separation-logic triple of the program holds of the optimized circuit
([`qslTriple_fullOptimize`](QuantumSWRP.lean)).

Stabilizer circuits are simulated on a tableau: the tableau of a Clifford circuit on `|0…0⟩` denotes its state
([`Tableau.state_applyGate`](StabilizerTableau.lean)), a gate costs at most `36 n` entry updates
([`applyGateM_cost_le`](StabilizerTableau.lean)), and the branch of a measurement at outcome `b`
is the weighted sum of the states of the runs with outcome `b`
([`Tableau.measQubitPM_branch_state`](StabilizerMeasure.lean)). The outcome probability of a
Clifford circuit on a qubit is `0`, `1/2` or `1`, and `1/2` exactly when the measured Pauli string has an `X` part
([`prob0_eq`](GottesmanKnillMeasure.lean)). Pauli polynomials have a sound decision procedure for
equations between operators, with the conjugation of Clifford gates computed on Pauli strings
([`PauliPoly.mat_eq_of_isZero`](PauliPoly.lean),
[`conj_cliff`](PauliPoly.lean)). A CSS code has a Hermitian projector onto its code space fixed
by its stabilizers ([`CSSCode.codeProj_mul_self`](CSSCode.lean)), and a correctable set of Pauli
errors satisfies the Knill–Laflamme condition and has a recovery channel
([`CSSCode.knillLaflamme_of_correctable`](CSSCodeKL.lean),
[`CSSCode.isCorrectableBy_of_correctable`](CSSCodeKL.lean)). A two-level unitary on two basis
states that differ in one bit is a product of `X` gates and one gate controlled on the other qubits
([`twoLevel_flip_isMCtrlProd`](TwoLevelGates.lean)). Amplitude amplification with `k`
iterations succeeds with probability `sin²((2k + 1) θ)`
([`wpQPL_aaSearch_apply_z0`](Programs/AmplitudeAmplification.lean)), and the weakest precondition of
QPL programs has rules for gate lists, sequencing and register measurement
([`wpQPL_applyGates_val`](QPLWPRules.lean), [`wpQPL_bind`](QPLWPRules.lean),
[`wpQPL_measReg_val`](QPLWPRules.lean)).

Dynamic circuits refine each other up to ε on a set of states `S`: on every positive operator of
`S`, the outcome expectation of one circuit is at most that of the other plus ε times the trace
([`DRefinesOn`](Optimization/DRefinesOn.lean)). Exact refinement is the case ε = 0, the relation
composes with the errors added ([`DRefinesOn.trans`](Optimization/DRefinesOn.lean)), and it
carries a lower bound on an outcome probability at a cost of ε
([`DRefinesOn.prob_ge`](Optimization/DRefinesOn.lean)).

[The circuit compiler](../../QRUNCH.md) `catq-compile` optimizes OpenQASM 2 circuits, each stage with a
bound or an equality on the matrix of its output. A [Python adapter](../../bridge/README.md) sends the
circuits of [Qrisp](https://github.com/eclipse-qrisp/Qrisp) programs through it, and a
[Qrisp-like layer](../../QRUNCH.md#programs-in-the-qrisp-like-layer) in Lean provides Qrisp's control on
registers and [uncomputation](https://arxiv.org/abs/2307.11417) as a typed
[language](QrispLang.lean) whose elaboration to gates is proved sound
([`elab_sound`](QrispLang.lean)), with these [example programs](Programs/QrispPrograms.lean).

Stages of the circuit compiler take the output of an external search only through a verified
checker, so the search is outside the trusted base. A window of the circuit is replaced by a
candidate when a sound checker accepts it and its CNOT count does not grow, and the replacement
stays within the bound of the checker ([`norm_winReplace_sub_le`](Optimization/WinReplace.lean));
the checker that encloses the matrices of windows on a few wires in balls is sound
([`checkSound_checkLocal`](Synthesis/LocalBall.lean)). A routed circuit whose CNOTs lie on edges
of the device and which equals the program up to commuting statements has the matrix of the
program up to the tracked permutation of wires
([`routeChecked_sound`](Optimization/RouteCheck.lean)), and a resynthesised run of reversible
gates that agrees with the original run on every basis state has the same matrix
([`revCheck_sound`](Dialect/Passes/RevResynth.lean)).
