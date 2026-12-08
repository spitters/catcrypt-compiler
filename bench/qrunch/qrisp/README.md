# Qrisp's algorithm library through catq-compile

catq-compile compiles circuits that Qrisp 0.9.10 generates for its algorithm library and for its
tutorials, and Qiskit 2.5.2 compiles the same circuits. On the programs of the library, catq-compile
at level `2r` produces CX counts within a few gates of Qiskit's `transpile(optimization_level=3)`,
and equal to them once the output permutation of swap elision is returned as a layout instead of
being applied by swaps. Every output is equivalent to its input to numerical precision. Qiskit
compiles faster, by a factor of 2 to 50.

The programs are built at fixed parameters, compiled by Qrisp's `QuantumSession.compile`, converted
to Qiskit by [`to_qiskit`](../../../bridge/catq/qrisp_adapter.py), and compiled by both compilers
into the basis {rx, ry, rz, cx, p}. A time is the best of five runs in one process, with the two
compilers interleaved; the first line of each result file records the versions and the load of the
machine. The columns of the result files are defined in the docstring of
[`qrisp_compare.py`](../qrisp_compare.py). From `bridge/`:

```
uv sync --extra qrisp
uv run python -I ../bench/qrunch/qrisp_compare.py                                  # results.tsv
uv run python -I ../bench/qrunch/qrisp_compare.py --check --out results-check.tsv  # with the checker
```

## The algorithm library

The first table gives the circuits and the gate counts after compilation (`results.tsv`, fits
unchecked). "CX in" is the number of CX gates after the import has lowered controlled-phase, cz,
swap and Toffoli gates. Each cell "a / b" reads catq-compile / Qiskit.

| Program | Qubits | CX in | CX | 2-qubit depth | Gates |
|---|---|---|---|---|---|
| Phase estimation, precision 4, two-qubit unitary | 6 | 82 | 82 / 76 | 77 / 74 | 184 / 178 |
| Shor order finding, 7 mod 15 | 13 | 1912 | 1283 / 1271 | 719 / 716 | 2532 / 2584 |
| The same with Gidney's adder and mid-circuit measurements | 153 | 3425 | 3415 / 3396 | 2831 / 2827 | 6498 / 6876 |
| QAOA for MaxCut, 6 vertices, depth 3 | 6 | 48 | 46 / 46 | 20 / 20 | 104 / 111 |
| VQE, Heisenberg ring of 6, depth 2 | 6 | 75 | 42 / 42 | 14 / 14 | 147 / 237 |
| Grover, 5 qubits, one marked value | 5 | 240 | 240 / 240 | 161 / 161 | 542 / 533 |
| Quantum Fourier transform, 8 qubits | 8 | 68 | 68 / 56 | 29 / 26 | 119 / 111 |
| Dicke state D(6,3) | 7 | 90 | 87 / 87 | 79 / 79 | 182 / 234 |

The CX counts agree on the QAOA, VQE, Grover and Dicke circuits. They differ on the phase
estimation, Shor, mid-circuit and Fourier circuits because Qiskit's level 3 removes SWAP gates by
permuting its output qubits (`ElidePermutations`), whereas catq-compile keeps the qubits in place.
Without that pass Qiskit has 82, 1283, 3408 and 68 CX gates on these four circuits. With
`VerifiedCompiler(permutation="layout")`, which returns the permutation in the `final_layout` of
the output as Qiskit does, catq-compile has 76 CX gates on the phase estimation, 56 on the Fourier
transform and 1271 on Shor, which are Qiskit's counts, and 3403 on the mid-circuit circuit against
Qiskit's 3396.

| Program | catq-compile (ms) | Qiskit (ms) | Qrisp (ms) |
|---|---|---|---|
| Phase estimation | 7.1 | 5.2 | 34 |
| Shor | 310 | 38 | 1769 |
| Shor, mid-circuit | 394 | 160 | 4263 |
| QAOA | 4.5 | 3.9 | 37 |
| VQE | 8.2 | 4.5 | 82 |
| Grover | 24 | 6.4 | 117 |
| Fourier transform | 7.3 | 4.0 | 33 |
| Dicke state | 19 | 5.3 | 82 |

The Qrisp column is the time Qrisp takes to build, compile and convert the program in one run.

On the seven unitary circuits the largest entrywise deviation between the output and the input is
1.3·10⁻¹⁴ (the full operator up to 10 qubits, four random statevectors for Shor), and the same
holds for Qiskit's output taken through its output permutation. The 153-qubit circuit is not
simulated; its segmentation at the measurements is tested on a small program in
[`test_qrisp.py`](../../../bridge/tests/test_qrisp.py). With `--check`, the summed error bound of the fits
is at most 1.7·10⁻¹² on every row ([`results-check.tsv`](results-check.tsv)), and the checker raises
the time of catq-compile (979 ms on Shor, 142 ms on the Dicke state). Compiling an output a
second time leaves the CX count of the seven unitary circuits unchanged, over three further runs.
The `if_test` bodies of the mid-circuit circuit pass through the bridge unchanged, one `cz` each,
where Qiskit translates them into the basis.

## The tutorials

The programs of the tutorials in Qrisp's documentation
(`documentation/source/general/tutorial/` of [Qrisp](https://github.com/eclipse-qrisp/Qrisp)) are
run with the notebooks' code, which is in [`qrisp_tutorials.py`](../qrisp_tutorials.py) under
Qrisp's EPL-2.0 licence. The results are in [`results-tutorials.tsv`](results-tutorials.tsv):

```
uv run python -I ../bench/qrunch/qrisp_compare.py --tutorials --check
```

Six circuits result:

- **TSP**, four cities: Grover search over the three permutation specifiers (5 qubits), with an
  oracle that compares the route distance, computed by phase estimation at precision 5, against
  the threshold 0.4. One iteration, as in the tutorial, without final measurement.
- **Backtracking, binary tree**: the first part of the Sudoku tutorial. The tree has depth 3, the
  path [1,1,1] is accepted, and the node [0] at height 2 is rejected. Phase estimation at precision 3.
- **Backtracking, Sudoku**: the final part of the tutorial, the 4x4 board with three empty fields.
  The tree has depth 4 with 2-qubit branches, and phase estimation runs at precision 3.
- **HHL**: the tutorial's system A = [[3/8, 1/8], [1/8, 3/8]], b = (1, 1), with its Trotterised
  evolution (t = -π, one step), solved by the library's static `HHL` at precision 3. The tutorial's
  own program is a repeat-until-success program in Jasp with mid-circuit measurements, which the
  static path of the adapter does not take.
- **Quantum Monte Carlo integration**: the state function of the integral of x² over [0, 1]
  (x in `QuantumFloat(3, -3)`, y in `QuantumFloat(6, -6)`) and one amplitude-amplification
  iteration, which is the circuit of round K = 3 of iterative amplitude estimation. The full
  algorithm runs a sequence of circuits whose iteration counts depend on measured frequencies, and
  the row is one of them.
- **Quantum counting** on 4 qubits at precision 4, with the oracle of the docstring of
  `quantum_counting` (z on the last qubit).

| Program | Qubits | CX in | CX | 2-qubit depth | Gates |
|---|---|---|---|---|---|
| TSP, 4 cities | 21 | 1804 | 1742 / 1742 | 1059 / 1059 | 3592 / 3690 |
| Backtracking, binary tree | 16 | 989 | 975 / 972 | 596 / 596 | 2120 / 2614 |
| Backtracking, Sudoku | 24 | 3037 | 3037 / 3034 | 1227 / 1227 | 7166 / 7780 |
| HHL, 2x2 system | 6 | 256 | 231 / 231 | 163 / 163 | 516 / 538 |
| Monte Carlo integration, one round | 25 | 2489 | 2347 / 2347 | 808 / 808 | 4853 / 4950 |
| Quantum counting | 8 | 528 | 513 / 507 | 439 / 436 | 1157 / 1260 |

| Program | Deviation catq-compile / Qiskit | catq-compile with checker (ms) | Qiskit (ms) | Qrisp (ms) |
|---|---|---|---|---|
| TSP | 5.0·10⁻¹⁷ / 7.6·10⁻¹⁷ | 260 | 53 | 907 |
| Backtracking, binary tree | 2.2·10⁻¹⁵ / 1.3·10⁻¹⁵ | 813 | 16 | 564 |
| Backtracking, Sudoku | 1.9·10⁻¹⁶ / 4.3·10⁻¹⁶ | 1395 | 45 | 1737 |
| HHL | 3.3·10⁻¹⁵ / 6.7·10⁻¹⁵ | 58 | 9.3 | 245 |
| Monte Carlo integration | 1.1·10⁻¹⁶ / 2.8·10⁻¹⁷ | 2014 | 60 | 858 |
| Quantum counting | 1.2·10⁻¹⁴ / 1.0·10⁻¹⁴ | 248 | 15 | 698 |

Both compilers run once on each circuit, after a warm-up, so the times are rough. Qiskit's CX
counts without `ElidePermutations` are 1754 on TSP, 975 on the binary tree, 3037 on the Sudoku,
237 on HHL and 513 on counting; with `permutation="layout"` catq-compile has Qiskit's count on
every row (972, 3034 and 507 on the binary tree, the Sudoku and counting). All six circuits are
unitary. The deviation is the entrywise maximum of the full operator on circuits of at most 12
qubits (HHL, counting), over four random statevectors on the 16-qubit circuit, and over two random
statevectors above 20 qubits, where the statevector is simulated by a blocked kernel that applies
the gates in place. Entries of a random state have magnitude about 2^(-n/2), so the statevector
deviations are smaller than the operator deviations of the small circuits. The summed error bound of the fits
is at most 1.8·10⁻¹² on every row. Qrisp built every program, and catq-compile accepted all of them.

## The example programs of the Lean layer

[`qrisp_diff.py`](../qrisp_diff.py) writes the four example programs of
[`bench/qasm/qrisp-programs/`](../../qasm/qrisp-programs/) in Qrisp and compares their matrices on
the data qubits, with the ancillae at |0⟩, up to one global phase. The four pairs agree. The oracle
circuit that Qrisp compiles acts as the program only on inputs whose target is |0⟩, so the columns
for target |1⟩ come from the program that first sets the target by an `x`.

```
uv run python -I ../bench/qrunch/qrisp_diff.py
```
