"""Differential test: the four example programs of the Qrisp-like layer against the same programs
written in Qrisp.

Each side is a circuit with clean ancillae. For every basis input of the data qubits, ancillae
at |0>, both circuits are simulated; the test requires that the ancillae return to |0> and that
the two matrices on the data qubits agree up to one global phase.

Qrisp's compiler may use a freshly allocated variable as workspace before its first use, so its
circuit is specified only for such a variable at |0>. The target of the oracle is one: its input
|1> is obtained by an `x` at the start of the Qrisp program.

Qubit order: the Lean register takes position 0 as most significant and Qrisp takes it as least
significant, so a Lean register [q0, ..., qk] is handed to Qrisp reversed.

From `bridge/`: `uv run python -I ../bench/qrunch/qrisp_diff.py`. It prints one line per program
with the largest entry difference and the CNOT counts of the two circuits, and fails if a pair
differs.
"""
from __future__ import annotations

import sys
from pathlib import Path

import numpy as np
from qiskit import QuantumCircuit, qasm2
from qiskit.quantum_info import Statevector

BENCH = Path(__file__).resolve().parent.parent
QASM_DIR = BENCH / "qasm" / "qrisp-programs"
sys.path.insert(0, str(BENCH.parent / "bridge"))
from catq.qrisp_adapter import qrisp_circuit, to_qiskit  # noqa: E402


def data_matrix(qc: QuantumCircuit, data: list[int]) -> tuple[np.ndarray, float]:
    """The matrix on the qubits `data` (in that order) with every other qubit at |0> on input
    and projected onto |0> on output, and the largest norm lost by that projection."""
    k = len(data)
    index = [sum(((x >> j) & 1) << data[j] for j in range(k)) for x in range(2 ** k)]
    m = np.zeros((2 ** k, 2 ** k), dtype=complex)
    leak = 0.0
    for col, i in enumerate(index):
        out = Statevector.from_int(i, 2 ** qc.num_qubits).evolve(qc).data
        m[:, col] = out[index]
        leak = max(leak, abs(1 - np.linalg.norm(m[:, col])))
    return m, leak


def cdraper():
    from qrisp import QFT, QuantumVariable, control, cp
    a, b, c = QuantumVariable(2), QuantumVariable(2), QuantumVariable(2)
    with control([c[0], c[1]]):
        QFT([b[1], b[0]])
        cp(np.pi, a[0], b[1])
        cp(np.pi, a[1], b[0])
        cp(np.pi / 2, a[1], b[1])
        QFT([b[1], b[0]], inv=True)
    return a.qs, [a[0], a[1], b[0], b[1], c[0], c[1]]


def grover_oracle(set_target: bool = False):
    from qrisp import QuantumFloat, QuantumVariable, x
    reg, target = QuantumFloat(4), QuantumVariable(1)
    if set_target:
        x(target[0])
    with reg == 5:
        x(target[0])
    return reg.qs, [reg[3], reg[2], reg[1], reg[0], target[0]]


def qpe_t():
    from qrisp import QFT, QuantumVariable, control, h, t
    count, target = QuantumVariable(2), QuantumVariable(1)
    h(count)
    with control(count[1]):
        t(target[0])
    with control(count[0]):
        t(target[0])
        t(target[0])
    QFT([count[1], count[0]], inv=True)
    return count.qs, [count[0], count[1], target[0]]


def qrisp_matrix(program, fresh: bool) -> tuple[np.ndarray, float, object]:
    """The matrix of a Qrisp program on its data qubits, the leak and its Qiskit circuit. With
    `fresh` the last data qubit is a fresh variable: the columns where it is |1> are those of
    the program that sets it first."""
    columns, leak, circuits = [], 0.0, []
    for set_last in ([False, True] if fresh else [None]):
        session, qubits = program() if set_last is None else program(set_last)
        compiled = qrisp_circuit(session)
        where = [q.identifier for q in compiled.qubits]
        data = [where.index(q.identifier) for q in qubits]
        circuits.append(to_qiskit(session))
        m, lost = data_matrix(circuits[-1], data)
        if set_last is not None:
            # input of the circuit with the fresh qubit at |0>: the first half of the columns
            m = m[:, : m.shape[1] // 2]
            lost = max(abs(1 - np.linalg.norm(m[:, c])) for c in range(m.shape[1]))
        columns.append(m)
        leak = max(leak, lost)
    return np.hstack(columns), leak, circuits[0]


#  name in the export, Lean data qubits, Qrisp program, whether the last data qubit is fresh
CASES = [
    ("qrisp_cdraper", [0, 1, 2, 3, 4, 5], cdraper, False),
    ("qrisp_grover_oracle", [0, 1, 2, 3, 5], grover_oracle, True),
    ("qrisp_grover_oracle_ladder", [0, 1, 2, 3, 7], grover_oracle, True),
    ("qrisp_qpe_t", [0, 1, 2], qpe_t, False),
]


def main() -> int:
    failed = 0
    for name, lean_data, program, fresh in CASES:
        lean = qasm2.load(f"{QASM_DIR}/{name}.qasm",
                          custom_instructions=qasm2.LEGACY_CUSTOM_INSTRUCTIONS)
        a, leak_a = data_matrix(lean, lean_data)
        b, leak_b, theirs = qrisp_matrix(program, fresh)
        overlap = np.vdot(a, b)
        phase = overlap / abs(overlap) if abs(overlap) > 1e-9 else 1.0
        dev = float(np.max(np.abs(a * phase - b)))
        ok = dev < 1e-9 and leak_a < 1e-9 and leak_b < 1e-9
        failed += not ok
        print(f"{name}: {'agree' if ok else 'DIFFER'} dev={dev:.1e} leak={leak_a:.1e}/{leak_b:.1e} "
              f"qubits={lean.num_qubits}/{theirs.num_qubits} "
              f"cx={lean.count_ops().get('cx', 0)}/{theirs.count_ops().get('cx', 0)}", flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
