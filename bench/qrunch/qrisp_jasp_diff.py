"""Differential test of the Jasp route: Jaspr, `to_mlir`, JSON, `jasp-flatten`, gate list.

For each program the module of `Jaspr.to_mlir()` is written as JSON (`catq.jasp_export`), flattened by
the Lean executable `jasp-flatten` (`CatCrypt.Quantum.JaspDialect.flatten`), and the gate list is
compared, as a unitary up to a global phase, with the circuit that Qrisp builds from the same Jaspr
(`Jaspr.to_qc`). Run from `bridge/` through `heavy-run.sh`:

    uv run --with xdsl python -I ../bench/qrunch/qrisp_jasp_diff.py --exe <path of jasp-flatten>
"""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import numpy as np
from qiskit import QuantumCircuit
from qiskit.quantum_info import Operator

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "bridge"))
from catq.compiler import VerifiedCompiler  # noqa: E402
from catq.jasp_export import prog_json  # noqa: E402

from qrisp import QuantumVariable, cp, cx, cz, h, p, rx, ry, rz, s, swap, t, x, y, z  # noqa: E402
from qrisp.jasp import jrange, make_jaspr  # noqa: E402


def bell():
    qv = QuantumVariable(2)
    h(qv[0])
    cx(qv[0], qv[1])


def mixed():
    qv = QuantumVariable(3)
    h(qv[0])
    x(qv[1])
    y(qv[2])
    s(qv[0])
    t(qv[1])
    z(qv[2])
    cx(qv[0], qv[1])
    cz(qv[1], qv[2])
    swap(qv[0], qv[2])
    rz(0.375, qv[1])
    rx(0.5, qv[0])
    ry(0.25, qv[2])
    p(0.125, qv[1])


def loop_h():
    """A counter loop with a constant bound: h on each qubit of a 3-qubit variable."""
    qv = QuantumVariable(3)
    for i in jrange(3):
        h(qv[i])


def hall():
    """h on a whole QuantumVariable: the loop bound is the size of the array."""
    qv = QuantumVariable(4)
    h(qv)


def ghz_loop():
    """A counter loop whose body addresses qubit i + 1."""
    qv = QuantumVariable(5)
    h(qv[0])
    for i in jrange(4):
        cx(qv[i], qv[i + 1])


PROGRAMS = {"bell": bell, "mixed": mixed, "loop_h": loop_h, "hall": hall, "ghz_loop": ghz_loop}

_SINGLE = {"h": "h", "x": "x", "y": "y", "z": "z", "s": "s", "t": "t", "sdg": "sdg", "tdg": "tdg"}


def circuit_of_flat(text: str) -> QuantumCircuit:
    lines = text.strip().splitlines()
    n = int(lines[0].split()[1])
    qc = QuantumCircuit(n)
    for ln in lines[1:]:
        head, _, tail = ln.partition(";")
        name, *ws = head.split()
        wires = [int(w) for w in ws]
        ps = [float(Fraction(q)) for q in tail.split()]
        if name in _SINGLE:
            getattr(qc, _SINGLE[name])(*wires)
        elif name in ("rx", "ry", "rz", "p"):
            getattr(qc, name)(ps[0], *wires)
        elif name in ("cx", "cz", "swap"):
            getattr(qc, name)(*wires)
        else:
            raise ValueError(f"gate without a Qiskit counterpart: {name}")
    return qc


def equal_up_to_phase(a: np.ndarray, b: np.ndarray) -> float:
    k = np.argmax(np.abs(b))
    ph = a.flat[k] / b.flat[k]
    return float(np.max(np.abs(a - ph * b)))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", required=True)
    ap.add_argument("--mutate", action="store_true", help="negative control: the Hadamard of the flat list becomes X")
    args = ap.parse_args()
    rc = 0
    for name, f in PROGRAMS.items():
        jaspr = make_jaspr(f)()
        js = prog_json(jaspr.to_mlir())
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
            json.dump(js, fh)
        out = subprocess.run([args.exe, fh.name], capture_output=True, text=True)
        if out.returncode != 0:
            print(f"{name}\tflatten refused\t{out.stdout.strip()}")
            rc = 1
            continue
        flat = out.stdout.replace("\nh ", "\nx ", 1) if args.mutate else out.stdout
        ours = Operator(circuit_of_flat(flat)).data
        qc = jaspr.to_qc()
        qc = qc[0] if isinstance(qc, tuple) else qc
        theirs = Operator(qc.to_qiskit()).data
        if ours.shape != theirs.shape:
            print(f"{name}\tshape {ours.shape} vs {theirs.shape}")
            rc = 1
            continue
        dev = equal_up_to_phase(ours, theirs)
        flat_qc = circuit_of_flat(flat)
        vc = VerifiedCompiler(check=True)
        try:
            compiled = vc.compile(flat_qc)
            cdev = equal_up_to_phase(Operator(compiled).data, theirs)
            rep = vc.last_report
            comp = f"catq-compile {cdev:.2e} cx {rep.cx_in}->{compiled.count_ops().get('cx', 0)} eps {rep.eps}"
        finally:
            vc.close()
        print(f"{name}\t{int(np.log2(ours.shape[0]))} qubits\tdeviation {dev:.2e}\t{'ok' if dev < 1e-10 else 'DIFFERENT'}\t{comp}")
        rc |= dev >= 1e-10
    return int(rc)


if __name__ == "__main__":
    sys.exit(main())
