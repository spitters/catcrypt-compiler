"""Differential test of the Jasp route: Jaspr, `to_mlir`, JSON, `jasp-flatten`, gate list.

For each program the module of `Jaspr.to_mlir()` is written as JSON (`catq.jasp_export`), linked and
flattened by the Lean executable `jasp-flatten` (`CatCrypt.Quantum.Jasp.Module.flatten`), and the gate list is
compared, as a unitary up to a global phase, with the circuit that Qrisp builds from the same Jaspr
(`Jaspr.to_qc`). Run from `bridge/` through `heavy-run.sh`:

    uv run --with xdsl python -I ../bench/qrunch/qrisp_jasp_diff.py --exe <path of jasp-flatten>

With `--dyn` the programs measure and branch on the outcomes. The JSON goes to the executable
`jasp-dyn`, which evaluates it into a
dynamic circuit and prints it as OpenQASM 3. The exact outcome distribution of that program
(simulated here) is compared in total variation with the frequencies of Qrisp's simulator
(`jaspify`). `--mutate` is the negative control: it exchanges the branches of every `if` and
drops every top-level `reset`.

    uv run --with xdsl python -I ../bench/qrunch/qrisp_jasp_diff.py --dyn --exe <path of jasp-dyn>
"""
from __future__ import annotations

import argparse
import ast
import contextlib
import io
import json
import operator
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
from catq.jasp_export import module_json, sx_names_distinct  # noqa: E402

from qrisp import QuantumVariable, control, cp, cx, cz, h, measure, p, qache, rx, ry, rz, reset, s, swap, sx, sx_dg, t, t_dg, x, y, z  # noqa: E402
from qrisp.jasp import jaspify, jrange, make_jaspr, parity, q_cond, q_switch, q_while_loop  # noqa: E402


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


def switch_static():
    """A switch on a known index, the second of two cases: x. (Qrisp's circuit extraction, the
    reference here, takes at most two branches.)"""
    qv = QuantumVariable(1)

    def first(q):
        h(q)
        return q

    def second(q):
        x(q)
        return q

    q_switch(1, [first, second], qv[0])


def index_arith():
    """Qubit indices computed in the loop: product and remainder of the counter."""
    qv = QuantumVariable(5)
    for i in jrange(5):
        h(qv[(2 * i) % 5])
        rz(0.125, qv[(i * i) % 5])


def call_twice():
    """A qached function called twice on different qubits: one function, two calls."""
    @qache
    def entangle(a, b):
        h(a)
        cx(a, b)

    qv = QuantumVariable(3)
    entangle(qv[0], qv[1])
    entangle(qv[1], qv[2])




def round_floor_ceil():
    """Qubit indices and an angle from `floor`, `ceil` and `round` of a loop counter scaled by a
    float."""
    import jax.numpy as jnp
    qv = QuantumVariable(4)
    for i in jrange(3):
        h(qv[jnp.floor(i * 0.5).astype(int)])
        x(qv[jnp.ceil(i * 0.5).astype(int) + 1])
        rz(jnp.round(i * 0.75) * 0.25, qv[3])


def sx_pair():
    """`sx` and `sx_dg` on two qubits, with a `t` and a `cx` between them, so that exchanging the
    two gates changes the unitary."""
    qv = QuantumVariable(2)
    h(qv[0])
    sx(qv[0])
    sx_dg(qv[1])
    t(qv[1])
    sx(qv[1])
    cx(qv[0], qv[1])
    sx_dg(qv[0])


PROGRAMS = {"bell": bell, "mixed": mixed, "loop_h": loop_h, "hall": hall, "ghz_loop": ghz_loop,
            "switch_static": switch_static, "index_arith": index_arith, "call_twice": call_twice,
            "round_floor_ceil": round_floor_ceil, "sx_pair": sx_pair}

_SINGLE = {"h": "h", "x": "x", "y": "y", "z": "z", "s": "s", "t": "t", "sdg": "sdg", "tdg": "tdg",
           "sx": "sx", "sx_dg": "sxdg"}

# Programs with `sx` or `sx_dg`: skipped when the installed Qrisp lowers `sx_dg` to the gate
# name `sx` (eclipse-qrisp/Qrisp#1093), which the exporter refuses.
SX_PROGRAMS = {"sx_pair", "sx_measure"}


def skip_sx(name: str) -> bool:
    """Whether the program `name` is skipped because the installed Qrisp has the defect; prints a
    note when it is."""
    if name in SX_PROGRAMS and not sx_names_distinct():
        print(f"{name}	skipped	the installed Qrisp lowers sx_dg to the gate name sx (Qrisp#1093)")
        return True
    return False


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


def if_x():
    """x on the second qubit when the first measurement gives 1: the two outcomes agree."""
    qv = QuantumVariable(2)
    h(qv[0])
    m = measure(qv[0])
    with control(m):
        x(qv[1])
    return m, measure(qv[1])


def if_h():
    """h on the second qubit when the first measurement gives 1."""
    qv = QuantumVariable(2)
    h(qv[0])
    m = measure(qv[0])
    with control(m):
        h(qv[1])
    return m, measure(qv[1])


def for_measure():
    """A counter loop that measures and flips on each pass: the parity of three biased outcomes."""
    qv = QuantumVariable(2)
    for _ in jrange(3):
        h(qv[0])
        t(qv[0])
        h(qv[0])
        m = measure(qv[0])
        with control(m):
            x(qv[1])
    return measure(qv[0]), measure(qv[1])


def while_measured():
    """A loop whose guard is a measured bit that the body measures again."""
    qv = QuantumVariable(1)
    h(qv[0])
    m = measure(qv[0])

    def body(v):
        _, q = v
        h(q)
        return measure(q), q

    m, _ = q_while_loop(lambda v: v[0], body, (m, qv[0]))
    return m


def reset_array():
    """Reset of one qubit and of a register after both were set: every outcome is 0."""
    qv, w = QuantumVariable(1), QuantumVariable(2)
    h(qv[0])
    x(w[0])
    x(w[1])
    reset(qv[0])
    a = measure(qv[0])
    reset(w)
    return a, measure(w[0]), measure(w[1])


def if_xor():
    """x on the third qubit when two measurements disagree: a condition computed from two bits."""
    qv = QuantumVariable(3)
    h(qv[0])
    h(qv[1])
    m = measure(qv[0])
    n = measure(qv[1])
    with control(m ^ n):
        x(qv[2])
    return m, n, measure(qv[2])


def if_join():
    """A classical value chosen by a measurement and tested afterwards: the branches of a
    conditional return different integers."""
    qv = QuantumVariable(2)
    h(qv[0])
    m = measure(qv[0])
    k = q_cond(m, lambda: 1, lambda: 2)
    with control(k == 1):
        x(qv[1])
    return m, measure(qv[1])


def reg_measure():
    """A register measured at once, its integer compared with constants: an order comparison
    and an equality. The qubits are measured again to observe the joint distribution."""
    a = QuantumVariable(2)
    b = QuantumVariable(2)
    h(a[0])
    h(a[1])
    k = measure(a)
    with control(k < 2):
        x(b[0])
    with control(k == 2):
        x(b[1])
    return measure(a[0]), measure(a[1]), measure(b[0]), measure(b[1])


def parity_check():
    """Parities of measured bits: of three random bits, and of two fixed bits with expectation 1
    (Qrisp's value is the parity plus the expectation, modulo 2)."""
    a = QuantumVariable(3)
    b = QuantumVariable(2)
    h(a[0])
    h(a[1])
    x(a[2])
    m0 = measure(a[0])
    m1 = measure(a[1])
    m2 = measure(a[2])
    # observable=True: otherwise Qrisp's simulator raises when the parity differs from the
    # expectation, which a random parity does on some shots
    with control(parity(m0, m1, m2, observable=True)):
        x(b[0])
    with control(parity(m2, expectation=1)):
        x(b[1])
    return m0, m1, m2, measure(b[0]), measure(b[1])


def gate_runs():
    """Runs of gates that the optimiser shortens: two `t_dg` become one rotation, two `x` cancel."""
    a = QuantumVariable(2)
    h(a[0])
    t_dg(a[0])
    t_dg(a[0])
    h(a[0])
    x(a[1])
    x(a[1])
    m = measure(a[0])
    with control(m):
        x(a[1])
    return m, measure(a[1])


def eq_const4():
    """Comparison of a 4-qubit QuantumFloat with the constant 5, measured: `round_nearest_even`
    and `broadcast_in_dim` of rank 0 in the classical part, and the measurement-based
    uncomputation of Gidney's Toffoli in the comparison."""
    from qrisp import QuantumFloat
    a = QuantumFloat(4)
    h(a)
    return measure(a == 5)


def sx_measure():
    """`sx` then `s` and `h` measures 0 with certainty; `sx_dg` then `s` and `h` measures 1, so
    exchanging the two gates changes the outcome."""
    a = QuantumVariable(2)
    sx(a[0])
    s(a[0])
    h(a[0])
    sx_dg(a[1])
    s(a[1])
    h(a[1])
    return measure(a[0]), measure(a[1])


DYN_PROGRAMS = {"if_x": if_x, "if_h": if_h, "for_measure": for_measure, "reset_array": reset_array,
                "while_measured": while_measured, "if_xor": if_xor, "if_join": if_join,
                "reg_measure": reg_measure, "parity_check": parity_check, "gate_runs": gate_runs,
                "eq_const4": eq_const4, "sx_measure": sx_measure}

_ONE = {
    "h": np.array([[1, 1], [1, -1]]) / np.sqrt(2),
    "x": np.array([[0, 1], [1, 0]]),
    "y": np.array([[0, -1j], [1j, 0]]),
    "z": np.diag([1, -1]),
    "s": np.diag([1, 1j]),
    "t": np.diag([1, np.exp(1j * np.pi / 4)]),
    "tdg": np.diag([1, np.exp(-1j * np.pi / 4)]),
}


def parse_bexp(s: str, i: int):
    """The bit expression of the printed circuit at position `i`, as a function of the bits,
    and the position after it. Forms: `true`, `false`, `c[j]`, `!e`, `(a && b)`, `(a || b)`,
    `(a ^ b)`."""
    for word, value in (("true", 1), ("false", 0)):
        if s.startswith(word, i):
            return (lambda c, v=value: v), i + len(word)
    if s.startswith("c[", i):
        end = s.index("]", i)
        return (lambda c, j=int(s[i + 2:end]): c[j]), end + 1
    if s.startswith("!", i):
        e, j = parse_bexp(s, i + 1)
        return (lambda c: 1 - e(c)), j
    if s.startswith("(", i):
        a, j = parse_bexp(s, i + 1)
        for token, f in ((" && ", int.__and__), (" || ", int.__or__), (" ^ ", int.__xor__)):
            if s.startswith(token, j):
                b, k = parse_bexp(s, j + len(token))
                if not s.startswith(")", k):
                    break
                return (lambda c, a=a, b=b, f=f: f(a(c), b(c))), k + 1
    raise ValueError(f"unparsed expression: {s[i:]}")


def parse_block(lines: list[str], i: int) -> tuple[list, int]:
    """Statements from line `i` up to the end or a closing line, and the index of that line."""
    out: list = []
    while i < len(lines) and not lines[i].startswith("}"):
        ln = lines[i]
        i += 1
        if ln == "{}":
            continue
        if ln == "{":
            body, i = parse_block(lines, i)
            out += body
            i += 1
        elif ln.startswith("if (c["):
            bit = int(ln[len("if (c["):ln.index("]")])
            then, i = parse_block(lines, i)
            if lines[i] != "} else {":
                raise ValueError(f"missing else branch: {lines[i]}")
            other, i = parse_block(lines, i + 1)
            i += 1
            out.append(("if", bit, then, other))
        elif ln.startswith("while (c["):
            bit = int(ln[len("while (c["):ln.index("]")])
            body, i = parse_block(lines, i)
            i += 1
            out.append(("while", bit, body))
        elif " = measure q[" in ln:
            bit = int(ln[2:ln.index("]")])
            out.append(("measure", int(ln[ln.rindex("[") + 1:ln.rindex("]")]), bit))
        elif ln.startswith("c["):
            for assignment in ln.rstrip(";").split("; "):
                dst, src = assignment.split(" = ")
                expr, rest = parse_bexp(src, 0)
                if rest != len(src):
                    raise ValueError(f"unparsed expression: {src}")
                out.append(("set", int(dst[2:-1]), expr))
        elif ln.startswith("reset q["):
            out.append(("reset", int(ln[len("reset q["):ln.index("]")])))
        else:
            # an angle may contain spaces, so the operands start at the first `q[`
            head, _, tail = ln.rstrip(";").partition("q[")
            name, operands = head.strip(), "q[" + tail
            wires = [int(w.strip()[2:-1]) for w in operands.split(",")]
            out.append(("gate", name, wires))
    return out, i


def angle(src: str) -> float:
    """The value of an angle expression of numbers, `pi` and the four arithmetic operations."""
    ops = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
           ast.Div: operator.truediv}

    def value(node):
        if isinstance(node, ast.Constant):
            return float(node.value)
        if isinstance(node, ast.Name) and node.id == "pi":
            return np.pi
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -value(node.operand)
        if isinstance(node, ast.BinOp):
            return ops[type(node.op)](value(node.left), value(node.right))
        raise ValueError(f"unknown angle: {src}")

    return value(ast.parse(src, mode="eval").body)


def rotation(name: str) -> np.ndarray:
    """The matrix of `rz(a)` or `p(a)`."""
    gate, _, rest = name.partition("(")
    a = angle(rest[:-1])
    if gate == "rz":
        return np.diag([np.exp(-0.5j * a), np.exp(0.5j * a)])
    if gate == "p":
        return np.diag([1, np.exp(1j * a)])
    raise ValueError(f"gate without a matrix here: {name}")


def apply_gate(state: np.ndarray, name: str, wires: list[int]) -> np.ndarray:
    """The gate on a state tensor with one axis per qubit."""
    if name in _ONE or "(" in name:
        gate = _ONE[name] if name in _ONE else rotation(name)
        return np.moveaxis(np.tensordot(gate, state, axes=([1], [wires[0]])), 0, wires[0])
    if name in ("cx", "cz"):
        out = state.copy()
        idx: list = [slice(None)] * state.ndim
        idx[wires[0]] = 1
        target = wires[1] - (wires[1] > wires[0])
        sub = state[tuple(idx)]
        if name == "cx":
            out[tuple(idx)] = np.flip(sub, axis=target)
        else:
            sub = sub.copy()
            high: list = [slice(None)] * sub.ndim
            high[target] = 1
            sub[tuple(high)] *= -1
            out[tuple(idx)] = sub
        return out
    raise ValueError(f"gate without a matrix here: {name}")


def run_block(stmts: list, branches: list) -> list:
    """Runs statements on a list of branches `(unnormalised state, bits)`."""
    for st in stmts:
        if st[0] == "gate":
            branches = [(apply_gate(v, st[1], st[2]), c) for v, c in branches]
        elif st[0] == "measure":
            new = []
            for v, c in branches:
                for b in (0, 1):
                    w = np.zeros_like(v)
                    idx: list = [slice(None)] * v.ndim
                    idx[st[1]] = b
                    w[tuple(idx)] = v[tuple(idx)]
                    if np.vdot(w, w).real > 1e-12:
                        new.append((w, c[:st[2]] + (b,) + c[st[2] + 1:]))
            branches = new
        elif st[0] == "reset":
            new = []
            for v, c in branches:
                idx: list = [slice(None)] * v.ndim
                for b in (0, 1):
                    idx[st[1]] = b
                    part = v[tuple(idx)]
                    if np.vdot(part, part).real > 1e-12:
                        w = np.zeros_like(v)
                        idx[st[1]] = 0
                        w[tuple(idx)] = part
                        new.append((w, c))
            branches = new
        elif st[0] == "set":
            branches = [(v, c[:st[1]] + (st[2](c),) + c[st[1] + 1:]) for v, c in branches]
        elif st[0] == "if":
            branches = run_block(st[2], [br for br in branches if br[1][st[1]]]) + run_block(
                st[3], [br for br in branches if not br[1][st[1]]])
        else:
            done = [br for br in branches if not br[1][st[1]]]
            live = [br for br in branches if br[1][st[1]]]
            while sum(np.vdot(v, v).real for v, _ in live) > 1e-9:
                live = run_block(st[2], live)
                done += [br for br in live if not br[1][st[1]]]
                live = [br for br in live if br[1][st[1]]]
            branches = done
    return branches


def swap_branches(stmts: list) -> list:
    """The statements with the branches of every `if` exchanged."""
    out = []
    for st in stmts:
        if st[0] == "if":
            out.append(("if", st[1], swap_branches(st[3]), swap_branches(st[2])))
        elif st[0] == "while":
            out.append(("while", st[1], swap_branches(st[2])))
        else:
            out.append(st)
    return out


def distribution(text: str, mutate: bool) -> dict[tuple[int, ...], float]:
    """The distribution of the result bits of an output of `jasp-dyn`."""
    lines = text.strip().splitlines()
    if lines and lines[0].startswith("qubits "):
        lines = lines[1:]
    slots = [int(w) for w in lines[0].split()[1:]]
    n = int(lines[3][len("qubit["):lines[3].index("]")])
    m = int(lines[4][len("bit["):lines[4].index("]")])
    stmts, end = parse_block(lines, 5)
    if end != len(lines):
        raise ValueError(f"unparsed line: {lines[end]}")
    if mutate:
        stmts = [st for st in swap_branches(stmts) if st[0] != "reset"]
    state = np.zeros((2,) * n, dtype=complex)
    state[(0,) * n] = 1
    dist: dict[tuple[int, ...], float] = {}
    for v, c in run_block(stmts, [(state, (0,) * m)]):
        key = tuple(c[j] for j in slots)
        dist[key] = dist.get(key, 0.0) + float(np.vdot(v, v).real)
    return dist


def run_exe(exe: str, js: dict) -> subprocess.CompletedProcess:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(js, fh)
    return subprocess.run([exe, fh.name], capture_output=True, text=True)


def main_dyn(exe: str, shots: int, mutate: bool) -> int:
    rc = 0
    for name, f in DYN_PROGRAMS.items():
        if skip_sx(name):
            continue
        out = run_exe(exe, module_json(make_jaspr(f)().to_mlir()))
        if out.returncode != 0:
            print(f"{name}\trefused\t{out.stdout.strip()}")
            rc = 1
            continue
        ours = distribution(out.stdout, mutate)
        sample = jaspify(f)
        freq: dict[tuple[int, ...], float] = {}
        # the simulator draws a progress bar on every call
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            for _ in range(shots):
                res = sample()
                key = tuple(int(b) for b in (res if isinstance(res, tuple) else (res,)))
                freq[key] = freq.get(key, 0.0) + 1 / shots
        tv = sum(abs(ours.get(k, 0.0) - freq.get(k, 0.0)) for k in ours.keys() | freq.keys()) / 2
        ok = tv < 0.08
        print(f"{name}\tshots {shots}\ttotal variation {tv:.3f}\t{'ok' if ok else 'DIFFERENT'}")
        rc |= not ok
    return int(rc)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe", required=True)
    ap.add_argument("--mutate", action="store_true",
                    help="negative control: h becomes x in the flat list; with --dyn the branches of if are exchanged")
    ap.add_argument("--dyn", action="store_true", help="programs with measurements, through jasp-dyn")
    ap.add_argument("--shots", type=int, default=2000, help="samples of Qrisp's simulator per program of --dyn")
    args = ap.parse_args()
    if args.dyn:
        return main_dyn(args.exe, args.shots, args.mutate)
    rc = 0
    for name, f in PROGRAMS.items():
        if skip_sx(name):
            continue
        jaspr = make_jaspr(f)()
        js = module_json(jaspr.to_mlir())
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
