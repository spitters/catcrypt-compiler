"""Qrisp's compiled circuits against the Lean translation of Jasp programs: qubits, T gates,
arbitrary rotations, CX and time.

Each program is one Python function, used both ways. Per program the variants are
  qrisp       the function run in Qrisp's static mode, `QuantumSession.compile`
  qrisp_jasp  the circuit Qrisp extracts from the Jaspr (`Jaspr.to_qc`), where it can
  ours_flat   `make_jaspr`, `to_mlir`, `catq.jasp_export`, `jasp-flatten`
  ours        ours_flat followed by `catq-compile --cost t` (route `flatten`); when `jasp-flatten`
              refuses, `jasp-dyn` on the same JSON (route `dyn`)

Counting: each circuit is translated to {rx, ry, rz, cx, p} by Qiskit at optimisation level 0;
an odd multiple of pi/4 is one T gate, a multiple of pi/2 none, any other angle one arbitrary
rotation; est_t = t + 100 * rotations. Gates in the bodies of branches and loops are counted once
each; of an if, both branches are counted, one after the other (an upper bound).

T depth: the number of layers of non-Clifford gates (T gates and arbitrary rotations, one layer
each), every gate placed as early as the qubits it touches allow; Clifford gates carry the depth
from one qubit to another. This `t_depth` is counted on Qiskit's lowering to {rx, ry, rz, cx, p},
where a Toffoli is no longer one statement; it is not the value-level `Prog.tdepth`, which counts a
Toffoli as one T layer. Logical space-time volumes: vol_t = qubits x t_est and vol_depth =
qubits x t_depth. qubits_live is the peak number of simultaneously live qubits, a qubit being live
from its first gate (or measurement) to its last in program order; vol_t_live and vol_depth_live
use it. Our translation does not reuse qubits, so these two volumes are a bound for a reusing
allocator, not a measured figure. The three Qrisp and our columns carry the same fields.

Checks, up to CHECK_MAX qubits: route `flatten`: the flat gate list against `to_qc` as a unitary
up to a global phase, and the output of catq-compile against the flat list; without `to_qc`,
the sorted output probabilities from |0..0> against Qrisp's static circuit (a weak check).
Route `dyn`: the exact outcome distribution of the printed program against samples of Qrisp's
simulator (`jaspify`), the output variable measured bit by bit.

usage, from `bridge/` (`--summary FILE` instead reads a result file and prints the ranking and
the per-family ratios as markdown, without running anything):
    uv run --extra qrisp --with xdsl python -I ../bench/qrunch/qrisp_jasp_bench.py --exe-dir DIR
        [PROGRAM ...]
A refusal of `jasp-dyn` is located by running it on prefixes of the entry function, entering
callees. Result lines start with `TSV` (tab separated, header first) and are printed to standard output.
Each program runs in its own process under a time limit.
"""
from __future__ import annotations

import argparse
import collections
import contextlib
import io
import json
import os
import signal
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "bridge")]

T_ARB = 100
# At most this many Lean threads for `jasp-flatten` and `jasp-dyn`, which this script starts itself
# (the bridge caps those of `catq-compile`). A smaller inherited bound is kept.
LEAN_THREADS = 4
CHECK_MAX = 12
SHOTS = 1000
TIMEOUT = 300
QRISP_TIMEOUT = 60
# Extra flags for `jasp-dyn` (e.g. JASP_DYN_FLAGS=--no-reuse), read from the environment so that the
# per-program child processes inherit them.
DYN_FLAGS = os.environ.get("JASP_DYN_FLAGS", "").split()
HEAD = ["program", "family", "variant", "status", "qubits", "t", "rotations", "t_est", "cx",
        "time_ms", "check", "detail", "t_depth", "qubits_live", "vol_t", "vol_depth", "vol_t_live",
        "vol_depth_live"]


# --------------------------------------------------------------------------- programs
# Static programs return their output variable; measuring programs return measured bits.

def _qft(n, value):
    from qrisp import QFT, QuantumFloat
    qf = QuantumFloat(n)
    qf[:] = value
    QFT(qf)
    return qf


def qft4():
    return _qft(4, 5)


def qft8():
    return _qft(8, 77)


def qpe():
    from qrisp import QPE, QuantumVariable, cx, h, p, ry

    def u(qv):
        p(0.7, qv[0])
        cx(qv[0], qv[1])
        p(1.3, qv[1])
        cx(qv[0], qv[1])

    qv = QuantumVariable(2)
    h(qv[0])
    ry(0.4, qv[1])
    return QPE(qv, u, precision=4)


def qaoa_maxcut():
    import networkx as nx
    from qrisp import QuantumVariable, h
    from qrisp.qaoa import maxcut_problem

    g = nx.Graph([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4)])
    prob = maxcut_problem(g)
    qv = QuantumVariable(6)
    h(qv)
    for i in range(3):
        prob.cost_operator(qv, 0.3 + 0.17 * i)
        prob.mixer(qv, 0.81 + 0.17 * i)
    return qv


def vqe_heisenberg():
    import networkx as nx
    from qrisp import QuantumVariable
    from qrisp.vqe.problems.heisenberg import heisenberg_problem

    prob = heisenberg_problem(nx.cycle_graph(6), 1, 0.5)
    qv = QuantumVariable(6)
    prob.init_function(qv)
    k = prob.num_params
    for i in range(2):
        prob.ansatz_function(qv, [0.3 + 0.17 * (k * i + j) for j in range(k)])
    return qv


def grover():
    from qrisp import QuantumFloat
    from qrisp.grover import grovers_alg, tag_state

    qf = QuantumFloat(5)
    grovers_alg(qf, lambda q: tag_state({q: 11}), winner_state_amount=1)
    return qf


def dicke():
    from qrisp import QuantumVariable, dicke_state, x

    qv = QuantumVariable(6)
    for i in range(3, 6):
        x(qv[i])
    dicke_state(qv, 3)
    return qv


# The next four are the programs of `qrisp_tutorials.py`, which is under Qrisp's licence. They
# return the quantum session where the others return their output variable.
def counting():
    import qrisp_tutorials as t
    return t.counting()[0]


def shor15():
    import qrisp_tutorials as t
    return t._order_finding(7, 15)


def shor15_gidney():
    import qrisp_tutorials as t
    from qrisp import gidney_adder
    return t._order_finding(7, 15, gidney_adder)


def hhl():
    import qrisp_tutorials as t
    return t.hhl()[0]


def _pair(n):
    from qrisp import QuantumFloat, h
    a, b = QuantumFloat(n), QuantumFloat(n)
    h(a)
    h(b)
    return a, b


def _less(n):
    a, b = _pair(n)
    return a < b


def lt3():
    return _less(3)


def lt5():
    return _less(5)


def eq_const4():
    from qrisp import QuantumFloat, h
    a = QuantumFloat(4)
    h(a)
    return a == 5


def _iadd(n):
    a, b = _pair(n)
    a += b
    return a


def iadd3():
    return _iadd(3)


def iadd5():
    return _iadd(5)


def iadd8():
    return _iadd(8)


def add4():
    a, b = _pair(4)
    return a + b


def _mul(n):
    a, b = _pair(n)
    return a * b


def mul2():
    return _mul(2)


def mul3():
    return _mul(3)


def mul4():
    return _mul(4)


def _gidney(n):
    from qrisp import gidney_adder
    a, b = _pair(n)
    gidney_adder(a, b)
    return b


def gidney3():
    return _gidney(3)


def gidney5():
    return _gidney(5)


STATIC = {
    "QFT": [qft4, qft8], "phase estimation": [qpe], "QAOA": [qaoa_maxcut],
    "VQE": [vqe_heisenberg], "Grover": [grover], "Dicke": [dicke], "counting": [counting],
    "order finding": [shor15, shor15_gidney], "HHL": [hhl],
    "comparison": [lt3, lt5, eq_const4], "addition": [iadd3, iadd5, iadd8, add4],
    "multiplication": [mul2, mul3, mul4], "Gidney adder": [gidney3, gidney5],
}
COMPILE_KW = {"shor15_gidney": {"compile_mcm": True}}


def programs():
    """name -> (family, function, whether it returns measured bits)."""
    out = {f.__name__: (fam, f, False) for fam, fs in STATIC.items() for f in fs}
    import qrisp_jasp_diff as d
    out.update({n: ("diff static", f, False) for n, f in d.PROGRAMS.items()})
    out.update({n: ("diff dynamic", f, True) for n, f in d.DYN_PROGRAMS.items()})
    return out


# --------------------------------------------------------------------------- counting

def events(qc, qmap=None):
    """The gates of `qc` in program order as (kind, wires): kind is cx, t, arb (an arbitrary
    rotation), clifford or touch (a measurement or reset); the bodies of branches and loops are
    entered once each. `qmap` sends the qubits of `qc` to the wires of the outermost circuit."""
    from hw_metrics import angle_class
    for ins in qc.data:
        op = ins.operation
        if op.name in ("barrier", "global_phase"):
            continue
        wires = [qc.find_bit(q).index for q in ins.qubits]
        if qmap is not None:
            wires = [qmap[w] for w in wires]
        if op.name in ("measure", "reset"):
            yield ("touch", wires)
        elif hasattr(op, "blocks"):
            for b in op.blocks:
                yield from events(b, wires)
        elif op.name == "cx":
            yield ("cx", wires)
        elif op.name in ("rx", "ry", "rz", "p"):
            cls = angle_class(float(op.params[0]))
            yield ("clifford" if cls == "clifford" else "t" if cls == "t" else "arb", wires)
        else:
            raise ValueError("unexpected gate " + op.name)


def lowered(qc):
    from hw_metrics import bare
    from qiskit import transpile
    from qrisp_compare import BASIS
    return transpile(bare(qc), basis_gates=BASIS, optimization_level=0)


def profile(evs, n):
    """T depth: the layers of non-Clifford gates (T gates and arbitrary rotations), each gate
    placed as early as the qubits it touches allow; Clifford gates carry the depth across
    qubits, a measurement or reset touches no layer. Peak live qubits: a qubit is live from
    its first gate (or measurement) to its last, in program order."""
    depth, first, last = [0] * n, [None] * n, [0] * n
    for i, (kind, ws) in enumerate(evs):
        for w in ws:
            if first[w] is None:
                first[w] = i
            last[w] = i
        if kind == "touch":
            continue
        d = max(depth[w] for w in ws) + (kind in ("t", "arb"))
        for w in ws:
            depth[w] = d
    delta = [0] * (len(evs) + 1)
    for w in range(n):
        if first[w] is not None:
            delta[first[w]] += 1
            delta[last[w] + 1] -= 1
    live = cur = 0
    for x in delta:
        cur += x
        live = max(live, cur)
    return max(depth, default=0), live


def figures(evs, qubits):
    acc = collections.Counter(k for k, _ in evs)
    t_est = acc["t"] + T_ARB * acc["arb"]
    t_depth, live = profile(evs, qubits)
    return {"qubits": qubits, "t": acc["t"], "rotations": acc["arb"], "t_est": t_est,
            "cx": acc["cx"], "t_depth": t_depth, "qubits_live": live,
            "vol_t": qubits * t_est, "vol_depth": qubits * t_depth,
            "vol_t_live": live * t_est, "vol_depth_live": live * t_depth}


def circuit_figures(qc):
    return figures(list(events(lowered(qc))), qc.num_qubits)


def qrisp_to_qiskit(qc):
    from catq.qrisp_adapter import QRISP_KEEP, unroll
    return unroll(qc.transpile(transpile_predicate=lambda op: op.name not in QRISP_KEEP).to_qiskit())


def gate_of(name, params):
    from qiskit.circuit.library import get_standard_gate_name_mapping
    alias = {"t_dg": "tdg", "s_dg": "sdg", "sx_dg": "sxdg"}
    g = get_standard_gate_name_mapping().get(alias.get(name, name))
    if g is None:
        raise ValueError(f"reader of this script has no gate {name}")
    return g.base_class(*params)


def circuit_of_flat(text):
    from qiskit import QuantumCircuit
    lines = text.strip().splitlines()
    qc = QuantumCircuit(int(lines[0].split()[1]))
    for ln in lines[1:]:
        head, _, tail = ln.partition(";")
        name, *ws = head.split()
        params = [float(Fraction(q)) for q in tail.split()]
        if name == "gphase":  # a global phase, listed with the wire it was written on
            qc.global_phase += params[0]
            continue
        qc.append(gate_of(name, params), [int(w) for w in ws])
    return qc


def printed_gate(name):
    """The Qiskit gate of a gate name of the OpenQASM 3 text of `jasp-dyn`."""
    import qrisp_jasp_diff as d
    base, _, rest = name.partition("(")
    return gate_of(base, [d.angle(a) for a in rest[:-1].split(",")] if rest else [])


def apply_printed(state, name, wires):
    import numpy as np
    from qiskit.quantum_info import Operator
    k = len(wires)
    m = Operator(printed_gate(name)).data.reshape((2,) * (2 * k))
    axes = list(reversed(wires))
    out = np.tensordot(m, state, axes=(list(range(k, 2 * k)), axes))
    return np.moveaxis(out, list(range(k)), axes)


def dyn_figures(text):
    from qiskit import QuantumCircuit
    import qrisp_jasp_diff as d
    lines = text.strip().splitlines()
    used = None
    if lines and lines[0].startswith("qubits "):
        used = int(lines[0].split()[1])
        lines = lines[1:]
    n = int(lines[3][len("qubit["):lines[3].index("]")])
    stmts, end = d.parse_block(lines, 5)
    if end != len(lines):
        raise ValueError(f"unparsed line: {lines[end]}")
    memo, evs = {}, []

    def walk(ss):
        for st in ss:
            if st[0] == "gate":
                key = (st[1], len(st[2]))
                if key not in memo:
                    qc = QuantumCircuit(key[1])
                    qc.append(printed_gate(st[1]), range(key[1]))
                    memo[key] = list(events(lowered(qc)))
                evs.extend((k, [st[2][w] for w in ws]) for k, ws in memo[key])
            elif st[0] in ("measure", "reset"):
                evs.append(("touch", [st[1]]))
            elif st[0] == "if":  # both branches, one after the other: an upper bound
                walk(st[2])
                walk(st[3])
            elif st[0] == "while":
                walk(st[2])

    walk(stmts)
    return figures(evs, n if used is None else used)


# --------------------------------------------------------------------------- checks

def unitary_deviation(a, b):
    """Largest entry deviation up to a global phase: operators up to 8 qubits, else the images
    of |0..0> and two random states under one common phase."""
    import numpy as np
    from qiskit.quantum_info import Operator, Statevector, random_statevector
    if a.num_qubits <= 8:
        x, y = Operator(a).data, Operator(b).data
    else:
        vs = [Statevector.from_int(0, 2 ** a.num_qubits)] + [
            Statevector(random_statevector(2 ** a.num_qubits, seed=s)) for s in (1, 2)]
        x = np.array([v.evolve(a).data for v in vs])
        y = np.array([v.evolve(b).data for v in vs])
    k = np.argmax(np.abs(y))
    ph = x.flat[k] / y.flat[k]
    ph /= abs(ph)
    return float(np.max(np.abs(x - ph * y)))


def probabilities(qc):
    import numpy as np
    from qiskit.quantum_info import Statevector
    p = np.abs(Statevector.from_int(0, 2 ** qc.num_qubits).evolve(qc).data) ** 2
    return np.sort(p[p > 1e-10])


def static_relation(flat, static):
    """How the flat gate list relates to Qrisp's static circuit, strongest agreement first. The
    two number their wires independently, so only a failure of the last comparison shows that
    they are different computations."""
    import numpy as np
    from qiskit.quantum_info import Statevector
    if static is None or static.num_clbits or max(static.num_qubits, flat.num_qubits) > CHECK_MAX:
        return "static: not compared"
    if static.num_qubits == flat.num_qubits:
        if unitary_deviation(flat, static) < 1e-8:
            return "static: same unitary"
        zero = Statevector.from_int(0, 2 ** flat.num_qubits)
        x, y = zero.evolve(flat).data, zero.evolve(static).data
        if abs(abs(np.vdot(x, y)) - 1) < 1e-8:
            return "static: same output state"
    a, b = probabilities(flat), probabilities(static)
    if len(a) == len(b) and np.max(np.abs(a - b)) < 1e-8:
        return "static: same sorted output probabilities"
    return f"static: output probabilities differ ({len(a)} vs {len(b)} outcomes)"


# --------------------------------------------------------------------------- refusals

# the MLIR operations `catq.jasp_export` translates, besides `jasp.*`
EXPORTED = {"func.func", "func.call", "func.return", "builtin.module", "scf.while", "scf.if",
            "scf.index_switch", "scf.yield", "scf.condition", "stablehlo.constant", "arith.constant",
            "stablehlo.compare", "arith.cmpi", "stablehlo.select", "stablehlo.clamp",
            "stablehlo.convert", "tensor.extract", "arith.index_cast"}


def unsupported_operations(mlir):
    """All operation names of the module that the exporter has no case for."""
    from catq.jasp_export import _BINARY, _UNARY
    names = set()
    for op in mlir.walk():
        n = op.attributes["op_name__"].data if op.name == "builtin.unregistered" else op.name
        if n not in EXPORTED and n not in _BINARY and n not in _UNARY and not n.startswith("jasp."):
            names.add(n)
    return sorted(names)


def contains_allocation(funcs, ops, depth=0):
    for o in json_ops(ops):
        if o["op"] == "createQubits":
            return True
        if o["op"] == "call" and depth < 20 and contains_allocation(funcs, funcs[o["callee"]]["ops"], depth + 1):
            return True
    return False


def json_ops(x):
    if isinstance(x, dict):
        if "op" in x:
            yield x
        for v in x.values():
            yield from json_ops(v)
    elif isinstance(x, list):
        for v in x:
            yield from json_ops(v)


def origins(ops, value):
    """What the SSA value `value` of the block `ops` is computed from."""
    for o in ops:
        outs = [o.get("out")] + list(o.get("outs", []))
        if value in outs:
            if o["op"] == "scalar":
                return set().union(set(), *(origins(ops, a) for a in o["args"]))
            return {{"measure": "a measurement", "getSize": "a register size",
                     "constInt": "a constant"}.get(o["op"], "the result of " + o["op"])}
    return {"a parameter of the enclosing block"}


def first_refused(exe, js):
    """The first operation at which `jasp-dyn` refuses: the shortest refused prefix of the entry
    function, entering the callee when that operation is a call."""
    funcs = {f["name"]: f for f in js["funcs"]}

    def accepted(module):
        return run_exe(exe, module)[0].returncode == 0

    def search(ops, wrap, path, depth):
        j = next((j for j in range(len(ops) + 1) if not accepted(wrap(ops[:j], []))), None)
        if j is None:
            return "every prefix is accepted; the refusal is in the results or the emission"
        if j == 0:
            return "the empty prefix is refused"
        op = ops[j - 1]
        kind = op["op"]
        if kind == "call" and depth < 20:
            callee = funcs[op["callee"]]
            probe = f"probe{depth}"

            def inner(body, extra, op=op, callee=callee, probe=probe, head=ops[:j - 1]):
                new = {**callee, "name": probe, "ops": body, "results": []}
                call = {**op, "callee": probe, "outs": []}
                return wrap(head + [call], extra + [new])

            return search(callee["ops"], inner, path + [op["callee"]], depth + 1)
        what = kind
        if kind == "gate":
            what += " " + op["name"]
        elif kind == "scalar":
            what += " " + " ".join(str(v) for v in op["f"].values())
        elif kind in ("while", "if", "switch"):
            what += (" whose body allocates qubits" if contains_allocation(funcs, [op])
                     else " (no allocation in its body)")
            if kind == "if":
                what += f", condition computed from {' and '.join(sorted(origins(ops, op['cond'])))}"
        return what + (" in " + " > ".join(path) if path else " in the entry function")

    def wrap_entry(body, extra):
        out = []
        for f in js["funcs"]:
            if f["name"] == js["entry"]:
                # probe copies come before their callers, innermost first
                out += extra
                out.append({**f, "ops": body, "results": []})
            else:
                out.append(f)
        return {"funcs": out, "entry": js["entry"]}

    return search(funcs[js["entry"]]["ops"], wrap_entry, [], 0)


# --------------------------------------------------------------------------- one program

def emit(kind, obj):
    sys.__stdout__.write(kind + " " + json.dumps(obj) + "\n")
    sys.__stdout__.flush()


def reason(e):
    return f"{type(e).__name__}: {' '.join(str(e).split())}"[:240]


class TimeLimit(BaseException):
    pass


def limited(thunk):
    """`thunk()` under QRISP_TIMEOUT seconds: Qrisp's static run and `to_qc` do not return on a
    loop with a measured guard."""
    def alarm(*_):
        raise TimeLimit()

    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(QRISP_TIMEOUT)
    try:
        return thunk()
    finally:
        signal.alarm(0)


def static_circuit(name, f, measuring):
    """The Qrisp circuit of the static run, as a Qiskit circuit."""
    from qiskit import QuantumCircuit
    from qrisp import QuantumSession, QuantumVariable
    made = []
    init = QuantumVariable.__init__

    def record(self, *a, **k):
        init(self, *a, **k)
        made.append(self)

    QuantumVariable.__init__ = record
    try:
        res = f()
    finally:
        QuantumVariable.__init__ = init
    if not measuring and res is not None:
        session = res if isinstance(res, QuantumSession) else res.qs
        return qrisp_to_qiskit(session.compile(**COMPILE_KW.get(name, {})))
    sessions = []
    for v in made:
        if all(v.qs is not s for s in sessions):
            sessions.append(v.qs)
    parts = [qrisp_to_qiskit(s.compile()) for s in sessions]
    if len(parts) == 1:
        return parts[0]
    out = QuantumCircuit(sum(q.num_qubits for q in parts), sum(q.num_clbits for q in parts))
    i = j = 0
    for q in parts:
        out.compose(q, range(i, i + q.num_qubits), range(j, j + q.num_clbits), inplace=True)
        i, j = i + q.num_qubits, j + q.num_clbits
    return out


def run_exe(path, js):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(js, fh)
    try:
        t0 = time.perf_counter()
        flags = DYN_FLAGS if Path(path).name == "jasp-dyn" else []
        out = subprocess.run([path, *flags, fh.name], capture_output=True, text=True)
        return out, (time.perf_counter() - t0) * 1e3
    finally:
        os.unlink(fh.name)


def exe_error(out):
    msg = " ".join((out.stdout.strip() or out.stderr.strip()).split())[:160]
    return msg or f"exit code {out.returncode}"


def dyn_check(exe_dir, f, measuring):
    """Distribution of the `jasp-dyn` program against Qrisp's simulator."""
    import qrisp_jasp_diff as d
    from catq.jasp_export import module_json
    from qrisp import measure
    from qrisp.jasp import jaspify, make_jaspr
    if measuring:
        g = f
    else:
        def g():
            v = f()
            return tuple(measure(v[i]) for i in range(v.size))
    out, _ = run_exe(str(exe_dir / "jasp-dyn"), module_json(make_jaspr(g)().to_mlir()))
    if out.returncode != 0:
        return "unchecked: measured variant refused " + exe_error(out)
    n = int(next(l for l in out.stdout.splitlines() if l.startswith("qubit[")).split("[")[1].split("]")[0])
    if n > CHECK_MAX:
        return f"unchecked ({n} qubits)"
    d.apply_gate = apply_printed
    ours = d.distribution(out.stdout, False)
    sample = jaspify(g)
    freq = collections.Counter()
    with contextlib.redirect_stderr(io.StringIO()):
        with contextlib.redirect_stdout(io.StringIO()):
            for _ in range(SHOTS):
                res = sample()
                freq[tuple(int(b) for b in (res if isinstance(res, tuple) else (res,)))] += 1
    keys = ours.keys() | freq.keys()
    if len({len(k) for k in keys}) != 1:
        return "unchecked: result lengths differ"
    tv = sum(abs(ours.get(k, 0.0) - freq.get(k, 0) / SHOTS) for k in keys) / 2
    # expected total variation of an empirical distribution on K outcomes is about sqrt(K / (2 pi N))
    bound = 0.08 + 0.5 * (len(ours) / SHOTS) ** 0.5
    return f"{'ok' if tv < bound else 'MISMATCH'}: distribution, tv {tv:.3f} (limit {bound:.3f}, {SHOTS} shots)"


def one(name, exe_dir, catq):
    import numpy as np
    from catq import VerifiedCompiler
    from catq.compiler import ServerCrash
    from catq.jasp_export import module_json
    from qiskit import QuantumCircuit
    from qrisp import QuantumVariable, h
    from qrisp.jasp import make_jaspr
    family, f, measuring = programs()[name]

    def row(variant, status="ok", **kw):
        emit("ROW", {"program": name, "family": family, "variant": variant, "status": status, **kw})

    # untimed warm-up of Qrisp, jax and Qiskit
    def warm():
        h(QuantumVariable(1))
    make_jaspr(warm)().to_mlir()
    lowered(QuantumCircuit(1))
    v = QuantumVariable(1)
    h(v)
    v.qs.compile()

    static = None
    try:
        t0 = time.perf_counter()
        static = limited(lambda: static_circuit(name, f, measuring))
        dt = (time.perf_counter() - t0) * 1e3
        row("qrisp", time_ms=round(dt), **circuit_figures(static))
    except TimeLimit:
        row("qrisp", "qrisp failed", detail=f"not finished after {QRISP_TIMEOUT} s")
    except Exception as e:
        row("qrisp", "qrisp failed", detail=reason(e))

    if measuring:
        main = f
    else:
        def main():
            f()
    try:
        t0 = time.perf_counter()
        jaspr = make_jaspr(main)()
        mlir = jaspr.to_mlir()
        t_trace = (time.perf_counter() - t0) * 1e3
    except Exception as e:
        row("ours", "not traceable by Qrisp", detail=reason(e))
        return
    jqc = None
    try:
        t0 = time.perf_counter()
        qc = limited(jaspr.to_qc)
        qc = qc[-1] if isinstance(qc, tuple) else qc
        jqc = qrisp_to_qiskit(qc)
        dt = (time.perf_counter() - t0) * 1e3
        row("qrisp_jasp", time_ms=round(t_trace + dt), **circuit_figures(jqc))
    except TimeLimit:
        row("qrisp_jasp", "to_qc failed", detail=f"not finished after {QRISP_TIMEOUT} s")
    except Exception as e:
        row("qrisp_jasp", "to_qc failed", detail=reason(e))
    try:
        t0 = time.perf_counter()
        js = module_json(mlir)
        t_export = (time.perf_counter() - t0) * 1e3
    except Exception as e:
        row("ours", "refused: export", detail=f"{reason(e)}; all unsupported: {', '.join(unsupported_operations(mlir))}")
        return

    out, t_exe = run_exe(str(exe_dir / "jasp-flatten"), js)
    if out.returncode == 0:
        try:
            flat = circuit_of_flat(out.stdout)
            flat_fig = circuit_figures(flat)
        except Exception as e:
            row("ours", "script cannot read the output", detail=reason(e))
            return
        front = t_trace + t_export + t_exe
        check = f"unchecked ({flat.num_qubits} qubits)"
        if flat.num_qubits <= CHECK_MAX:
            try:
                if jqc is not None and jqc.num_qubits == flat.num_qubits \
                        and all(i.operation.name not in ("measure", "reset") for i in jqc.data):
                    dev = unitary_deviation(flat, jqc)
                    check = f"{'ok' if dev < 1e-8 else 'MISMATCH'}: unitary against to_qc, {dev:.1e}"
                elif static is not None and static.num_qubits <= CHECK_MAX and not static.num_clbits:
                    a, b = probabilities(flat), probabilities(static)
                    same = len(a) == len(b) and np.max(np.abs(a - b)) < 1e-8
                    check = ("ok (weak): sorted probabilities against static" if same
                             else f"DIFFER (weak): sorted probabilities against static, {len(a)} vs {len(b)}")
                else:
                    check = "unchecked: no comparable Qrisp circuit"
            except Exception as e:
                check = "unchecked: " + reason(e)
        try:
            relation = static_relation(flat, static)
        except Exception as e:
            relation = "static: not compared, " + reason(e)
        row("ours_flat", time_ms=round(front), check=check, detail=relation, **flat_fig)
        vc = VerifiedCompiler(level="2r", permutation="layout", catq_compile=str(catq))
        vc.level = "2r --cost t"
        # the server inherits standard error; keep it for the report of a crash
        log = tempfile.TemporaryFile("w+")
        saved = os.dup(2)
        os.dup2(log.fileno(), 2)
        try:
            warmqc = QuantumCircuit(2)
            warmqc.h(0)
            warmqc.cx(0, 1)
            with contextlib.suppress(ServerCrash):  # the reason is in `vc.last_report`
                vc.compile(warmqc)
                t0 = time.perf_counter()
                res = vc.compile(flat)
                t_catq = (time.perf_counter() - t0) * 1e3
            if not vc.last_report.optimized:
                log.seek(0)
                row("ours", "refused: catq-compile",
                    detail=f"{' '.join(vc.last_report.reason.split())[:200]}; "
                           f"stderr: {' '.join(log.read().split())[-200:]}")
                return
            check2 = check
            if flat.num_qubits <= CHECK_MAX:
                from qrisp_compare import deviation
                dev = deviation(flat, res, 10)
                if dev >= 1e-7:
                    check2 = f"MISMATCH: catq-compile output against flat list, {dev:.1e}"
                else:
                    check2 = f"{check}; catq {dev:.1e}"
            row("ours", time_ms=round(front + t_catq), check=check2,
                detail=f"route flatten; trace+export {t_trace + t_export:.0f} ms, jasp-flatten {t_exe:.0f} ms, catq {t_catq:.0f} ms",
                **circuit_figures(res))
            # what jasp-dyn gives on the same program (it reuses released qubits by default)
            dout, dms = run_exe(str(exe_dir / "jasp-dyn"), js)
            if dout.returncode == 0:
                with contextlib.suppress(Exception):
                    row("ours_dyn", time_ms=round(dms), detail="jasp-dyn on a program of the flatten route",
                        **dyn_figures(dout.stdout))
            else:
                row("ours_dyn", "refused: executable", detail=exe_error(dout))
        finally:
            os.dup2(saved, 2)
            vc.close()
        return

    flat_error = exe_error(out)
    out, t_exe = run_exe(str(exe_dir / "jasp-dyn"), js)
    if out.returncode != 0:
        dyn_error = exe_error(out)
        try:
            where = first_refused(str(exe_dir / "jasp-dyn"), js)
        except Exception as e:
            where = "not located: " + reason(e)
        row("ours", "refused: executable",
            detail=f"jasp-flatten: {flat_error}; jasp-dyn: {dyn_error}; first refused: {where}")
        return
    try:
        fig = dyn_figures(out.stdout)
    except Exception as e:
        row("ours", "script cannot read the output", detail=reason(e))
        return
    base = dict(time_ms=round(t_trace + t_export + t_exe),
                detail=f"route dyn; trace+export {t_trace + t_export:.0f} ms, jasp-dyn {t_exe:.0f} ms; jasp-flatten: {flat_error}", **fig)
    row("ours", check="pending", **base)
    try:
        check = dyn_check(exe_dir, f, measuring) if fig["qubits"] <= CHECK_MAX \
            else f"unchecked ({fig['qubits']} qubits)"
    except Exception as e:
        check = "unchecked: " + reason(e)
    row("ours", check=check, **base)


# --------------------------------------------------------------------------- summary

FAMILY = {"QFT": "library", "phase estimation": "library", "QAOA": "library", "VQE": "library",
          "Grover": "library", "Dicke": "library", "counting": "library", "order finding": "library",
          "HHL": "library", "comparison": "arithmetic", "addition": "arithmetic",
          "Gidney adder": "arithmetic", "multiplication": "multiplication",
          "diff static": "differential static", "diff dynamic": "dynamic"}
GROUPS = [("static", "qrisp"), ("to_qc", "qrisp_jasp"), ("ours", "ours")]


def read_rows(path):
    rows = {}
    for ln in Path(path).read_text().splitlines():
        if ln.startswith("TSV\t"):
            ln = ln[4:]
        elif ln.startswith("#"):
            continue
        f = ln.split("\t")
        if f[0] == "program":
            head = f
            continue
        r = dict(zip(head, f))
        if r["status"] == "ok":
            rows.setdefault(r["program"], {"family": r["family"]})[r["variant"]] = r
    return rows


def metric(r, key):
    return int(r[key]) if r is not None and r.get(key, "-") not in ("-", "") else None


def geomean(xs):
    import math
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def order(vals):
    """Names by ascending value, `=` between equal values; smaller is better."""
    named = sorted((v, n) for n, v in vals.items() if v is not None)
    out = ""
    for i, (v, n) in enumerate(named):
        out += n if i == 0 else (" = " if v == named[i - 1][0] else " < ") + n
    return out


def summarise(path):
    rows = read_rows(path)
    def get(p, g, key):
        return metric(rows[p].get(dict(GROUPS)[g]), key)
    print("### Ranking per program (smaller is better)\n")
    print("| program | family | vol static | vol to_qc | vol ours | vol ours live | by volume | by estimated T alone |")
    print("|---|---|---|---|---|---|---|---|")
    for p, r in rows.items():
        if r.get("ours") is None:
            continue
        v = {g: get(p, g, "vol_t") for g, _ in GROUPS}
        tt = {g: get(p, g, "t_est") for g, _ in GROUPS}
        live = get(p, "ours", "vol_t_live")
        show = lambda x: "-" if x is None else x
        print(f"| {p} | {FAMILY.get(r['family'], r['family'])} | {show(v['static'])} | {show(v['to_qc'])} | "
              f"{show(v['ours'])} | {show(live)} | {order(v)} | {order(tt)} |")
    fams = []
    for r in rows.values():
        f = FAMILY.get(r["family"], r["family"])
        if f not in fams:
            fams.append(f)
    ratios = {}
    for title, key, live in [("qubits x estimated T", "vol_t", False),
                             ("qubits x estimated T, ours at peak live qubits", "vol_t", True),
                             ("qubits x T depth", "vol_depth", False),
                             ("qubits x T depth, ours at peak live qubits", "vol_depth", True),
                             ("estimated T alone", "t_est", False)]:
        print(f"\n### Geometric mean of ours / Qrisp per family: {title}\n")
        print("| family | n static | ours / static | n to_qc | ours / to_qc |")
        print("|---|---|---|---|---|")
        for f in fams:
            cells = [f]
            for g in ("static", "to_qc"):
                rs = []
                for p, r in rows.items():
                    if FAMILY.get(r["family"], r["family"]) != f or r.get("ours") is None:
                        continue
                    o = metric(r["ours"], key + "_live" if live and key != "t_est" else key)
                    q = get(p, g, key)
                    if o and q:
                        rs.append((o / q, p))
                        if key == "vol_t" and not live:
                            ratios.setdefault(g, []).append((o / q, p))
                cells += [str(len(rs)), f"{geomean([x for x, _ in rs]):.3g}" if rs else "-"]
            print("| " + " | ".join(cells) + " |")
    for g, rs in ratios.items():
        rs.sort()
        fmt = lambda xs: ", ".join(f"{p} {x:.3g}" for x, p in xs)
        print(f"\nOurs / {g}, qubits x estimated T: best three {fmt(rs[:3])}; worst three {fmt(rs[-3:][::-1])}.")

# --------------------------------------------------------------------------- driver

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--exe-dir", help="directory of jasp-flatten and jasp-dyn")
    ap.add_argument("--summary", help="result file to summarise instead of running")
    ap.add_argument("--one", help=argparse.SUPPRESS)
    ap.add_argument("--timeout", type=int, default=TIMEOUT)
    ap.add_argument("names", nargs="*")
    args = ap.parse_args()
    if args.summary:
        summarise(args.summary)
        return
    if not args.exe_dir:
        ap.error("--exe-dir is required")
    inherited = int(os.environ.get("LEAN_NUM_THREADS") or LEAN_THREADS)
    os.environ["LEAN_NUM_THREADS"] = str(min(inherited, LEAN_THREADS))
    exe_dir = Path(args.exe_dir).resolve()
    catq = next((p for p in (exe_dir / "catq-compile", ROOT / ".lake" / "build" / "bin" / "catq-compile")
                 if p.exists()), None)
    exes = [exe_dir / "jasp-flatten", exe_dir / "jasp-dyn"]
    if catq is None or not all(p.exists() for p in exes):
        sys.exit("missing executable: " + ", ".join(str(p.name) for p in exes + ([catq] if catq else []) if not p.exists())
                 + ("" if catq else " catq-compile"))
    if args.one:
        one(args.one, exe_dir, catq)
        return
    for p in exes + [catq]:
        where = "exe-dir" if p.parent == exe_dir else "compiler tree"
        print(f"# {p.name} ({where}), modified {time.strftime('%Y-%m-%d %H:%M', time.localtime(p.stat().st_mtime))}")
    from importlib.metadata import version
    print(f"# qrisp {version('qrisp')}, qiskit {version('qiskit')}; load average {os.getloadavg()[0]:.2f}; "
          f"{time.strftime('%Y-%m-%d %H:%M %Z')}")
    print("TSV\t" + "\t".join(HEAD), flush=True)
    for name in args.names or list(programs()):
        proc = subprocess.Popen(
            [sys.executable, "-I", __file__, "--exe-dir", str(exe_dir), "--one", name],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
        failure = None
        try:
            so, se = proc.communicate(timeout=args.timeout)
            if proc.returncode != 0:
                failure = f"process exit {proc.returncode}: {' '.join(se.strip().splitlines()[-3:])[:240]}"
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            so, se = proc.communicate()
            failure = f"timeout {args.timeout} s"
        rows = {}
        for ln in so.splitlines():
            if ln.startswith("ROW "):
                r = json.loads(ln[4:])
                rows[r["variant"]] = r
        if failure:
            if "ours" in rows:
                rows["ours"]["check"] = "unchecked: " + failure
            else:
                rows["ours"] = {"program": name, "family": programs()[name][0], "variant": "ours",
                                "status": "not finished", "detail": failure}
        for r in rows.values():
            print("TSV\t" + "\t".join(str(r.get(k, "-")).replace("\t", " ") for k in HEAD), flush=True)


if __name__ == "__main__":
    main()
