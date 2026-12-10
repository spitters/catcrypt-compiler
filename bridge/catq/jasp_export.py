"""Jasp programs as JSON for the Lean side (`CatCrypt.Quantum.JaspDialect`).

`prog_json(module, name="main")` takes the xDSL module that `Jaspr.to_mlir()` returns and
writes the entry function as the JSON of `Jasp.Prog`: `{"args": [ids], "ops": [{"op": ...}],
"results": [ids]}`. SSA values are numbered in order of appearance; the constructor name of an
operation is lower camel case and its fields are named as in the Lean constructor. An operation
that the fragment does not have raises `ValueError`. `positive_guards` is a separate rewrite of
that JSON for conditionals on measured bits.
"""
from __future__ import annotations

import json
from fractions import Fraction
from typing import Any

from xdsl.dialects import builtin


def _const(op, ids):
    attr = op.properties.get("value")
    if attr is None:
        attr = op.attributes.get("value")
    if isinstance(attr, builtin.IntegerAttr):
        data = [attr.value.data]
    elif hasattr(attr, "get_values"):
        data = list(attr.get_values())
    else:
        data = None
    if data is None or len(data) != 1:
        raise ValueError(f"constant of a shape that is not a scalar: {attr}")
    v = data[0]
    out = ids(op.results[0])
    if isinstance(v, float):
        f = Fraction(v)
        return {"op": "constReal", "out": out, "num": f.numerator, "den": f.denominator}
    return {"op": "constInt", "out": out, "v": int(v)}


_GATE_NAMES = {"t_dg": "tdg", "s_dg": "sdg"}
_CMP = {"EQ": "eq", "NE": "ne", "LT": "lt", "LE": "le", "GT": "gt", "GE": "ge"}
_CMPI = {0: "eq", 1: "ne", 2: "lt", 3: "le", 4: "gt", 5: "ge"}


def _cmp_dir(op) -> str:
    d = op.properties.get("comparison_direction") or op.attributes.get("comparison_direction")
    if d is not None:
        return _CMP[str(d).rsplit(" ", 1)[-1].rstrip(">").upper()]
    p = op.properties["predicate"]
    return _CMPI[p.value.data]


def _op_json(op, ids, ctx) -> dict[str, Any]:
    n = op.attributes["op_name__"].data if op.name == "builtin.unregistered" else op.name
    if n == "func.call":
        raise ValueError("a call is inlined by the block converter")
    if n == "scf.while":
        inits = [ids(o) for o in op.operands]
        before, after = op.before_region.blocks.first, op.after_region.blocks.first
        bargs = [ids(a) for a in before.args]
        bops, term = ctx.block(before)
        aargs = [ids(a) for a in after.args]
        aops, yterm = ctx.block(after)
        return {"op": "while", "outs": [ids(r) for r in op.results], "inits": inits,
                "before": {"args": bargs, "ops": bops, "cond": term[0], "forward": term[1:]},
                "after": {"args": aargs, "ops": aops, "yield": yterm}}
    if n == "scf.if":
        cond = ids(op.operands[0])
        tops, tyield = ctx.block(op.true_region.blocks.first)
        eops, eyield = ctx.block(op.false_region.blocks.first)
        return {"op": "if", "cond": cond, "outs": [ids(r) for r in op.results],
                "then": {"ops": tops, "yield": tyield}, "else": {"ops": eops, "yield": eyield}}
    res = [ids(r) for r in op.results]
    opd = [ids(o) for o in op.operands]
    if n in ("stablehlo.constant", "arith.constant"):
        return _const(op, ids)
    if n in ("stablehlo.add", "arith.addi"):
        return {"op": "add", "out": res[0], "a": opd[0], "b": opd[1]}
    if n in ("stablehlo.subtract", "arith.subi"):
        return {"op": "subtract", "out": res[0], "a": opd[0], "b": opd[1]}
    if n in ("stablehlo.compare", "arith.cmpi"):
        return {"op": "cmp", "out": res[0], "dir": _cmp_dir(op), "a": opd[0], "b": opd[1]}
    if n == "tensor.extract":
        return {"op": "extract", "out": res[0], "a": opd[0]}
    if n == "stablehlo.convert":
        return {"op": "convert", "out": res[0], "a": opd[0]}
    if n == "jasp.create_quantum_kernel":
        return {"op": "createKernel", "st": res[0]}
    if n == "jasp.consume_quantum_kernel":
        return {"op": "consumeKernel", "ok": res[0], "st": opd[0]}
    if n == "jasp.create_qubits":
        return {"op": "createQubits", "arr": res[0], "so": res[1], "n": opd[0], "si": opd[1]}
    if n == "jasp.delete_qubits":
        return {"op": "deleteQubits", "so": res[0], "arr": opd[0], "si": opd[1]}
    if n == "jasp.get_size":
        return {"op": "getSize", "out": res[0], "arr": opd[0]}
    if n == "jasp.get_qubit":
        return {"op": "getQubit", "out": res[0], "arr": opd[0], "pos": opd[1]}
    if n == "jasp.slice":
        return {"op": "slice", "out": res[0], "arr": opd[0], "s": opd[1], "e": opd[2]}
    if n == "jasp.fuse":
        return {"op": "fuse", "out": res[0], "a": opd[0], "b": opd[1]}
    if n == "jasp.quantum_gate":
        name = op.attributes["gate_type"]
        if name.data == "sx":
            raise ValueError("gate sx: Qrisp lowers sx_dg to the same name, so the gate is ambiguous")
        return {"op": "gate", "so": res[0], "name": _GATE_NAMES.get(name.data, name.data), "args": opd[:-1], "si": opd[-1]}
    if n == "jasp.reset":
        return {"op": "reset", "so": res[0], "x": opd[0], "si": opd[1]}
    if n == "jasp.measure":
        return {"op": "measure", "out": res[0], "so": res[1], "x": opd[0], "si": opd[1]}
    if n == "jasp.parity":
        if op.attributes["expectation"].value.data != 0:
            raise ValueError("parity with expectation 1 is outside the supported fragment")
        return {"op": "parity", "out": res[0], "args": opd}
    raise ValueError(f"operation outside the supported fragment: {n}")


class _Ctx:
    """Converts blocks; a call of a private function is inlined with fresh identifiers."""

    def __init__(self, module):
        self.funcs = {f.sym_name.data: f for f in module.ops if f.name == "func.func"}
        self.counter = 0
        self.scopes: list[dict[Any, int]] = [{}]

    def ids(self, v) -> int:
        for t in reversed(self.scopes):
            if v in t:
                return t[v]
        t = self.scopes[-1]
        self.counter += 1
        t[v] = self.counter - 1
        return t[v]

    def block(self, block) -> tuple[list[dict[str, Any]], list[int]]:
        """The operations of a block and the identifiers of its terminator operands."""
        ops: list[dict[str, Any]] = []
        term: list[int] = []
        for op in block.ops:
            if op.name in ("func.return", "scf.yield", "scf.condition"):
                term = [self.ids(o) for o in op.operands]
            elif op.name == "func.call":
                self.inline(op, ops)
            else:
                ops.append(_op_json(op, self.ids, self))
        return ops, term

    def inline(self, op, out: list[dict[str, Any]]) -> None:
        fn = self.funcs[op.callee.string_value()]
        body = fn.body.blocks.first
        local: dict[Any, int] = {a: self.ids(o) for a, o in zip(body.args, op.operands)}
        self.scopes.append(local)
        ops, term = self.block(body)
        out.extend(ops)
        self.scopes.pop()
        # results of the call are the callee's returned identifiers
        for r, t in zip(op.results, term):
            self.scopes[-1][r] = t


def _regions(op: dict[str, Any]) -> list[dict[str, Any]]:
    """The regions of an operation in JSON form."""
    return [op[k] for k in ("before", "after", "then", "else") if k in op]


def _all_ops(ops: list[dict[str, Any]]):
    """The operations of a list and of the regions nested in them."""
    for op in ops:
        yield op
        for r in _regions(op):
            yield from _all_ops(r["ops"])


def positive_guards(prog: dict[str, Any]) -> dict[str, Any]:
    """Rewrites each `scf.if` on the negation of a measured bit into the `if` on that bit.

    The lowering of a conditional on a measured bit `m` is `c = (m converted to i32) == 0`, then
    `if c {false branch} else {true branch}`. The result has `if m {true branch} else {false branch}`
    and no comparison. The rewrite applies when `m` is the result of a measurement of one qubit and
    `c` has no other use; every other operation is unchanged. The input is not modified.
    """
    prog = json.loads(json.dumps(prog))
    defs: dict[int, dict[str, Any]] = {}
    uses: dict[int, int] = {}
    for op in _all_ops(prog["ops"]):
        if op["op"] in ("constInt", "getQubit", "measure", "extract", "convert", "cmp"):
            defs[op["out"]] = op
        refs = [op[k] for k in ("a", "b", "cond", "x") if k in op]
        refs += op.get("args", []) + op.get("inits", [])
        for r in _regions(op):
            refs += r.get("yield", []) + r.get("forward", []) + ([r["cond"]] if "cond" in r else [])
        for v in refs:
            uses[v] = uses.get(v, 0) + 1
    for v in prog["results"]:
        uses[v] = uses.get(v, 0) + 1

    def measured_bit(v: int) -> bool:
        d = defs.get(v)
        while d is not None and d["op"] in ("extract", "convert"):
            d = defs.get(d["a"])
        return d is not None and d["op"] == "measure" and defs.get(d["x"], {}).get("op") == "getQubit"

    dead: set[int] = set()
    for op in _all_ops(prog["ops"]):
        if op["op"] != "if":
            continue
        c = defs.get(op["cond"])
        if c is None or c["op"] != "cmp" or c["dir"] != "eq" or uses.get(op["cond"]) != 1:
            continue
        zero = defs.get(c["b"], {})
        if zero.get("op") != "constInt" or zero.get("v") != 0 or not measured_bit(c["a"]):
            continue
        dead.add(op["cond"])
        op["cond"] = c["a"]
        op["then"], op["else"] = op["else"], op["then"]

    def prune(ops: list[dict[str, Any]]) -> None:
        ops[:] = [op for op in ops if not (op["op"] == "cmp" and op["out"] in dead)]
        for op in ops:
            for r in _regions(op):
                prune(r["ops"])

    prune(prog["ops"])
    return prog


def prog_json(module, name: str = "main") -> dict[str, Any]:
    ctx = _Ctx(module)
    fn = ctx.funcs[name]
    block = fn.body.blocks.first
    args = [ctx.ids(a) for a in block.args]
    ops, results = ctx.block(block)
    return {"args": args, "ops": ops, "results": results}


def dumps(module, name: str = "main") -> str:
    return json.dumps(prog_json(module, name))
