"""Jasp programs as JSON for the Lean side (`CatCrypt.Quantum.JaspDialect`).

`prog_json(module, name="main")` takes the xDSL module that `Jaspr.to_mlir()` returns and
writes the entry function as the JSON of `Jasp.Prog`: `{"args": [ids], "ops": [{"op": ...}],
"results": [ids]}`. SSA values are numbered in order of appearance; the constructor name of an
operation is lower camel case and its fields are named as in the Lean constructor. An operation
that the fragment does not have raises `ValueError`.
"""
from __future__ import annotations

import json
from fractions import Fraction
from typing import Any

from xdsl.dialects import builtin


def _const(op, ids):
    attr = op.properties.get("value") or op.attributes.get("value")
    data = list(attr.get_values()) if hasattr(attr, "get_values") else None
    if data is None or len(data) != 1:
        raise ValueError(f"constant of a shape that is not a scalar: {attr}")
    v = data[0]
    out = ids(op.results[0])
    if isinstance(v, float):
        f = Fraction(v)
        return {"op": "constReal", "out": out, "num": f.numerator, "den": f.denominator}
    return {"op": "constInt", "out": out, "v": int(v)}


def _op_json(op, ids) -> dict[str, Any]:
    n = op.attributes["op_name__"].data if op.name == "builtin.unregistered" else op.name
    res = [ids(r) for r in op.results]
    opd = [ids(o) for o in op.operands]
    if n == "stablehlo.constant":
        return _const(op, ids)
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
        return {"op": "gate", "so": res[0], "name": name.data, "args": opd[:-1], "si": opd[-1]}
    if n == "jasp.reset":
        return {"op": "reset", "so": res[0], "x": opd[0], "si": opd[1]}
    if n == "jasp.measure":
        return {"op": "measure", "out": res[0], "so": res[1], "x": opd[0], "si": opd[1]}
    if n == "jasp.parity":
        return {"op": "parity", "out": res[0], "args": opd}
    raise ValueError(f"operation outside the straight-line fragment: {n}")


def prog_json(module, name: str = "main") -> dict[str, Any]:
    fn = next(
        f for f in module.ops
        if f.name == "func.func" and f.sym_name.data == name)
    block = fn.body.blocks.first
    table: dict[Any, int] = {}

    def ids(v):
        return table.setdefault(v, len(table))

    args = [ids(a) for a in block.args]
    ops: list[dict[str, Any]] = []
    results: list[int] = []
    for op in block.ops:
        if op.name == "func.return":
            results = [ids(o) for o in op.operands]
        else:
            ops.append(_op_json(op, ids))
    return {"args": args, "ops": ops, "results": results}


def dumps(module, name: str = "main") -> str:
    return json.dumps(prog_json(module, name))
