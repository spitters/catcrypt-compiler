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
    if _elem_type(op.results[0]) == "i1":
        return _scalar(out, {"kind": "const", "ty": "i1", "v": int(v != 0)}, [])
    if isinstance(v, float):
        f = Fraction(v)
        return {"op": "constReal", "out": out, "num": f.numerator, "den": f.denominator}
    return {"op": "constInt", "out": out, "v": int(v)}


_GATE_NAMES = {"t_dg": "tdg", "s_dg": "sdg"}
_CMP = {"EQ": "eq", "NE": "ne", "LT": "lt", "LE": "le", "GT": "gt", "GE": "ge"}
_CMPI = {0: ("signed", "eq"), 1: ("signed", "ne"), 2: ("signed", "lt"), 3: ("signed", "le"),
         4: ("signed", "gt"), 5: ("signed", "ge"), 6: ("unsigned", "lt"), 7: ("unsigned", "le"),
         8: ("unsigned", "gt"), 9: ("unsigned", "ge")}
_CMP_KINDS = {"SIGNED": "signed", "UNSIGNED": "unsigned", "FLOAT": "float"}
_UNARY = {"stablehlo.negate": "neg", "stablehlo.sign": "sign", "stablehlo.abs": "abs",
          "stablehlo.not": "not"}
_BINARY = {"stablehlo.add": "add", "arith.addi": "add", "stablehlo.subtract": "sub",
           "arith.subi": "sub", "stablehlo.multiply": "mul", "arith.muli": "mul",
           "stablehlo.divide": "div", "arith.divsi": "div", "stablehlo.remainder": "rem",
           "arith.remsi": "rem", "stablehlo.minimum": "min", "stablehlo.maximum": "max",
           "stablehlo.power": "pow", "stablehlo.shift_left": "shl",
           "stablehlo.shift_right_arithmetic": "shrA", "stablehlo.shift_right_logical": "shrL",
           "stablehlo.and": "and", "arith.andi": "and", "stablehlo.or": "or", "arith.ori": "or",
           "stablehlo.xor": "xor", "arith.xori": "xor"}


def _elem_type(v) -> str:
    """The element type of an SSA value, as the tag of `Jasp.ElemTy`."""
    t = getattr(v.type, "element_type", v.type)
    if isinstance(t, builtin.IndexType):
        return "int"
    name = str(t)
    if name in ("i1", "i32", "i64", "f64"):
        return name
    raise ValueError(f"element type outside the supported fragment: {name}")


def _scalar(out: int, f: dict[str, Any], args: list[int]) -> dict[str, Any]:
    return {"op": "scalar", "out": out, "f": f, "args": args}


def _enum_name(a) -> str:
    """The case name of a StableHLO enum attribute as it prints."""
    return str(a).rsplit(" ", 1)[-1].rstrip(">").upper()


def _cmp_f(op) -> dict[str, Any]:
    """The `ScalarOp` of a comparison: operand type, kind and direction."""
    ty = _elem_type(op.operands[0])
    d = op.properties.get("comparison_direction") or op.attributes.get("comparison_direction")
    if d is None:
        kind, direction = _CMPI[op.properties["predicate"].value.data]
    else:
        direction = _CMP[_enum_name(d)]
        k = op.properties.get("compare_type") or op.attributes.get("compare_type")
        if k is None:
            kind = "float" if ty == "f64" else "signed"
        else:
            kind = _CMP_KINDS.get(_enum_name(k))
            if kind is None:
                raise ValueError(f"comparison kind outside the supported fragment: {k}")
    return {"kind": "cmp", "ty": ty, "cmp": kind, "dir": direction}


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
    if n == "scf.index_switch":
        sel = ids(op.operands[0])
        outs = [ids(r) for r in op.results]
        cases = []
        for v, region in zip(op.cases.get_values(), op.case_regions):
            cops, cyield = ctx.block(region.blocks.first)
            cases.append({"value": int(v), "ops": cops, "yield": cyield})
        dops, dyield = ctx.block(op.default_region.blocks.first)
        return {"op": "switch", "sel": sel, "outs": outs, "cases": cases,
                "default": {"ops": dops, "yield": dyield}}
    res = [ids(r) for r in op.results]
    opd = [ids(o) for o in op.operands]
    if n in ("stablehlo.constant", "arith.constant"):
        return _const(op, ids)
    if n in _BINARY:
        return _scalar(res[0], {"kind": "bin", "ty": _elem_type(op.results[0]), "fn": _BINARY[n]}, opd)
    if n in _UNARY:
        return _scalar(res[0], {"kind": "un", "ty": _elem_type(op.results[0]), "fn": _UNARY[n]}, opd)
    if n in ("stablehlo.compare", "arith.cmpi"):
        return _scalar(res[0], _cmp_f(op), opd)
    if n == "stablehlo.select":
        return _scalar(res[0], {"kind": "select", "ty": _elem_type(op.results[0])}, opd)
    if n == "stablehlo.clamp":
        return _scalar(res[0], {"kind": "clamp", "ty": _elem_type(op.results[0])}, opd)
    if n == "stablehlo.convert":
        return _scalar(res[0], {"kind": "convert", "from": _elem_type(op.operands[0]),
                                "to": _elem_type(op.results[0])}, opd)
    if n in ("tensor.extract", "arith.index_cast"):
        if len(opd) != 1:
            raise ValueError(f"{n} with indices is outside the supported fragment")
        return _scalar(res[0], {"kind": "extract"}, opd)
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
    return [op[k] for k in ("before", "after", "then", "else", "default") if k in op] + op.get("cases", [])


def _all_ops(ops: list[dict[str, Any]]):
    """The operations of a list and of the regions nested in them."""
    for op in ops:
        yield op
        for r in _regions(op):
            yield from _all_ops(r["ops"])


def positive_guards(prog: dict[str, Any]) -> dict[str, Any]:
    """Rewrites each `scf.if` on the negation of a measured bit into the `if` on that bit.

    The lowering of a conditional on a measured bit `m` is `c = (m converted to i32) == 0`, then
    `if c {false branch} else {true branch}`. The result has `if m {true branch} else {false branch}`,
    without the comparison and without a conversion that only fed it. The rewrite applies when `m`
    is the result of a measurement of one qubit and `c` has no other use; every other operation is
    unchanged. The input is not modified.
    """
    prog = json.loads(json.dumps(prog))
    defs: dict[int, dict[str, Any]] = {}
    uses: dict[int, int] = {}
    for op in _all_ops(prog["ops"]):
        if "out" in op:
            defs[op["out"]] = op
        refs = [op[k] for k in ("a", "b", "cond", "x", "sel", "n", "pos", "s", "e", "arr") if k in op]
        refs += op.get("args", []) + op.get("inits", [])
        for r in _regions(op):
            refs += r.get("yield", []) + r.get("forward", []) + ([r["cond"]] if "cond" in r else [])
        for v in refs:
            uses[v] = uses.get(v, 0) + 1
    for v in prog["results"]:
        uses[v] = uses.get(v, 0) + 1

    def kind(d: dict[str, Any] | None) -> str | None:
        return d["f"]["kind"] if d is not None and d["op"] == "scalar" else None

    def source(v: int) -> int:
        """The value that `v` is an extraction or conversion of."""
        while kind(defs.get(v)) in ("extract", "convert"):
            v = defs[v]["args"][0]
        return v

    def measured_bit(v: int) -> bool:
        d = defs.get(v)
        return d is not None and d["op"] == "measure" and defs.get(d["x"], {}).get("op") == "getQubit"

    dead: set[int] = set()
    for op in _all_ops(prog["ops"]):
        if op["op"] != "if":
            continue
        c = defs.get(op["cond"])
        if kind(c) != "cmp" or c["f"]["dir"] != "eq" or uses.get(op["cond"]) != 1:
            continue
        a, b = c["args"]
        zero = defs.get(b, {})
        if zero.get("op") != "constInt" or zero.get("v") != 0 or not measured_bit(source(a)):
            continue
        dead.add(op["cond"])
        op["cond"] = source(a)
        op["then"], op["else"] = op["else"], op["then"]
        # the conversions between the bit and the comparison have no other use
        while kind(defs.get(a)) in ("extract", "convert") and uses.get(a) == 1:
            dead.add(a)
            a = defs[a]["args"][0]

    def prune(ops: list[dict[str, Any]]) -> None:
        ops[:] = [op for op in ops if not (op["op"] == "scalar" and op["out"] in dead)]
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
