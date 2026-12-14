"""Jasp programs as JSON for the Lean side (`CatCrypt.Quantum.JaspDialect`).

`module_json(module, name="main")` takes the xDSL module that `Jaspr.to_mlir()` returns and
writes the entry function and the functions it reaches as the JSON of `Jasp.Module`:
`{"funcs": [{"name": f, "args": [ids], "ops": [{"op": ...}], "results": [ids]}], "entry": name}`,
each function after the functions it calls. A `func.call` is the operation
`{"op": "call", "outs": [ids], "callee": f, "args": [ids]}`. The SSA values of each function are
numbered in order of appearance; the constructor name of an operation is lower camel case and its
fields are named as in the Lean constructor. An operation that the fragment does not have, a call
of a function without a body and a recursive call raise `ValueError`. The gates `sx` and `sx_dg`
are exported only when the installed Qrisp gives them distinct names (`sx_names_distinct`).
"""
from __future__ import annotations

import json
import math
from fractions import Fraction
from typing import Any, Callable

from xdsl.dialects import builtin


# The doubles nearest to rational multiples of π, with the coefficient of π of each. With
# `EXACT_PI` set, the export writes such a double as the exact constant `b·π`, the operation
# `{"op": "constPi", "out": out, "aNum": 0, "aDen": 1, "bNum": b.numerator, "bDen": b.denominator}`
# (`Jasp.Op.constPi`, the constant `a + b·π`); otherwise as the rational `constReal`.
PI_MULTIPLES: dict[float, Fraction] = {math.pi: Fraction(1), 2 * math.pi: Fraction(2)}
EXACT_PI = False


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
        if EXACT_PI and v in PI_MULTIPLES:
            b = PI_MULTIPLES[v]
            return {"op": "constPi", "out": out, "aNum": 0, "aDen": 1,
                    "bNum": b.numerator, "bDen": b.denominator}
        f = Fraction(v)
        return {"op": "constReal", "out": out, "num": f.numerator, "den": f.denominator}
    return {"op": "constInt", "out": out, "v": int(v)}


_GATE_NAMES = {"t_dg": "tdg", "s_dg": "sdg"}
_SX_DISTINCT: bool | None = None


def _sx_gate_names() -> tuple[str, str]:
    """The `gate_type` attributes that `Jaspr.to_mlir()` of the installed Qrisp gives to one-gate
    programs applying `sx` and `sx_dg`."""
    from qrisp import QuantumVariable, make_jaspr, sx, sx_dg

    def name(gate) -> str:
        def prog():
            gate(QuantumVariable(1)[0])
        ops = [op for op in make_jaspr(prog)().to_mlir().walk() if op.name == "jasp.quantum_gate"]
        names = {op.attributes["gate_type"].data for op in ops}
        if len(names) != 1:
            raise ValueError(f"one-gate program with the gate names {sorted(names)}")
        return names.pop()

    return name(sx), name(sx_dg)


def sx_names_distinct() -> bool:
    """Whether the installed Qrisp lowers `sx` and `sx_dg` to the gate names `sx` and `sx_dg`.
    Releases with the defect eclipse-qrisp/Qrisp#1093 lower both to `sx`. The answer is computed
    once; a failure of the probe counts as the defect."""
    global _SX_DISTINCT
    if _SX_DISTINCT is None:
        try:
            _SX_DISTINCT = _sx_gate_names() == ("sx", "sx_dg")
        except Exception:
            _SX_DISTINCT = False
    return _SX_DISTINCT

_CMP = {"EQ": "eq", "NE": "ne", "LT": "lt", "LE": "le", "GT": "gt", "GE": "ge"}
_CMPI = {0: ("signed", "eq"), 1: ("signed", "ne"), 2: ("signed", "lt"), 3: ("signed", "le"),
         4: ("signed", "gt"), 5: ("signed", "ge"), 6: ("unsigned", "lt"), 7: ("unsigned", "le"),
         8: ("unsigned", "gt"), 9: ("unsigned", "ge")}
_CMP_KINDS = {"SIGNED": "signed", "UNSIGNED": "unsigned", "FLOAT": "float"}
_UNARY = {"stablehlo.negate": "neg", "stablehlo.sign": "sign", "stablehlo.abs": "abs",
          "stablehlo.not": "not", "stablehlo.round_nearest_even": "round",
          "stablehlo.floor": "floor", "stablehlo.ceil": "ceil"}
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


def _rank0(v) -> bool:
    """Whether an SSA value is a scalar or a tensor of rank 0."""
    get_shape = getattr(v.type, "get_shape", None)
    return get_shape is None or len(get_shape()) == 0


def _broadcast_scalar(op) -> bool:
    """Whether a `stablehlo.broadcast_in_dim` maps a rank-0 tensor to a rank-0 tensor with empty
    `broadcast_dimensions`, which is the identity."""
    dims = op.properties.get("broadcast_dimensions") or op.attributes.get("broadcast_dimensions")
    empty = dims is None or len(dims.get_values()) == 0
    return empty and len(op.operands) == 1 and _rank0(op.operands[0]) and _rank0(op.results[0])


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
        callee = op.callee.string_value()
        ctx.export(callee)
        return {"op": "call", "outs": [ids(r) for r in op.results], "callee": callee,
                "args": [ids(o) for o in op.operands]}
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
    if n == "stablehlo.broadcast_in_dim":
        if not _broadcast_scalar(op):
            raise ValueError("broadcast_in_dim to a tensor of positive rank is outside the supported fragment")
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
        if name.data in ("sx", "sx_dg") and not sx_names_distinct():
            raise ValueError("gate sx: Qrisp lowers sx_dg to the same name, so the gate is ambiguous")
        return {"op": "gate", "so": res[0], "name": _GATE_NAMES.get(name.data, name.data), "args": opd[:-1], "si": opd[-1]}
    if n == "jasp.reset":
        return {"op": "reset", "so": res[0], "x": opd[0], "si": opd[1]}
    if n == "jasp.measure":
        return {"op": "measure", "out": res[0], "so": res[1], "x": opd[0], "si": opd[1]}
    if n == "jasp.parity":
        return {"op": "parity", "out": res[0], "args": opd,
                "expectation": int(op.attributes["expectation"].value.data)}
    raise ValueError(f"operation outside the supported fragment: {n}")


class _Ctx:
    """The identifiers of one function and the converter of its blocks. `export` adds the
    function of a given name to the module."""

    def __init__(self, export: Callable[[str], None]):
        self.export = export
        self.table: dict[Any, int] = {}

    def ids(self, v) -> int:
        return self.table.setdefault(v, len(self.table))

    def block(self, block) -> tuple[list[dict[str, Any]], list[int]]:
        """The operations of a block and the identifiers of its terminator operands."""
        ops: list[dict[str, Any]] = []
        term: list[int] = []
        for op in block.ops:
            if op.name in ("func.return", "scf.yield", "scf.condition"):
                term = [self.ids(o) for o in op.operands]
            else:
                ops.append(_op_json(op, self.ids, self))
        return ops, term


def module_json(module, name: str = "main") -> dict[str, Any]:
    """The module with entry function `name`: the functions it reaches, callees first."""
    defs = {f.sym_name.data: f for f in module.ops if f.name == "func.func"}
    funcs: list[dict[str, Any]] = []
    active: set[str] = set()
    done: set[str] = set()

    def export(fname: str) -> None:
        if fname in done:
            return
        if fname in active:
            raise ValueError(f"recursive call of the function {fname}")
        fn = defs.get(fname)
        block = None if fn is None else fn.body.blocks.first
        if block is None:
            raise ValueError(f"function without a body: {fname}")
        active.add(fname)
        ctx = _Ctx(export)
        args = [ctx.ids(a) for a in block.args]
        ops, results = ctx.block(block)
        active.remove(fname)
        done.add(fname)
        funcs.append({"name": fname, "args": args, "ops": ops, "results": results})

    export(name)
    return {"funcs": funcs, "entry": name}


def dumps(module, name: str = "main") -> str:
    return json.dumps(module_json(module, name))
