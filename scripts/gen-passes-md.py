#!/usr/bin/env python3
"""Generate PASSES.md from PASSES.tsv.

PASSES.tsv is the registry of the compiler's pass modules: every module whose
name marks it as a pass module (the predicate isPassModule of
CatCrypt/Crypto/Optimizer/PassReach.lean, mirrored by scripts/pass-registry-gate.sh)
has one row. PASSES.md is the readable form, grouped by status.

Usage: scripts/gen-passes-md.py [--check]
  --check   exit 1 when PASSES.md differs from what the registry generates.
"""
import csv
import sys
from collections import OrderedDict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TSV = ROOT / "PASSES.tsv"
MD = ROOT / "PASSES.md"

HEAD = """# Pass registry

This file is generated from [PASSES.tsv](PASSES.tsv) by `scripts/gen-passes-md.py`; edit the
registry, not this file.

The registry has one row for every module whose name marks it as a pass module (the predicate
`isPassModule` of [PassReach](CatCrypt/Crypto/Optimizer/PassReach.lean)). A row gives the
module's kind, its status, the definitions the compiler routes reach in it, figures measured and
recorded in its source, and the first sentence of its module docstring.

Kinds: `pass` (a program transformation or analysis), `kernel` (a kernel or the correctness of
its algorithm), `emit` (an emitter that writes kernels), `proof` (theorems about another
module's pass), `support` (machine models, checkers and other infrastructure of passes).

Statuses:

- `on-route(<root>)`: a definition of the module that no other definition of the module uses is
  reached from the route `<root>`.
- `superseded-by(<module>)`: the route performs the transformation through the named module.
- `kernel-producer`: the module produces or proves kernels, or rewrites at the level of kernel
  algorithms; emitters call it, the orchestration routes do not.
- `part-of(<module>)`: the module holds proofs, implementations or checks of the named module.
- `research`: the module is not called by a route and has no counterpart on it.
- `rejected(<reason>)`: the transformation is not admitted, for the reason given.

The routes (roots of the reach computation): `compileA` (the hax compiler), `compileRegion` and
`regionBackF` (the region back half), `frameCompile` (the template producer),
`fieldRegionFront` (the field front), `fieldCom` (the field template), `fieldRows` and
`rows` (the rows of the linked-kernel emitter) and `main` (its command line). The column
*reach* counts, per root, the definitions of the module reached from it; `-` marks a module outside
the import closure of every root.

`lake exe pass-reach PASSES.tsv` recomputes the reach and fails when a pass module has no row,
when a row marked `on-route(<root>)` has no entry definition reached from `<root>`, or when a
module with a reached entry definition is marked otherwise.
"""

SECTIONS = [
    ("on-route", "On a route"),
    ("part-of", "Parts of another module"),
    ("superseded-by", "Superseded on the route"),
    ("rejected", "Rejected"),
    ("research", "Research"),
    ("kernel-producer", "Kernel producers"),
]


def path_of(module):
    return module.replace(".", "/") + ".lean"


def short(module):
    return module.removeprefix("CatCrypt.Crypto.").removeprefix("CatCrypt.")


def cell(text):
    return text.replace("|", "\\|")


def render(rows):
    out = [HEAD]
    counts = OrderedDict((key, 0) for key, _ in SECTIONS)
    for r in rows:
        counts[r["status"].split("(")[0]] += 1
    out.append("| Status | Modules |\n|---|---|")
    for key, n in counts.items():
        out.append(f"| `{key}` | {n} |")
    out.append("")
    for key, title in SECTIONS:
        sel = [r for r in rows if r["status"].split("(")[0] == key]
        if not sel:
            continue
        out.append(f"## {title}\n")
        out.append("| Module | Kind | Status | Reach | Measured | Summary |")
        out.append("|---|---|---|---|---|---|")
        for r in sorted(sel, key=lambda r: (r["status"], r["module"])):
            st = r["status"]
            if "(" in st and st.split("(", 1)[1].startswith("CatCrypt."):
                tgt = st.split("(", 1)[1].rstrip(")")
                st = f"{st.split('(')[0]}([{short(tgt)}]({path_of(tgt)}))"
            else:
                st = f"`{st}`"
            out.append(
                f"| [{short(r['module'])}]({path_of(r['module'])}) | {r['kind']} | {st} "
                f"| {cell(r['reach'])} | {cell(r['measured'])} | {cell(r['summary'])} |")
        out.append("")
    return "\n".join(out)


def main():
    with TSV.open(newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
    text = render(rows)
    if "--check" in sys.argv[1:]:
        if not MD.exists() or MD.read_text() != text:
            print("PASSES.md is out of date: run scripts/gen-passes-md.py", file=sys.stderr)
            return 1
        return 0
    MD.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
