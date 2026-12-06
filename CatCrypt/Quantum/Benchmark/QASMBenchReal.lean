/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.OpenQASMImport
public meta import CatCrypt.Quantum.OpenQASMImport

/-!
# The QASMBench circuits as published, read from their own sources

`Benchmark/QASMBench.lean` carries hand-written stand-ins, described in its own
docstrings as "simplified" and "pedagogical decompositions". They are smaller
than the published circuits — `fredkin` is 8 gates and `adder` 10, against 19
and 23 in the suite's files — so an optimizer measured on them starts from a
circuit already smaller than the benchmark.

These are the circuits themselves. `include_str` reads the `.qasm` files
vendored under `bench/qasm/qasmbench/`, and `OpenQASMImport.importQASM` turns
each into a `Circuit`, so no step of the path is a transcription. The importer
fails on a line it does not recognise rather than dropping it, and the `#guard`s
below pin each gate count against the suite's published number.

Only the entries whose gate set is `{H, X, S, T, T†, CNOT}` are here — the
fragment the ZX front accepts whole. The rest of `small/` uses `u3`, `cu1`,
`ccx` or the `r*` family, which `Gate.Rz` carries as an opaque real.

## Main definitions

* `adder4`, `toffoli3`, `fredkin3`, `grover2`, `hs4`, `qecEn5`,
  `teleportation3`, `deutsch2`, `lpn5`, `iswap2`, `catState4` — the eleven
  circuits, each read from its own `.qasm` source.
* `all` — their published names beside their gate counts.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Benchmark.QASMBenchReal

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.OpenQASMImport

/-- QASMBench `small/adder_n4`. -/
def adder4 : Circuit 4 := importQASM! 4 (include_str "../../../bench/qasm/qasmbench/small/adder_n4.qasm")

/-- QASMBench `small/toffoli_n3`. -/
def toffoli3 : Circuit 3 := importQASM! 3 (include_str "../../../bench/qasm/qasmbench/small/toffoli_n3.qasm")

/-- QASMBench `small/fredkin_n3`. -/
def fredkin3 : Circuit 3 := importQASM! 3 (include_str "../../../bench/qasm/qasmbench/small/fredkin_n3.qasm")

/-- QASMBench `small/grover_n2`. -/
def grover2 : Circuit 2 := importQASM! 2 (include_str "../../../bench/qasm/qasmbench/small/grover_n2.qasm")

/-- QASMBench `small/hs4_n4`. -/
def hs4 : Circuit 4 := importQASM! 4 (include_str "../../../bench/qasm/qasmbench/small/hs4_n4.qasm")

/-- QASMBench `small/qec_en_n5`. -/
def qecEn5 : Circuit 5 := importQASM! 5 (include_str "../../../bench/qasm/qasmbench/small/qec_en_n5.qasm")

/-- QASMBench `small/teleportation_n3`. -/
def teleportation3 : Circuit 3 := importQASM! 3 (include_str "../../../bench/qasm/qasmbench/small/teleportation_n3.qasm")

/-- QASMBench `small/deutsch_n2`. -/
def deutsch2 : Circuit 2 := importQASM! 2 (include_str "../../../bench/qasm/qasmbench/small/deutsch_n2.qasm")

/-- QASMBench `small/lpn_n5`. -/
def lpn5 : Circuit 5 := importQASM! 5 (include_str "../../../bench/qasm/qasmbench/small/lpn_n5.qasm")

/-- QASMBench `small/iswap_n2`. -/
def iswap2 : Circuit 2 := importQASM! 2 (include_str "../../../bench/qasm/qasmbench/small/iswap_n2.qasm")

/-- QASMBench `small/cat_state_n4`. -/
def catState4 : Circuit 4 := importQASM! 4 (include_str "../../../bench/qasm/qasmbench/small/cat_state_n4.qasm")

/-- QASMBench `small/qft_n4`. Its `cu1` gates are expanded by
    `OpenQASMImport.cphaseGates`, so the gate count is the expansion's, not the
    source's six lines. -/
def qft4 : Circuit 4 := importQASM! 4 (include_str "../../../bench/qasm/qasmbench/small/qft_n4.qasm")

/-! ## Gate counts as published

Each is the operation count of the QASM source with barriers and measurements
excluded, which is the count the QASMBench tables report.
A failed import returns the empty circuit, so a `#guard` here catches it. -/

#guard adder4.gateCount = 23
#guard toffoli3.gateCount = 18
#guard fredkin3.gateCount = 19
#guard grover2.gateCount = 16
#guard hs4.gateCount = 28
#guard qecEn5.gateCount = 25
#guard teleportation3.gateCount = 8
#guard deutsch2.gateCount = 5
#guard lpn5.gateCount = 11
#guard iswap2.gateCount = 9
#guard catState4.gateCount = 4
#guard qft4.gateCount = 36

/-- Every circuit here, with its published name. -/
def all : List (String × ℕ) :=
  [("adder_n4", adder4.gateCount), ("toffoli_n3", toffoli3.gateCount),
   ("fredkin_n3", fredkin3.gateCount), ("grover_n2", grover2.gateCount),
   ("hs4_n4", hs4.gateCount), ("qec_en_n5", qecEn5.gateCount),
   ("teleportation_n3", teleportation3.gateCount), ("deutsch_n2", deutsch2.gateCount),
   ("lpn_n5", lpn5.gateCount), ("iswap_n2", iswap2.gateCount),
   ("cat_state_n4", catState4.gateCount)]

end CatCrypt.Quantum.Benchmark.QASMBenchReal
