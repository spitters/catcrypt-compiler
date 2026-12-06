/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.OpenQASMImport
public import CatCrypt.Quantum.Optimization.TCountOpt
public meta import CatCrypt.Quantum.OpenQASMImport
public meta import CatCrypt.Quantum.Optimization.TCountOpt

/-!
# Toffoli-level arithmetic benchmarks

QASMBench measures gate count. The T-count of a circuit is measured on Toffoli-level circuits: the
Toffoli gate with several controls and the ripple-carry adder, the circuits that Nam et al. and VOQC
report T-counts for. They are written from their constructions by `bench/qasm/nam/generate.py`:
the V-chain Toffoli gate (Nielsen and Chuang, Figure 4.10), the Toffoli gate of Lemma 7.2 of Barenco
et al. (1995) and the three-bit adder of Vedral, Barenco and Ekert (1996). `bench/qasm/nam/check_nam.py`
compares each with the circuit of Nam et al. as a unitary matrix.

The sources are stated at the Toffoli level: `h`, `x`, `cx` and `ccz`, with no `t`. Importing one
is therefore a choice of decomposition, and `OpenQASMImport.cczGates` makes the standard seven-`T`
choice, so each Toffoli gate contributes seven `T`s and the T-counts compare with the published ones.

## Main definitions

* `tof3`, `tof4`, `tof5`, `barencoTof3`, `barencoTof4`, `vbeAdder3` — the circuits, each read from its
  own `.qasm` source.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Benchmark.NamBench

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.OpenQASMImport

/-- The Toffoli gate with three controls. -/
def tof3 : Circuit 5 := importQASM! 5 (include_str "../../../bench/qasm/nam/tof_3.qasm")

/-- The Toffoli gate with four controls. -/
def tof4 : Circuit 7 := importQASM! 7 (include_str "../../../bench/qasm/nam/tof_4.qasm")

/-- The Toffoli gate with five controls. -/
def tof5 : Circuit 9 := importQASM! 9 (include_str "../../../bench/qasm/nam/tof_5.qasm")

/-- The Toffoli gate with three controls by Barenco et al. -/
def barencoTof3 : Circuit 5 :=
  importQASM! 5 (include_str "../../../bench/qasm/nam/barenco_tof_3.qasm")

/-- The Toffoli gate with four controls by Barenco et al. -/
def barencoTof4 : Circuit 7 :=
  importQASM! 7 (include_str "../../../bench/qasm/nam/barenco_tof_4.qasm")

/-- The three-bit adder of Vedral, Barenco and Ekert. -/
def vbeAdder3 : Circuit 10 :=
  importQASM! 10 (include_str "../../../bench/qasm/nam/vbe_adder_3.qasm")

/-! ## Sizes

Each `ccz` contributes seven `T`s, so the T-count of an import is seven times the Toffoli count of
its source. A failed import returns the empty circuit, so the guards catch it. -/

open CatCrypt.Quantum.Optimization.TCountOpt in
#guard [tCount tof3, tCount tof4, tCount tof5, tCount barencoTof3, tCount barencoTof4,
        tCount vbeAdder3] = [21, 35, 49, 28, 56, 70]

#guard [tof3.gateCount, tof4.gateCount, tof5.gateCount, barencoTof3.gateCount,
        barencoTof4.gateCount, vbeAdder3.gateCount] = [57, 95, 133, 76, 152, 202]

end CatCrypt.Quantum.Benchmark.NamBench
