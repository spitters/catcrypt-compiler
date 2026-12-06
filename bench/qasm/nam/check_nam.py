#!/usr/bin/env python3
"""Checks the circuits written by generate.py against the circuits of Nam et al.

The reference circuits (github.com/inQWIRE/VOQC-benchmarks, Nam-benchmarks/Arithmetic_and_Toffoli)
are not part of this repository. Fetch them into a directory, for example with
bench/qrunch/fetch-nam.sh, and run

  python3 check_nam.py reference-directory

Each pair is compared as a unitary matrix on all basis states, up to a permutation of the qubits
where the layouts differ (tof_3 puts its ancilla last in the reference). Needs Qiskit.
"""
import os, sys, itertools
import numpy as np
from qiskit import qasm2
from qiskit.circuit.library import CCZGate
from qiskit.quantum_info import Operator

CUSTOM = list(qasm2.LEGACY_CUSTOM_INSTRUCTIONS) + [qasm2.CustomInstruction("ccz", 0, 3, CCZGate, builtin=True)]
load = lambda p: qasm2.load(p, custom_instructions=CUSTOM)

here = os.path.dirname(os.path.abspath(__file__))
ref = sys.argv[1]
ok = True
for name in ["tof_3", "tof_4", "tof_5", "barenco_tof_3", "barenco_tof_4", "vbe_adder_3"]:
    ours = load(os.path.join(here, name + ".qasm"))
    text = open(os.path.join(ref, name + ".qasm")).read()
    if name == "tof_3":  # the reference puts the ancilla last; ours puts the target last
        text = text.replace("q[3]", "q[X]").replace("q[4]", "q[3]").replace("q[X]", "q[4]")
    theirs = qasm2.loads(text, custom_instructions=CUSTOM)
    equal = np.allclose(Operator(ours).data, Operator(theirs).data)
    print(name, "equal" if equal else "DIFFERENT")
    ok &= bool(equal)
sys.exit(0 if ok else 1)
