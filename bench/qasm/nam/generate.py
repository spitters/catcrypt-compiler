#!/usr/bin/env python3
"""Writes the Toffoli-level circuits of bench/qasm/nam from their textbook constructions.

  tof_n          the n-control Toffoli gate by the V-chain of 2n - 3 Toffoli gates with n - 2 ancillae
                 (Nielsen and Chuang, Figure 4.10)
  barenco_tof_n  the n-control Toffoli gate with n - 2 ancillae by Lemma 7.2 of Barenco et al.,
                 Phys. Rev. A 52, 3457 (1995): 4 (n - 2) Toffoli gates
  vbe_adder_3    the three-bit ripple-carry adder of Vedral, Barenco and Ekert, Phys. Rev. A 54, 147
                 (1996): three CARRY blocks, one SUM block, two inverse CARRY blocks, two SUM blocks

Qubit layout of tof_n and barenco_tof_n: controls 0 .. n - 1, ancillae n .. 2 n - 3, target 2 n - 2.
Layout of vbe_adder_3: the blocks (c_i, a_i, b_i) occupy the qubits 3 i, 3 i + 1, 3 i + 2 and the
carry c_{i+1} is the first qubit of the next block (the last one is the high bit of the sum).
A Toffoli gate is written as h, ccz, h on its target.

  python3 generate.py [directory]
"""
import sys, os

def toffoli(c1, c2, t):
    return [f"h q[{t}];", f"ccz q[{c1}], q[{c2}], q[{t}];", f"h q[{t}];"]

def layout(n):
    na = n - 2
    return list(range(n)), list(range(n, n + na)), n + na, n + na + 1  # controls, ancillae, target, qubits

def tof(n):
    c, a, t, nq = layout(n)
    steps = [(c[0], c[1], a[0])] + [(c[i + 1], a[i - 1], a[i]) for i in range(1, n - 2)] + [(c[n - 1], a[n - 3], t)]
    gates = steps + list(reversed(steps[:-1]))
    return nq, [l for g in gates for l in toffoli(*g)]

def barenco(n):
    c, a, t, nq = layout(n)
    na = n - 2
    up = [(c[n - 1], a[na - 1], t)] + [(c[i + 1], a[i - 1], a[i]) for i in range(na - 1, 0, -1)]
    mid = (c[0], c[1], a[0])
    down = [(c[i + 1], a[i - 1], a[i]) for i in range(1, na)] + [(c[n - 1], a[na - 1], t)]
    gates = up + [mid] + down + up[1:] + [mid] + down[:-1]
    return nq, [l for g in gates for l in toffoli(*g)]

def vbe(n):
    nq = 3 * n + 1
    blk = lambda i: (3 * i, 3 * i + 1, 3 * i + 2, 3 * i + 3)
    def carry(c, a, b, cn, inverse=False):
        ops = [("t", a, b, cn), ("cx", a, b), ("t", c, b, cn)]
        out = []
        for op in (reversed(ops) if inverse else ops):
            out += toffoli(*op[1:]) if op[0] == "t" else [f"cx q[{op[1]}], q[{op[2]}];"]
        return out
    def summ(c, a, b):
        return [f"cx q[{a}], q[{b}];", f"cx q[{c}], q[{b}];"]
    lines = []
    for i in range(n):
        lines += carry(*blk(i))
    c, a, b, cn = blk(n - 1)
    lines += [f"cx q[{a}], q[{b}];"] + summ(c, a, b)
    for i in range(n - 2, -1, -1):
        lines += carry(*blk(i), inverse=True) + summ(*blk(i)[:3])
    return nq, lines

def write(directory, name, nq, lines):
    with open(os.path.join(directory, name + ".qasm"), "w") as f:
        f.write("OPENQASM 2.0;\ninclude \"qelib1.inc\";\n")
        f.write(f"qreg q[{nq}];\n")
        f.write("\n".join(lines) + "\n")

if __name__ == "__main__":
    d = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
    for n in (3, 4, 5):
        write(d, f"tof_{n}", *tof(n))
    for n in (3, 4):
        write(d, f"barenco_tof_{n}", *barenco(n))
    write(d, "vbe_adder_3", *vbe(3))
