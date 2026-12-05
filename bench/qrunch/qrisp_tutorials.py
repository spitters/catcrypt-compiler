# ********************************************************************************
# * Copyright (c) 2026 the Qrisp authors
# * Modifications copyright (c) 2026 CatCrypt Contributors
# *
# * This program and the accompanying materials are made available under the
# * terms of the Eclipse Public License 2.0 which is available at
# * http://www.eclipse.org/legal/epl-2.0.
# *
# * This Source Code may also be made available under the following Secondary
# * Licenses when the conditions for such availability set forth in the Eclipse
# * Public License, v. 2.0 are satisfied: GNU General Public License, version 2
# * with the GNU Classpath Exception which is
# * available at https://www.gnu.org/software/classpath/license.html.
# *
# * SPDX-License-Identifier: EPL-2.0 OR GPL-2.0 WITH Classpath-exception-2.0
# ********************************************************************************

"""Programs taken from Qrisp (https://github.com/eclipse-qrisp/Qrisp), used as inputs by
`qrisp_compare.py`: the order-finding loop of `shor._find_order` and the code of the
tutorial notebooks (documentation/source/general/tutorial/).

Modifications: the programs are wrapped in functions that return the circuit before its
measurement, at fixed sizes and parameters; each docstring names the tutorial and the choices
made. This file is under Qrisp's licence, not the MIT licence of the rest of the repository.
"""
from __future__ import annotations

import networkx as nx
import numpy as np


def _order_finding(a: int, n: int, adder=None):
    """The circuit of Qrisp's `shor._find_order(a, n)` before its measurement."""
    from qrisp import QFT, QuantumFloat, QuantumModulus, control, h

    qg = QuantumModulus(n, adder)
    qg[:] = 1
    res = QuantumFloat(2 * qg.size + 1, exponent=-(2 * qg.size + 1))
    h(res)
    for qb in res:
        with control(qb):
            qg *= a
            a = (a * a) % n
    QFT(res, inv=True, inpl_adder=adder)
    return res.qs



def _tsp_parts(city_amount=4):
    """The permutation preparation and the QPE route-distance evaluation of the TSP tutorial."""
    from qrisp import QPE, QuantumArray, QuantumFloat, as_hamiltonian, demux, invert, lifted

    dist = np.array([[0, 0.25, 0.125, 0.5], [0.25, 0, 0.625, 0.375],
                     [0.125, 0.625, 0, 0.75], [0.5, 0.375, 0.75, 0]]) / city_amount

    def swap_to_front(qa, index):
        with invert():
            demux(qa[0], index, qa, permit_mismatching_size=True)

    def eval_perm(perm_specifiers):
        qa = QuantumArray(QuantumFloat(int(np.ceil(np.log2(city_amount)))), city_amount)
        qa[:] = np.arange(city_amount)
        for i in range(city_amount - 1):
            swap_to_front(qa[i:], perm_specifiers[i])
        return qa

    def create_perm_specifiers():
        return [QuantumFloat(int(np.ceil(np.log2(city_amount - i))))
                for i in range(city_amount - 1)]

    @as_hamiltonian
    def trip_distance(i, j, iter=1):
        return dist[i, j] * 2 * np.pi * iter

    def phase_apply_summed_distance(itinerary, iter=1):
        n = len(itinerary)
        for i in range(n):
            trip_distance(itinerary[i], itinerary[(i + 1) % n], iter=iter)

    @lifted
    def qpe_calc_perm_travel_distance(itinerary, precision):
        return QPE(itinerary, phase_apply_summed_distance, precision=precision, iter_spec=True)

    return eval_perm, create_perm_specifiers, qpe_calc_perm_travel_distance


def tsp():
    """TSP tutorial, 4 cities: Grover search over the permutation specifiers (5 qubits) with the
    oracle `eval_distance_threshold` (QPE route distance, precision 5, threshold 0.4), one
    Grover iteration (`winner_state_amount` as in the tutorial), no final measurement."""
    from math import factorial

    from qrisp import auto_uncompute, z
    from qrisp.grover import grovers_alg

    eval_perm, create_perm_specifiers, qpe_dist = _tsp_parts()

    @auto_uncompute
    def eval_distance_threshold(perm_specifiers, precision, threshold):
        distance = qpe_dist(eval_perm(perm_specifiers), precision)
        z(distance <= threshold)

    ps = create_perm_specifiers()
    winners = (2 ** sum(qv.size for qv in ps) / factorial(4)) * 4 * 2
    grovers_alg(ps, eval_distance_threshold, kwargs={"threshold": 0.4, "precision": 5},
                winner_state_amount=winners)
    return ps[0].qs, {}


def _backtracking_tree(accept, reject, depth, branch_size, subspace_optimization, precision):
    from qrisp import QuantumFloat
    from qrisp.quantum_backtracking import QuantumBacktrackingTree

    tree = QuantumBacktrackingTree(depth, branch_qv=QuantumFloat(branch_size), accept=accept,
                                   reject=reject, subspace_optimization=subspace_optimization)
    tree.init_node([])
    return tree.estimate_phase(precision=precision).qs


def backtrack_binary():
    """Sudoku tutorial, first part: the binary tree of depth 3 with `accept` marking the path
    [1,1,1] and `reject` cutting [0] at height 2; `estimate_phase(precision=3)`."""
    from qrisp import auto_uncompute

    @auto_uncompute
    def accept(tree):
        return (tree.branch_qa[0] == 1) & (tree.branch_qa[1] == 1) & (tree.branch_qa[2] == 1)

    @auto_uncompute
    def reject(tree):
        return (tree.h == 2) & (tree.branch_qa[2] == 0)

    return _backtracking_tree(accept, reject, 3, 1, False, 3), {}


def sudoku():
    """Sudoku tutorial, final part: the 4x4 board with three empty fields, tree depth 4 over
    2-qubit branches, `subspace_optimization=True`, `estimate_phase(precision=3)`."""
    from qrisp import QuantumBool, QuantumDictionary, auto_uncompute, control, mcx

    board = np.array([[0, -1, 2, 3], [2, 3, 0, -1], [1, 0, 3, 2], [3, -1, 1, 0]])
    n_empty = int(np.count_nonzero(board == -1))

    def sudoku_to_graph():
        g, empty = nx.Graph(), []
        kind = lambda k, l: "qq" if board[k, l] == -1 else "cq"  # noqa: E731
        for i in range(4):
            for j in range(4):
                if board[i, j] != -1:
                    continue
                node = (i, j)
                empty.append(node)
                g.add_node(node)
                for k in range(4):
                    if k != j:
                        g.add_edge(node, (i, k), edge_type=kind(i, k))
                for k in range(4):
                    if k != i:
                        g.add_edge(node, (k, j), edge_type=kind(k, j))
                for k in range((i // 2) * 2, (i // 2) * 2 + 2):
                    for l in range((j // 2) * 2, (j // 2) * 2 + 2):
                        if (k, l) != node:
                            g.add_edge(node, (k, l), edge_type=kind(k, l))
        return g, empty

    def extract_comparisons():
        graph, empty = sudoku_to_graph()
        cq = {q: [] for q in range(n_empty)}
        qq = []
        for edge in graph.edges():
            if graph.get_edge_data(*edge)["edge_type"] == "qq":
                qq.append((empty.index(edge[0]), empty.index(edge[1])))
            elif board[edge[1]] == -1:
                cq[empty.index(edge[1])].append(board[edge[0]])
            else:
                cq[empty.index(edge[0])].append(board[edge[1]])
        return qq, cq

    def cq_eq_check(q_value, cl_values):
        if len(cl_values) == 0:
            return QuantumBool()
        qd = QuantumDictionary(return_type=QuantumBool())
        for value in [q_value.decoder(i) for i in range(2 ** q_value.size)]:
            qd[value] = value in cl_values
        return qd[q_value]

    def check_singular(q_assignments, h):
        qq, cq = extract_comparisons()
        qbls = []
        for i0, i1 in qq:
            with control(h[min(i0, i1)]):
                eq = q_assignments[i0] == q_assignments[i1]
            qbls.append(eq)
        for key, value in cq.items():
            with control(h[key]):
                eq = cq_eq_check(q_assignments[key], value)
            qbls.append(eq)
        valid = QuantumBool()
        mcx(qbls, valid, ctrl_state=0, method="balauca")
        return valid

    @auto_uncompute
    def accept(tree):
        return tree.h == 0

    @auto_uncompute
    def reject(tree):
        return check_singular(tree.branch_qa[1:], tree.h[1:]).flip()

    return _backtracking_tree(accept, reject, n_empty + 1, 2, True, 3), {}


def hhl():
    """HHL on the HHL tutorial's system A = [[3/8, 1/8], [1/8, 3/8]], b = (1, 1), with its
    Hamiltonian evolution (`QubitOperator.from_matrix(A).to_pauli().trotterization()`, t = -pi,
    one step), through the static `qrisp.algorithms.hhl.HHL` at precision 3; the eigenvalue
    inversion rotates the ancilla by 2 arcsin(1/k) on the QPE value k/8 (k = 1..7)."""
    from qrisp import QuantumFloat, prepare, ry
    from qrisp.algorithms.hhl import HHL
    from qrisp.operators import QubitOperator

    H = QubitOperator.from_matrix(np.array([[3 / 8, 1 / 8], [1 / 8, 3 / 8]])).to_pauli()

    def U(qf):
        H.trotterization()(qf, t=-np.pi, steps=1)

    def ev_inversion(res, anc):
        for k in range(1, 2 ** res.size):
            with res == k * 2.0 ** res.exponent:
                ry(2 * np.arcsin(1 / k), anc)

    qf = QuantumFloat(1)
    prepare(qf, np.array([1, 1]), reversed=True)
    return HHL(qf, U, ev_inversion, 3).qs, {}


def iqae_qmci():
    """QMCI tutorial: the state function of the integral of x^2 on [0, 1] (x in
    QuantumFloat(3, -3), y in QuantumFloat(6, -6)) followed by one amplitude-amplification
    iteration, the circuit of the round K = 3 of `IQAE` (`quantum_step` with k = 1)."""
    from qrisp import QuantumBool, QuantumFloat, amplitude_amplification, auto_uncompute, h, x, z

    @auto_uncompute
    def state_function(qf_x, qf_y, qbl):
        h(qf_x)
        h(qf_y)
        with qf_y < qf_x * qf_x:
            x(qbl)

    def oracle(*args):
        z(args[-1])

    qargs = [QuantumFloat(3, -3), QuantumFloat(6, -6), QuantumBool()]
    state_function(*qargs)
    amplitude_amplification(qargs, state_function, oracle, iter=1)
    return qargs[-1].qs, {}


def counting():
    """`quantum_counting` with its docstring's oracle (z on the last qubit) on a 4-qubit
    variable, precision 4 (the circuit before the measurement of the estimate)."""
    from qrisp import QuantumVariable, quantum_counting, z

    qv = QuantumVariable(4)
    quantum_counting(qv, lambda q: z(q[-1]), 4)
    return qv.qs, {}


TUTORIALS = {f.__name__: f for f in (tsp, backtrack_binary, sudoku, hhl, iqae_qmci, counting)}
