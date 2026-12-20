"""Exact-law implementation of the Gao–Wormald switching framework (REG, arXiv:1511.01175) for tiny
instances, used to check exact uniformity (notes/exact_sampling.md §9.4).

Pairings of n*d points (point p lies in vertex p // d) are enumerated. Phase 1 (type L switchings,
loops) and phase 3 (type I d-switchings, classes A and B, which cycles within strata) are run
with parameters UB = max f over the stratum and LB = min b over the stratum, computed by
enumeration. They are valid bounds by construction. Instead of sampling, the absorbing Markov
chain of each phase is solved exactly, so the output law over simple pairings is computed to
machine precision.
"""
from __future__ import annotations

from collections import Counter, defaultdict

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla


def all_pairings(N):
    """All perfect matchings of range(N) as tuples `mate` with mate[mate[p]] == p."""
    out = []
    mate = [-1] * N

    def rec():
        try:
            p = mate.index(-1)
        except ValueError:
            out.append(tuple(mate))
            return
        for q in range(p + 1, N):
            if mate[q] == -1:
                mate[p], mate[q] = q, p
                rec()
                mate[p] = mate[q] = -1

    rec()
    return out


class Space:
    def __init__(self, n, d):
        self.n, self.d, self.N = n, d, n * d
        self.P = all_pairings(self.N)
        self.index = {P: k for k, P in enumerate(self.P)}
        self.mult = [self._mult(P) for P in self.P]

    def v(self, p):
        return p // self.d

    def _mult(self, P):
        c = Counter()
        for p, q in enumerate(P):
            if p < q:
                a, b = sorted((self.v(p), self.v(q)))
                c[(a, b)] += 1
        return c

    def stats(self, k):
        c = self.mult[k]
        loops = sum(1 for (a, b), m in c.items() if a == b and m == 1)
        bigloops = sum(1 for (a, b), m in c.items() if a == b and m >= 2)
        doubles = sum(1 for (a, b), m in c.items() if a != b and m == 2)
        higher = sum(1 for (a, b), m in c.items() if a != b and m >= 3)
        return loops, bigloops, doubles, higher

    def is_simple(self, k):
        return all(a != b and m == 1 for (a, b), m in self.mult[k].items())

    def graph_of(self, k):
        return frozenset(self.mult[k])


def _apply(P, remove, add):
    m = list(P)
    for p, q in remove:
        m[p] = m[q] = -1
    for p, q in add:
        m[p], m[q] = q, p
    return tuple(m)


def loop_switchings(S, k):
    """Type L switchings from pairing k: (target index, class)."""
    P, d, v = S.P[k], S.d, S.v
    c = S.mult[k]
    single = [(p, q) for p, q in enumerate(P) if p != q and v(p) != v(q) and c[tuple(sorted((v(p), v(q))))] == 1]
    loops = [(p, q) for p, q in enumerate(P) if p != q and v(p) == v(q) and c[(v(p), v(p))] == 1]
    out = []
    for (p1, p2) in loops:                      # ordered: points 1,2 of the loop
        for (p3, p4) in single:                 # y = {3,4}
            for (p5, p6) in single:             # z = {5,6}
                vs = [v(p1), v(p3), v(p4), v(p5), v(p6)]
                if len(set(vs)) < 5:
                    continue
                v1, v2, v3, v4, v5 = vs
                # new edges v1v2, v3v5, v1v4 must not already exist (no new multi-edges)
                if c.get(tuple(sorted((v1, v2))), 0) or c.get(tuple(sorted((v3, v5))), 0) \
                        or c.get(tuple(sorted((v1, v4))), 0):
                    continue
                Q = _apply(P, [(p1, p2), (p3, p4), (p5, p6)], [(p1, p3), (p4, p6), (p2, p5)])
                out.append((S.index[Q], "A"))
    return out


def d_switchings(S, k):
    """Type I d-switchings from pairing k: (target index, class 'A' or 'B')."""
    P, v = S.P[k], S.v
    c = S.mult[k]
    single = [(p, q) for p, q in enumerate(P) if p != q and v(p) != v(q) and c[tuple(sorted((v(p), v(q))))] == 1]
    dbl = defaultdict(list)
    for p, q in enumerate(P):
        if p != q and v(p) != v(q) and c[tuple(sorted((v(p), v(q))))] == 2:
            dbl[tuple(sorted((v(p), v(q))))].append((p, q))
    out = []
    for (a, b), prs in dbl.items():
        prs = [pr for pr in prs if v(pr[0]) == a]           # oriented a -> b, two pairs
        for u1, v1 in ((a, b), (b, a)):
            pp = [(p, q) if v(p) == u1 else (q, p) for p, q in prs]
            for first in (0, 1):
                (p1, p2), (p3, p4) = pp[first], pp[1 - first]  # 1,3 in u1 ; 2,4 in v1
                for (p5, p6) in single:
                    for (p7, p8) in single:
                        vs = [u1, v1, v(p5), v(p6), v(p7), v(p8)]
                        if len(set(vs)) < 6:
                            continue
                        _, _, u2, v2, u3, v3 = vs
                        new = [(u1, u2), (u1, u3), (v1, v2), (v1, v3)]
                        ex = [c.get(tuple(sorted(e)), 0) for e in new]
                        if max(ex) >= 2:          # would create a triple edge
                            continue
                        created = sum(ex)
                        if created >= 2:
                            continue
                        Q = _apply(P, [(p1, p2), (p3, p4), (p5, p6), (p7, p8)],
                                   [(p1, p5), (p3, p7), (p2, p6), (p4, p8)])
                        out.append((S.index[Q], "A" if created == 0 else "B"))
    return out


def run_phase(S, start, stratum, switch_fn, eps=0.0):
    """Exact law of one phase. start: dict index -> probability mass (sub-probability).
    stratum(k) -> int (0 = done). Returns the exit mass over stratum-0 pairings."""
    states = [k for k in range(len(S.P)) if stratum(k) is not None]
    moves = {k: switch_fn(S, k) for k in states if stratum(k) > 0}
    f = {k: len(mv) for k, mv in moves.items()}
    b = defaultdict(Counter)
    for k, mv in moves.items():
        for t, cl in mv:
            b[t][cl] += 1
    by = defaultdict(list)
    for k in states:
        by[stratum(k)].append(k)
    UB = {i: max(f[k] for k in by[i]) for i in by if i > 0}
    LB = {}
    for i in by:
        for cl in ("A", "B"):
            vals = [b[k][cl] for k in by[i]]
            LB[(i, cl)] = min(vals)
    pos = {k: j for j, k in enumerate(states)}
    rows, cols, vals = [], [], []
    for k, mv in moves.items():
        i = stratum(k)
        rho = 1.0 - eps
        for t, cl in mv:
            j = stratum(t)
            if b[t][cl] == 0:
                continue
            acc = LB[(j, cl)] / b[t][cl]
            rows.append(pos[k]); cols.append(pos[t]); vals.append(rho / UB[i] * acc)
    m = len(states)
    Q = sp.csr_matrix((vals, (rows, cols)), shape=(m, m))
    # transient states: stratum > 0 ; absorbing exits: stratum 0 (exit immediately when reached)
    pi0 = np.zeros(m)
    for k, w in start.items():
        if k in pos:
            pi0[pos[k]] += w
    # sigma = pi0 (I - Q_T)^{-1}, but stratum-0 states have no outgoing moves, so solve directly
    A = (sp.identity(m, format="csr") - Q).T.tocsc()
    sigma = spla.spsolve(A, pi0)
    exit_mass = {k: sigma[pos[k]] for k in by.get(0, [])}
    return exit_mass, UB, LB, sigma, pos, by


def reg_exact_law(n, d, B_L=None, B_D=None):
    """Exact output law (over simple pairings) of phases 1 and 3 started uniform on the initial set."""
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    maxL = max(s[0] for s in st)
    maxD = max(s[2] for s in st)
    B_L = maxL if B_L is None else B_L
    B_D = maxD if B_D is None else B_D
    A = [k for k, (L, BL, D, H) in enumerate(st) if BL == 0 and H == 0 and L <= B_L and D <= B_D]
    start = {k: 1.0 / len(S.P) for k in A}       # probability that the initial pairing is k
    ph1 = lambda k: st[k][0] if (st[k][1] == 0 and st[k][3] == 0 and st[k][0] <= B_L and st[k][2] <= B_D) else None
    out1, *_ = run_phase(S, start, ph1, loop_switchings)
    ph3 = lambda k: st[k][2] if (st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0 and st[k][2] <= B_D) else None
    out3, UB3, LB3, *_ = run_phase(S, out1, ph3, d_switchings)
    return S, out1, out3, (UB3, LB3)
