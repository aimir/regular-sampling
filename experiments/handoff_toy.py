"""§101 end-to-end toy check of Lemma HANDOFF + Lemma CPROB inside SAR: vertex-exposure SAR on a small regular
degree sequence; every node with m <= HM residual vertices is a HAND-OFF node, where the remaining graph is drawn by
ONE run of the f/b-rejection sampler FB (uniform pairing; reject loops / multiplicity >= 3; doubles phase with
d-switchings, f_bar = max f, b_low = min b per stratum), and U(node) := 1/c with c = (prod y!) * sigma(0) from the
CPROB recursion. Explicit nodes above use U := max(count*K, sum of children's U) and exact child sampling.
Output must be exactly uniform (Monte Carlo through the harness report)."""
import sys, random
from functools import lru_cache
from fractions import Fraction
from math import prod, factorial
from collections import defaultdict
import numpy as np
sys.path.insert(0, ".")
from experiments.sar_sampler import count, children

HM = 4

def pairings(points):
    if not points:
        yield (); return
    a = points[0]
    for i in range(1, len(points)):
        rest = points[1:i] + points[i + 1:]
        for r in pairings(rest):
            yield ((a, points[i]),) + r

@lru_cache(maxsize=None)
def fb_model(y):
    """Precompute FB on degree sequence y: states (pairings in A), strata, switch targets, f_bar, b_low, c."""
    vert = [v for v, k in enumerate(y) for _ in range(k)]; M = len(vert)
    if M == 0:
        return None
    def mult(P):
        c = defaultdict(int)
        for a, b in P:
            u, v = vert[a], vert[b]
            if u == v: return None
            c[(min(u, v), max(u, v))] += 1
        return c
    allP = [tuple(sorted(tuple(sorted(e)) for e in P)) for P in pairings(list(range(M)))]
    states = {}
    for P in allP:
        c = mult(P)
        if c is None or max(c.values()) > 2: continue
        states[P] = sum(1 for x in c.values() if x == 2)
    def switch_targets(P):
        c = mult(P); out = []; pairs = list(P)
        for (u, v), x in c.items():
            if x != 2: continue
            dp = [(a, b) if vert[a] == u else (b, a) for a, b in pairs if {vert[a], vert[b]} == {u, v}]
            for (p1, p2) in dp:
                for (p3, p4) in dp:
                    if (p1, p2) == (p3, p4): continue
                    others = [e for e in pairs if set(e) not in ({p1, p2}, {p3, p4})]
                    ori = others + [(b, a) for a, b in others]
                    for (p5, p6) in ori:
                        for (p7, p8) in ori:
                            if {p5, p6} == {p7, p8}: continue
                            if len({u, v, vert[p5], vert[p6], vert[p7], vert[p8]}) != 6: continue
                            rem = [e for e in pairs if set(e) not in ({p1, p2}, {p3, p4}, {p5, p6}, {p7, p8})]
                            Q = tuple(sorted(rem + [tuple(sorted(e)) for e in [(p1, p5), (p3, p7), (p2, p6), (p4, p8)]]))
                            if Q in states and states[Q] == states[P] - 1:
                                out.append(Q)
        return out
    sw = {P: switch_targets(P) for P, j in states.items() if j >= 1}
    b = defaultdict(int)
    for P, ts in sw.items():
        for Q in ts: b[Q] += 1
    J = max(states.values()) if states else 0
    fbar = {j: max([len(sw[P]) for P in states if states[P] == j] + [1]) for j in range(1, J + 1)}
    blow = {j: min([b[Q] for Q in states if states[Q] == j] or [1]) for j in range(0, J)}
    T = Fraction(1, prod(range(M - 1, 0, -2)))
    sigma = {J: T}
    for j in range(J - 1, -1, -1):
        sigma[j] = T + sigma[j + 1] * Fraction(blow[j], fbar[j + 1])
    c = prod(factorial(k) for k in y) * sigma[0]
    return dict(vert=vert, M=M, allP=allP, states=states, sw=sw, b=b, fbar=fbar, blow=blow, c=c)

def fb_run(y, rng):
    """One run of FB; returns the edge list of the output graph on range(len(y)), or None on rejection."""
    if sum(y) == 0:
        return []
    mdl = fb_model(y); P = mdl["allP"][rng.randrange(len(mdl["allP"]))]
    if P not in mdl["states"]: return None
    while mdl["states"][P] > 0:
        j = mdl["states"][P]; ts = mdl["sw"][P]
        k = rng.randrange(mdl["fbar"][j])
        if k >= len(ts): return None                       # f-rejection
        Q = ts[k]
        if rng.random() >= mdl["blow"][j - 1] / mdl["b"][Q]: return None   # b-rejection
        P = Q
    vert = mdl["vert"]
    return [(vert[a], vert[b]) for a, b in P]

@lru_cache(maxsize=None)
def U(y):
    m = len(y)
    if m <= HM:
        if sum(y) == 0: return Fraction(1)
        if count(y) == 0: return Fraction(0)
        return 1 / fb_model(y)["c"]
    kids = [c for _, c in children(y) if count(c) > 0]
    return max(Fraction(count(y)) * (1 + Fraction(m, 5)), sum(U(c) for c in kids))

def sample(d0, rng):
    n = len(d0); A = np.zeros((n, n), dtype=np.int64); y = tuple(d0); off = 0
    while len(y) > HM:
        opts = [(S, c) for S, c in children(y) if count(c) > 0]
        r = Fraction(rng.random()) * U(y); acc = Fraction(0); nxt = None
        for S, c in opts:
            acc += U(c)
            if r < acc: nxt = (S, c); break
        if nxt is None: return None
        S, c = nxt
        for j in S: A[off, off + 1 + j] = A[off + 1 + j, off] = 1
        y = c; off += 1
    edges = fb_run(y, rng)
    if edges is None: return None
    for a, b in edges: A[off + a, off + b] = A[off + b, off + a] = 1
    return A

if __name__ == "__main__":
    from regsamp.enumerate import realizations
    from regsamp.uniformity import full_report
    rng = random.Random(18)
    for d0, K in [((3,) * 6, 3500), ((2,) * 7, 4000)]:
        states = realizations(d0); out = []; tries = 0
        while len(out) < K:
            A = sample(d0, rng); tries += 1
            if A is not None: out.append(A)
        rep = full_report(np.array(out), states, len(d0))
        print(f"d={d0}: {len(states)} graphs; hand-off at m <= {HM}; acceptance {K/tries:.3f}; "
              + "; ".join(f"{r.name}: p={r.pvalue:.3f}" for r in rep))
