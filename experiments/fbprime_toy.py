"""§106 exact check of the hand-off / root sampler FB′ (loops phase, then doubles phase) with CPROB.

States: pairings with <= 1 loop pair per vertex and non-loop multiplicity <= 2; strata (l, j) = (#loops, #doubles).
- l-switching (l > 0): oriented loop (p1, p2) at v, oriented pairs (p3, p4), (p5, p6); valid iff v, w3, w4, w5, w6 are
  distinct, both pairs are single non-loop edges, and v-w3, v-w5, w4-w6 are non-edges; move to
  {p1p3, p2p5, p4p6}: (l, j) -> (l - 1, j).
- d-switching (l = 0, j > 0): labelled double (p1p2, p3p4 joining u, v) and oriented pairs (p5, p6), (p7, p8); valid iff
  the six vertices are distinct, both pairs single, and u-w5, u-w7, v-w6, v-w8 non-edges; move to
  {p1p5, p3p7, p2p6, p4p8}: (0, j) -> (0, j - 1).
f_bar(t) := max over the stratum of the number of valid slots; b_low_t(t') := min over the target stratum of the number of
incoming switchings of that type (the per-edge bound of CPROB). One run: uniform pairing, fail unless it is a state;
then switch with f- and b-rejection until simple. CPROB: c = (prod y!) * sigma(0, 0).
exact_check propagates exact rational visit probabilities over all pairings and verifies that every simple graph is
output with probability exactly c."""
import sys, random
from functools import lru_cache
from fractions import Fraction
from math import prod, factorial
from collections import defaultdict
sys.path.insert(0, ".")
from experiments.handoff_toy import pairings


def canon(P):
    return tuple(sorted(tuple(sorted(e)) for e in P))


@lru_cache(maxsize=None)
def model(y):
    vert = [v for v, k in enumerate(y) for _ in range(k)]; M = len(vert)

    def mult(P):
        c = defaultdict(int)
        for a, b in P:
            u, v = vert[a], vert[b]
            c[(min(u, v), max(u, v))] += 1
        return c

    allP = [canon(P) for P in pairings(list(range(M)))]
    states = {}
    for P in allP:
        c = mult(P)
        if any(x > 1 for (u, v), x in c.items() if u == v):
            continue
        if any(x > 2 for (u, v), x in c.items() if u != v):
            continue
        l = sum(1 for (u, v), x in c.items() if u == v)
        j = sum(1 for (u, v), x in c.items() if u != v and x == 2)
        states[P] = (l, j)

    def targets(P):
        c = mult(P); pairs = list(P); out = []
        ori = pairs + [(b, a) for a, b in pairs]
        l, j = states[P]
        def edge(u, v):
            return c.get((min(u, v), max(u, v)), 0)
        def single(p, q):
            return vert[p] != vert[q] and edge(vert[p], vert[q]) == 1
        if l > 0:
            for (p1, p2) in ori:
                v = vert[p1]
                if vert[p2] != v:
                    continue
                for (p3, p4) in ori:
                    for (p5, p6) in ori:
                        w3, w4, w5, w6 = vert[p3], vert[p4], vert[p5], vert[p6]
                        if len({v, w3, w4, w5, w6}) != 5: continue
                        if not (single(p3, p4) and single(p5, p6)): continue
                        if edge(v, w3) or edge(v, w5) or edge(w4, w6): continue
                        rem = [e for e in pairs if set(e) not in ({p1, p2}, {p3, p4}, {p5, p6})]
                        out.append(canon(rem + [(p1, p3), (p2, p5), (p4, p6)]))
        else:
            for (p1, p2) in ori:
                u, v = vert[p1], vert[p2]
                if u == v or edge(u, v) != 2: continue
                for (p3, p4) in ori:
                    if {p3, p4} == {p1, p2} or vert[p3] != u or vert[p4] != v: continue
                    for (p5, p6) in ori:
                        for (p7, p8) in ori:
                            w5, w6, w7, w8 = vert[p5], vert[p6], vert[p7], vert[p8]
                            if len({u, v, w5, w6, w7, w8}) != 6: continue
                            if not (single(p5, p6) and single(p7, p8)): continue
                            if edge(u, w5) or edge(u, w7) or edge(v, w6) or edge(v, w8): continue
                            rem = [e for e in pairs if set(e) not in ({p1, p2}, {p3, p4}, {p5, p6}, {p7, p8})]
                            out.append(canon(rem + [(p1, p5), (p3, p7), (p2, p6), (p4, p8)]))
        return out

    tg = {P: targets(P) for P, t in states.items() if t != (0, 0)}
    for P, ts in tg.items():                       # sanity: every target is a state in the next stratum
        l, j = states[P]
        nxt = (l - 1, j) if l > 0 else (0, j - 1)
        assert all(states.get(Q) == nxt for Q in ts)
    strata = defaultdict(list)
    for P, t in states.items():
        strata[t].append(P)
    fbar = {t: max([len(tg[P]) for P in Ps] + [1]) for t, Ps in strata.items() if t != (0, 0)}
    bcount = defaultdict(lambda: defaultdict(int))   # bcount[Q][source stratum] = number of incoming switchings
    for P, ts in tg.items():
        for Q in ts:
            bcount[Q][states[P]] += 1
    blow = {}
    for t, Ps in strata.items():
        if t == (0, 0) and False:
            pass
        l, j = t
        for src in [(l + 1, j)] + ([(0, j + 1)] if l == 0 else []):
            if src in strata:
                blow[(src, t)] = min(bcount[Q][src] for Q in Ps)
    T = Fraction(1, prod(range(M - 1, 0, -2)))
    sigma = {}
    for t in sorted(strata, key=lambda t: (t[0] + t[1], t[0]), reverse=True):
        l, j = t
        s = T
        for src in [(l + 1, j)] + ([(0, j + 1)] if l == 0 else []):
            if (src, t) in blow:
                s += sigma[src] * Fraction(blow[(src, t)], fbar[src])
        sigma[t] = s
    c = prod(factorial(k) for k in y) * sigma[(0, 0)]
    return dict(vert=vert, M=M, allP=allP, states=states, tg=tg, fbar=fbar, bcount=bcount, blow=blow, c=c, strata=strata)


def exact_check(y):
    """Exact output probability of every simple graph in one run; returns (c, set of distinct probabilities, #graphs)."""
    mdl = model(y); vert = mdl["vert"]; T = Fraction(1, prod(range(mdl["M"] - 1, 0, -2)))
    visit = {P: T for P in mdl["states"]}
    order = sorted(mdl["states"], key=lambda P: (sum(mdl["states"][P]), mdl["states"][P][0]), reverse=True)
    out = defaultdict(Fraction)
    for P in order:
        t = mdl["states"][P]
        if t == (0, 0):
            g = frozenset(tuple(sorted((vert[a], vert[b]))) for a, b in P)
            out[g] += visit[P]
            continue
        for Q in mdl["tg"][P]:
            tq = mdl["states"][Q]
            visit[Q] += visit[P] * Fraction(1, mdl["fbar"][t]) * Fraction(mdl["blow"][(t, tq)], mdl["bcount"][Q][t])
    return mdl["c"], set(out.values()), len(out)


def run(y, rng):
    """One run of FB′; returns the edge list or None."""
    mdl = model(y); P = mdl["allP"][rng.randrange(len(mdl["allP"]))]
    if P not in mdl["states"]:
        return None
    while mdl["states"][P] != (0, 0):
        t = mdl["states"][P]; ts = mdl["tg"][P]
        k = rng.randrange(mdl["fbar"][t])
        if k >= len(ts):
            return None
        Q = ts[k]; tq = mdl["states"][Q]
        if rng.random() >= mdl["blow"][(t, tq)] / mdl["bcount"][Q][t]:
            return None
        P = Q
    vert = mdl["vert"]
    return [(vert[a], vert[b]) for a, b in P]


def sample_until_success(y, rng):
    import numpy as np
    n = len(y)
    while True:
        e = run(y, rng)
        if e is not None:
            A = np.zeros((n, n), dtype=np.int64)
            for a, b in e:
                A[a, b] = A[b, a] = 1
            return A


if __name__ == "__main__":
    for y in [(2,) * 6, (3, 3, 2, 2, 1, 1), (4, 2, 2, 2, 2), (2, 2, 2, 2, 2, 1, 1)]:
        c, probs, ng = exact_check(y)
        mdl = model(y)
        print(f"y={y}: {ng} graphs, strata {sorted(mdl['strata'])}, c={c}, "
              f"distinct per-graph output probabilities {sorted(probs)}, all equal c: {probs == {c}}, "
              f"P_succ = {float(c * ng):.4f}")
