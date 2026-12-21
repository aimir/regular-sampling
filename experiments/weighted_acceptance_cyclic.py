"""Lemma WA-cyc (notes/exact_sampling.md §19): weighted acceptance with lateral and upward moves.

h is the fixed point of h = m + L(h), L(h)(s) = min_{y in s} W_h(y), found by monotone iteration from
h = m.  The expected number of visits V solves V = m + V Q (Q = substochastic kernel with acceptance),
computed by a sparse linear solve; the lemma says V(y) = h(stratum(y))."""
import sys
import random
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
sys.path.insert(0, ".")


def solve(states, strat, m, moves, out_states, tol=1e-15, itmax=200000, stop_after=None):
    """moves: dict x -> list of (y, w) with w = rho/UB (performed-switching probability)."""
    into = defaultdict(list)
    for x, mv in moves.items():
        for y, w in mv:
            into[y].append((x, w))
    S = sorted(set(strat.values()))
    by = defaultdict(list)
    for y in states:
        by[strat[y]].append(y)
    h = {s: m[s] for s in S}
    if stop_after is not None:
        # finite iterate: h_t with L := h_t - m = L(h_{t-1}) <= min W_{h_t} (monotonicity); no limit needed
        for it in range(stop_after):
            W = {y: sum(h[strat[x]] * w for x, w in into[y]) for y in states}
            h = {s: m[s] + min(W[y] for y in by[s]) for s in S}
        L = {s: h[s] - m[s] for s in S}
        W = {y: sum(h[strat[x]] * w for x, w in into[y]) for y in states}
        assert all(L[strat[y]] <= W[y] * (1 + 1e-12) for y in states)
        itmax = 0
    for it in range(itmax):
        W = {y: sum(h[strat[x]] * w for x, w in into[y]) for y in states}
        L = {s: min(W[y] for y in by[s]) for s in S}
        new = {s: m[s] + L[s] for s in S}
        diff = max(abs(new[s] - h[s]) / max(new[s], 1e-300) for s in S)
        h = new
        if diff < tol:
            break
    W = {y: sum(h[strat[x]] * w for x, w in into[y]) for y in states}
    if stop_after is None:
        L = {s: min(W[y] for y in by[s]) for s in S}
    pos = {y: i for i, y in enumerate(states)}
    r, c, v = [], [], []
    for x, mv in moves.items():
        for y, w in mv:
            if W[y] > 0:
                r.append(pos[x]); c.append(pos[y]); v.append(w * L[strat[y]] / W[y])
    n = len(states)
    Q = sp.csr_matrix((v, (r, c)), shape=(n, n))
    m0 = np.array([m[strat[y]] for y in states])
    V = spla.spsolve((sp.identity(n, format="csr") - Q).T.tocsc(), m0)
    err = max(abs(V[pos[y]] - h[strat[y]]) / h[strat[y]] for y in states if h[strat[y]] > 0)
    it = stop_after if stop_after is not None else it
    live = [y for y in out_states if h[strat[y]] > 0]       # strata with h = 0 output nothing
    if not live:
        return err, 0.0, it, 0.0
    hmin = min(h[strat[y]] for y in live)
    out = [V[pos[y]] * hmin / h[strat[y]] for y in live]
    spread = (max(out) - min(out)) / max(out)
    return err, spread, it, sum(out)


def abstract_instance(rng, H=4):
    levels = [[(l, i) for i in range(rng.randint(3, 6))] for l in range(H + 1)]
    strat = {x: (x[0], rng.randrange(3) if x[0] else 0) for L in levels for x in L}
    states = [x for L in levels for x in L]
    moves = {}
    for l in range(1, H + 1):
        for x in levels[l]:
            mv = []
            for _ in range(rng.randint(2, 6)):
                r = rng.random()
                tl = l - 1 if r < 0.6 else (l if r < 0.85 else min(H, l + 1))   # down / lateral / up
                mv.append((rng.choice(levels[tl]), 0.0))
            ub = 8
            mv = [(y, 0.9 / ub) for y, _ in mv]
            moves[x] = mv
    for l in range(H):
        for y in levels[l]:
            if not any(yy == y for mv in moves.values() for yy, _ in mv):
                moves[rng.choice(levels[l + 1])].append((y, 0.9 / 8))
    m = {s: rng.randint(0, 3) / 10 for s in set(strat.values())}
    m[(H, 0)] = m.get((H, 0), 0) + 0.1
    return states, strat, m, moves, levels[0]


def real_instance(n, d):
    from regsamp.reg_framework import Space, d_switchings
    from experiments.weighted_acceptance_real import components
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    states = [k for k in range(len(S.P)) if st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0]
    def on_double(k, v):
        return int(any(mm == 2 and v in e for e, mm in S.mult[k].items()))
    strat = {k: (st[k][2], components(S, k), on_double(k, 0) + 2 * on_double(k, 1)) for k in states}
    raw = {k: d_switchings(S, k) for k in states if st[k][2] > 0}   # classes A (j-1) and B (lateral j)
    UB = defaultdict(int)
    for k, mv in raw.items():
        UB[strat[k]] = max(UB[strat[k]], len(mv))
    moves = {k: [(t, 0.95 / UB[strat[k]]) for t, cl in mv] for k, mv in raw.items()}
    m = {s: 1.0 / len(S.P) for s in set(strat.values())}
    out_states = [k for k in states if S.is_simple(k)]
    nlat = sum(1 for k, mv in raw.items() for t, cl in mv if st[t][2] == st[k][2])
    return states, strat, m, moves, out_states, nlat


if __name__ == "__main__":
    rng = random.Random(5)
    worst_e = worst_s = 0.0
    N = 200
    nontriv = 0
    for _ in range(N):
        e, s, it, tot = solve(*abstract_instance(rng))
        worst_e, worst_s = max(worst_e, e), max(worst_s, s)
        nontriv += tot > 0
    print(f"abstract (down/lateral/up moves): {N} instances, max rel |V-h| = {worst_e:.1e}, "
          f"max output spread = {worst_s:.1e} ({nontriv} with positive success probability)")
    rng = random.Random(6)
    worst_e = worst_s = 0.0
    tots = []
    for t in (1, 2, 4, 8):
        for _ in range(50):
            e, s_, it, tot = solve(*abstract_instance(rng), stop_after=t)
            worst_e, worst_s = max(worst_e, e), max(worst_s, s_)
    print(f"finite iterates h_t (t = 1, 2, 4, 8; 200 instances): max rel |V-h| = {worst_e:.1e}, "
          f"max output spread = {worst_s:.1e}")
    # Real chains: at the exactly enumerable sizes (d = 2) class-B (lateral) d-switchings do not
    # exist, and n = 6, d = 3 has 17!! = 3.4e7 pairings; the cyclic case is checked abstractly only.
