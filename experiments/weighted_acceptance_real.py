"""Lemma WA on a real switching chain (notes/exact_sampling.md §18).

Phase 3 of REG restricted to class-A d-switchings (j -> j-1 strictly), on the exact space of
pairings for (n, d) = (6, 2), (7, 2), started uniform on loop-free pairings without triple edges.
Strata are (j, c, z): c = number of components, z = which of vertices 0, 1 lie on a double edge,
so a target stratum receives from several source strata.  Acceptance at target y is
L(stratum(y)) / W(y), W(y) = sum over class-A switchings into y of h(source stratum)/UB(source stratum),
L = min of W over the stratum.  Checks: visit probability exactly h(stratum) on every stratum,
output exactly uniform over simple pairings."""
import sys
from collections import defaultdict
sys.path.insert(0, ".")
from regsamp.reg_framework import Space, d_switchings

def components(S, k):
    par = list(range(S.n))
    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    for (a, b) in S.mult[k]:
        par[f(a)] = f(b)
    return len({f(x) for x in range(S.n)})

def run(n, d):
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    states = [k for k in range(len(S.P)) if st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0]
    m0 = 1.0 / len(S.P)
    def on_double(k, v):
        return int(any(m == 2 and v in e for e, m in S.mult[k].items()))
    # j, components, and whether vertex 0 / vertex 1 lie on a double: sources of a target vary
    strat = {k: (st[k][2], components(S, k), on_double(k, 0) + 2 * on_double(k, 1)) for k in states}
    moves = {k: [t for t, cl in d_switchings(S, k) if cl == "A"] for k in states if st[k][2] > 0}
    UB = defaultdict(int)
    for k, mv in moves.items():
        UB[strat[k]] = max(UB[strat[k]], len(mv))
    into = defaultdict(list)
    for k, mv in moves.items():
        for t in mv:
            into[t].append(k)
    J = max(st[k][2] for k in states)
    h, visit = {}, {}
    for j in range(J, -1, -1):
        lev = [k for k in states if st[k][2] == j]
        W = {y: sum(h[strat[x]] / UB[strat[x]] for x in into[y] if UB[strat[x]] > 0) for y in lev}
        L = {}
        for y in lev:
            L[strat[y]] = min(L.get(strat[y], W[y]), W[y])
        for s in L:
            h[s] = m0 + L[s]
        for y in lev:
            p = m0
            if W[y] > 0:
                p += sum(visit[x] / UB[strat[x]] for x in into[y]) * L[strat[y]] / W[y]
            visit[y] = p
    worst = 0.0
    for k in states:
        worst = max(worst, abs(visit[k] - h[strat[k]]) / h[strat[k]])
    simple = [k for k in states if S.is_simple(k)]
    # final equalisation: the j = 0 level may hold several strata; accept with h_min / h(stratum)
    hmin = min(h[strat[k]] for k in simple)
    out = [visit[k] * hmin / h[strat[k]] for k in simple]
    raw = [visit[k] for k in simple]
    raw_spread = (max(raw) - min(raw)) / max(raw)
    spread = (max(out) - min(out)) / max(out)
    multi_src = sum(1 for y in into if len({strat[x] for x in into[y]}) > 1)
    return len(states), len(set(strat.values())), multi_src, worst, raw_spread, spread, sum(out)

if __name__ == "__main__":
    for n, d in [(6, 2), (7, 2)]:
        ns, nst, ms, worst, raw, spread, tot = run(n, d)
        print(f"n={n} d={d}: {ns} states, {nst} strata (j,c,z), {ms} targets fed by >1 source stratum; "
              f"max rel |visit-h| = {worst:.1e}; output spread before final equalisation = {raw:.2f}, after = {spread:.1e}; "
              f"success prob = {tot:.4f}")
