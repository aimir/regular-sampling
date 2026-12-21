"""End-to-end exact check of the route-1'' pipeline at d = 2 (notes/exact_sampling.md §49).

Start: uniform over ALL pairings (configuration model, loops and doubles allowed).
Phase L (states with loops): completed loop switchings -- loop pair (p1,p2) at v, two non-loop pairs
(p3,p4), (p5,p6), five distinct vertices, new pairs (p1,p3), (p4,p6), (p2,p5); coincidences allowed.
Phase M (no loops, doubles present): completed d-switchings incl. jump moves (complete_family_exact).
Strata: (L, j).  Weighted acceptance (Lemma WA-cyc, exact min), UB = max f per stratum, rate 0.95.
Output: simple pairings; must be exactly uniform."""
import sys
from collections import defaultdict
sys.path.insert(0, ".")
from regsamp.reg_framework import Space, _apply
from experiments.complete_family_exact import completed_switchings
from experiments.weighted_acceptance_cyclic import solve

def completed_loop_switchings(S, k, ok):
    P, v = S.P[k], S.v
    out = []
    loops = [(p, q) for p, q in enumerate(P) if p != q and v(p) == v(q)]
    nonloop = [(p, q) for p, q in enumerate(P) if v(p) != v(q)]
    for (p1, p2) in loops:                       # ordered loop pair (both orientations appear)
        a = v(p1)
        for (p3, p4) in nonloop:
            for (p5, p6) in nonloop:
                if len({a, v(p3), v(p4), v(p5), v(p6)}) != 5:
                    continue
                Q = _apply(P, [(p1, p2), (p3, p4), (p5, p6)], [(p1, p3), (p4, p6), (p2, p5)])
                t = S.index[Q]
                if t in ok:
                    out.append(t)
    return out

def run(n, d):
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]          # (loops, bigloops, doubles, higher)
    states = [k for k in range(len(S.P)) if st[k][1] == 0 and st[k][3] == 0]
    ok = set(states)
    strat = {k: (st[k][0], st[k][2]) for k in states}
    raw = {}
    for k in states:
        if st[k][0] > 0:
            raw[k] = completed_loop_switchings(S, k, ok)
        elif st[k][2] > 0:
            raw[k] = [t for t, _ in completed_switchings(S, k, ok)]
    UB = defaultdict(int)
    for k, mv in raw.items():
        UB[strat[k]] = max(UB[strat[k]], len(mv))
    moves = {k: [(t, 0.95 / UB[strat[k]]) for t in mv] for k, mv in raw.items() if UB[strat[k]] > 0}
    m = {s: 1.0 / len(S.P) for s in set(strat.values())}
    outs = [k for k in states if S.is_simple(k)]
    e, spread, it, tot = solve(states, strat, m, moves, outs)
    nl = sum(len(raw[k]) for k in raw if st[k][0] > 0)
    return e, spread, tot, nl, len(states)

if __name__ == "__main__":
    for n in (6, 7):
        e, spread, tot, nl, ns = run(n, 2)
        assert e < 1e-9 and spread < 1e-9
        print(f"n={n} d=2: {ns} states, {nl} loop moves; max rel |V-h| = {e:.1e}; "
              f"output spread over simple pairings = {spread:.1e}; success prob = {tot:.4f}")
