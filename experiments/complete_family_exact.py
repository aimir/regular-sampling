"""Exact uniformity check of a completed switching family (notes/exact_sampling.md §24).

Moves from a pairing with doubles: remove a double u1v1 (both pairs) and two further pairs u2v2, u3v3,
add u1u2, u1u3, v1v2, v1v3 (GW d-switching), where u2v2 / u3v3 may now also be ONE pair of a double edge
(jump-2 moves), and created coincidences are allowed as long as the result has no loop/triple.
Sampler: weighted acceptance (Lemma WA-cyc + WA-iter) with strata = number of doubles.
Exact law via sparse linear solve; output must be exactly uniform over simple pairings."""
import sys
from collections import defaultdict
sys.path.insert(0, ".")
from regsamp.reg_framework import Space, d_switchings, _apply
from experiments.weighted_acceptance_cyclic import solve

def completed_switchings(S, k, ok):
    P, v = S.P[k], S.v
    c = S.mult[k]
    def m(p, q):
        return c[tuple(sorted((v(p), v(q))))]
    others = [(p, q) for p, q in enumerate(P) if p != q and v(p) != v(q)]
    dbl = defaultdict(list)
    for p, q in others:
        if m(p, q) == 2:
            dbl[tuple(sorted((v(p), v(q))))].append((p, q))
    out = []
    for (a, b), prs in dbl.items():
        prs = [pr for pr in prs if v(pr[0]) == a]
        for u1, v1 in ((a, b), (b, a)):
            pp = [(p, q) if v(p) == u1 else (q, p) for p, q in prs]
            for first in (0, 1):
                (p1, p2), (p3, p4) = pp[first], pp[1 - first]
                for (p5, p6) in others:
                    for (p7, p8) in others:
                        if len({p5, p6, p7, p8}) < 4:
                            continue
                        vs = [u1, v1, v(p5), v(p6), v(p7), v(p8)]
                        if len(set(vs)) < 6:
                            continue
                        Q = _apply(P, [(p1, p2), (p3, p4), (p5, p6), (p7, p8)],
                                   [(p1, p5), (p3, p7), (p2, p6), (p4, p8)])
                        t = S.index[Q]
                        if t in ok:
                            jump = m(p5, p6) == 2 or m(p7, p8) == 2
                            out.append((t, "J" if jump else "AB"))
    return out

def run(n, d, family):
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    states = [k for k in range(len(S.P)) if st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0]
    ok = set(states)
    strat = {k: st[k][2] for k in states}
    if family == "GW":
        raw = {k: [(t, cl) for t, cl in d_switchings(S, k)] for k in states if st[k][2] > 0}
    else:
        raw = {k: completed_switchings(S, k, ok) for k in states if st[k][2] > 0}
    UB = defaultdict(int)
    for k, mv in raw.items():
        UB[strat[k]] = max(UB[strat[k]], len(mv))
    moves = {k: [(t, 0.95 / UB[strat[k]]) for t, _ in mv] for k, mv in raw.items()}
    m = {s: 1.0 / len(S.P) for s in set(strat.values())}
    outs = [k for k in states if S.is_simple(k)]
    njump = sum(1 for mv in raw.values() for _, cl in mv if cl == "J")
    e, spread, it, tot = solve(states, strat, m, moves, outs)
    return e, spread, tot, njump, sum(len(mv) for mv in raw.values())

if __name__ == "__main__":
    for n, d in [(6, 2), (7, 2)]:
        for fam in ("GW", "completed"):
            e, spread, tot, nj, nm = run(n, d, fam)
            assert e < 1e-9 and spread < 1e-9
            print(f"n={n} d={d} {fam:9s}: {nm} moves ({nj} jump-2); max rel |V-h| = {e:.1e}; "
                  f"output spread = {spread:.1e}; success prob = {tot:.4f}")
