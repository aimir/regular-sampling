"""Exact check of Lemma WA (weighted acceptance), notes/exact_sampling.md §18.

Abstract instance: states on levels 0..H, each level partitioned into strata.  Moves go strictly
down a level; several source strata may feed the same target (the case that breaks GW-style
per-source b-rejection with uniform densities, reg2_spec.md §3).  Exact probability propagation."""
import random
from fractions import Fraction as Fr

def instance(rng, H=4, width=(3, 7), nstrata=3, ntypes=2):
    levels = []
    for h in range(H + 1):
        k = rng.randint(*width)
        levels.append([(h, i, rng.randrange(nstrata if h else 1)) for i in range(k)])
    strat = {x: (x[0], x[2]) for L in levels for x in L}
    # switchings: list of (type, src, dst); multiplicities allowed
    sw = []
    for h in range(1, H + 1):
        for x in levels[h]:
            for t in range(ntypes):
                for _ in range(rng.randint(1, 4)):
                    dh = 1 if t == 0 else rng.choice([1, min(2, h)])
                    sw.append((t, x, rng.choice(levels[h - dh])))
    # every target needs at least one incoming switching
    for h in range(H):
        for y in levels[h]:
            if not any(s[2] == y for s in sw):
                sw.append((0, rng.choice(levels[h + 1]), y))
    init = {s: Fr(rng.randint(0, 3), 10) for s in set(strat.values())}
    rho = {(s, t): Fr(rng.randint(1, 5), 10) for s in set(strat.values()) for t in range(ntypes)}
    return levels, strat, sw, init, rho

def run(levels, strat, sw, init, rho, ntypes=2):
    f = {}
    for t, x, y in sw:
        f[(t, x)] = f.get((t, x), 0) + 1
    UB = {}
    for (t, x), c in f.items():
        k = (t, strat[x]); UB[k] = max(UB.get(k, 0), c)
    H = len(levels) - 1
    h = {}                 # density per stratum (precomputed: needs only L, i.e. min of W)
    visit = {}             # exact visit probability per state
    for lev in range(H, -1, -1):
        W = {}
        for t, x, y in sw:
            if y[0] == lev:
                s = strat[x]
                W[y] = W.get(y, 0) + h[s] * rho[(s, t)] / UB[(t, s)]
        L = {}
        for y in levels[lev]:
            L[strat[y]] = min(L.get(strat[y], W.get(y, 0)), W.get(y, 0))
        for s in L:
            h[s] = init[s] + L[s]
        # exact propagation with acceptance a(y) = L/W
        for y in levels[lev]:
            p = init[strat[y]]
            for t, x, yy in sw:
                if yy == y and W[y] > 0:   # W(y) = 0 means every source has h = 0
                    p += visit[x] * rho[(strat[x], t)] / UB[(t, strat[x])] * L[strat[y]] / W[y]
            visit[y] = p
    return visit, h

def gw_style(levels, strat, sw, init, rho):
    """Uniform-density bookkeeping with per-type unweighted b-rejection: LB/b(y)."""
    f = {}
    for t, x, y in sw:
        f[(t, x)] = f.get((t, x), 0) + 1
    UB = {}
    for (t, x), c in f.items():
        k = (t, strat[x]); UB[k] = max(UB.get(k, 0), c)
    visit = {}
    for lev in range(len(levels) - 1, -1, -1):
        b = {}
        for t, x, y in sw:
            if y[0] == lev:
                b[(t, y)] = b.get((t, y), 0) + 1
        LB = {}
        for (t, y), c in b.items():
            k = (t, strat[y]); LB[k] = min(LB.get(k, c), c)
        for y in levels[lev]:
            p = init[strat[y]]
            for t, x, yy in sw:
                if yy == y:
                    p += visit[x] * rho[(strat[x], t)] / UB[(t, strat[x])] * LB[(t, strat[y])] / b[(t, y)]
            visit[y] = p
    return visit

def spread(visit, strat):
    worst = Fr(0)
    for s in set(strat.values()):
        vals = [v for x, v in visit.items() if strat[x] == s]
        if max(vals) > 0:
            worst = max(worst, (max(vals) - min(vals)) / max(vals))
    return worst

if __name__ == "__main__":
    rng = random.Random(7)
    n_ok = 0; gw_bad = 0; N = 300
    for _ in range(N):
        inst = instance(rng)
        levels, strat = inst[0], inst[1]
        visit, h = run(*inst)
        assert spread(visit, strat) == 0
        assert all(visit[x] == h[strat[x]] for x in visit)
        n_ok += 1
        if spread(gw_style(*inst), strat) > 0:
            gw_bad += 1
    print(f"Lemma WA: {n_ok}/{N} instances, visit probability exactly constant on every stratum "
          f"(Fraction arithmetic) and equal to h(stratum).")
    print(f"Contrast: GW-style unweighted per-type b-rejection non-uniform in {gw_bad}/{N} instances.")
