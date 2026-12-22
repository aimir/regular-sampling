"""Design G (notes/pc_c3_proof.md, iteration 124): rates fixed first, h by monotone iteration of a
grouped lower bound.  Exactness must hold for ANY rates (sum <= 1) and ANY monotone, computable
lower bound ell(h)(sigma) <= min_{y in sigma} W_h(y).

Lower bounds tested (all monotone in h):
  "class" : sum over classes kappa = (source stratum, type) of w_kappa(h) * min_{y in sigma} N_kappa(y)
  "type"  : sum over types tau of [min over source strata of w(h)] * min_{y in sigma} N_tau(y)
  "all"   : [min over all source classes of w(h)] * min_{y in sigma} (total anchors into y)
  "split" : main+jump merged at the smaller weight, plus the heavier type's excess times its own min
            (the split-merge bound of pc_c3_proof.md), other classes per class.
with w_kappa(h) = h(source stratum) * rho_tau(source stratum) / UB_tau(source stratum).

Instance: the route-1'' pipeline at d = 2 (all pairings without double loops / triples), strata
(L, j, #components) so that several strata share a level and cross-stratum flows occur; random rates.
The exact law is computed by a sparse linear solve; the output must be exactly uniform."""
import sys
import random
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla
sys.path.insert(0, ".")
from regsamp.reg_framework import Space
from experiments.complete_family_exact import completed_switchings
from experiments.pipeline_exact import completed_loop_switchings


def components(S, k):
    adj = defaultdict(set)
    for (a, b), mm in S.mult[k].items():
        if a != b and mm > 0:
            adj[a].add(b); adj[b].add(a)
    seen, c = set(), 0
    for v in range(S.n):
        if v in seen:
            continue
        c += 1
        st = [v]
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            st.extend(adj[x] - seen)
    return c


def build(n, d):
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    states = [k for k in range(len(S.P)) if st[k][1] == 0 and st[k][3] == 0]
    ok = set(states)
    # the output set (simple pairings) must be ONE stratum; other strata are split by #components
    strat = {k: (st[k][0], st[k][2], components(S, k) if st[k][0] + st[k][2] > 0 else 0)
             for k in states}
    raw = {}
    for k in states:
        if st[k][0] > 0:
            raw[k] = [(t, "L") for t in completed_loop_switchings(S, k, ok)]
        elif st[k][2] > 0:
            raw[k] = [(t, "M" if ty == "AB" else "J") for t, ty in completed_switchings(S, k, ok)]
    outs = [k for k in states if S.is_simple(k)]
    return S, states, strat, raw, outs


def make_params(states, strat, raw, rng, slack=0.0):
    UB = defaultdict(int)
    cnt = defaultdict(lambda: defaultdict(int))
    for x, mv in raw.items():
        for t, ty in mv:
            cnt[x][ty] += 1
    for x in raw:
        for ty, c in cnt[x].items():
            UB[(strat[x], ty)] = max(UB[(strat[x], ty)], c)
    rho = {}
    for s in set(strat[x] for x in raw):
        tys = [ty for (ss, ty) in UB if ss == s]
        r = [rng.random() + 0.05 for _ in tys]
        tot = sum(r) / (1.0 - slack)
        for ty, ri in zip(tys, r):
            rho[(s, ty)] = ri / tot
    return UB, rho


def count_structures(states, strat, raw):
    """Rate-independent data: anchors into each y and per-stratum minima of the class counts."""
    into = defaultdict(list)                      # y -> list of (source stratum, type)
    for x, mv in raw.items():
        for t, ty in mv:
            into[t].append((strat[x], ty))
    by = defaultdict(list)
    for y in states:
        by[strat[y]].append(y)
    # per-target class counts
    Ncls = {y: defaultdict(int) for y in states}
    for y in states:
        for key in into[y]:
            Ncls[y][key] += 1
    S_all = sorted(set(strat.values()))
    # per-stratum minima of the various counts
    classes = defaultdict(set)
    for y in states:
        classes[strat[y]].update(Ncls[y].keys())
    minN = {s: {key: min(Ncls[y].get(key, 0) for y in by[s]) for key in classes[s]} for s in S_all}
    types = {s: sorted(set(ty for _, ty in classes[s])) for s in S_all}
    minT = {s: {ty: min(sum(c for (ss, tt), c in Ncls[y].items() if tt == ty) for y in by[s])
                for ty in types[s]} for s in S_all}
    minAll = {s: min(sum(Ncls[y].values()) for y in by[s]) for s in S_all}
    minMJ = {s: min(sum(c for (ss, tt), c in Ncls[y].items() if tt in ("M", "J")) for y in by[s])
             for s in S_all}
    return dict(into=into, by=by, S_all=S_all, classes=classes, minN=minN, types=types, minT=minT,
                minAll=minAll, minMJ=minMJ)


def lower_bound_fn(mode, cs, UB, rho):
    """Return ell(h)(s) for the given lower-bound mode (all modes satisfy (VB))."""
    into, by, S_all = cs["into"], cs["by"], cs["S_all"]
    classes, minN, types, minT = cs["classes"], cs["minN"], cs["types"], cs["minT"]
    minAll, minMJ = cs["minAll"], cs["minMJ"]

    def w(h, key):
        s, ty = key
        return h[s] * rho[(s, ty)] / UB[(s, ty)]

    def ell(h, s):
        if not classes[s]:
            return 0.0
        if mode == "class":
            return sum(w(h, key) * minN[s][key] for key in classes[s])
        if mode == "type":
            return sum(min(w(h, key) for key in classes[s] if key[1] == ty) * minT[s][ty]
                       for ty in types[s])
        if mode == "all":
            return min(w(h, key) for key in classes[s]) * minAll[s]
        if mode == "split":
            mj = [key for key in classes[s] if key[1] in ("M", "J")]
            rest = [key for key in classes[s] if key[1] not in ("M", "J")]
            val = sum(w(h, key) * minN[s][key] for key in rest)
            if mj:
                wm = [w(h, k) for k in mj if k[1] == "M"]
                wj = [w(h, k) for k in mj if k[1] == "J"]
                lo = min(wm + wj)
                val += lo * minMJ[s]
                for ty, ws in (("M", wm), ("J", wj)):
                    if ws:
                        val += (min(ws) - lo) * minT[s][ty]   # excess of the heavier type
            return val
        raise ValueError(mode)
    return ell, into, by, S_all


def solve_design_g(states, strat, raw, outs, UB, rho, mode, sweeps, n_pairings, cs):
    ell, into, by, S_all = lower_bound_fn(mode, cs, UB, rho)
    m = {s: 1.0 / n_pairings for s in S_all}
    order = sorted(S_all, key=lambda s: (-(s[0] * 1000 + s[1]), s[2]))   # top-down Gauss-Seidel
    h = dict(m)
    L = {s: 0.0 for s in S_all}
    for _ in range(sweeps):
        for s in order:
            # Lemma WA-max: L only increases, so L(s) <= min W_h stays true as h grows, for ANY valid
            # lower bound ell (monotonicity of ell in h is not needed)
            L[s] = max(L[s], ell(h, s))
            h[s] = m[s] + L[s]
    # (V2) check with the final h: L(s) <= W_h(y) for all y in s
    W = {}
    for y in states:
        W[y] = sum(h[s] * rho[(s, ty)] / UB[(s, ty)] for s, ty in into[y])
    viol = max((L[strat[y]] - W[y]) / max(W[y], 1e-300) for y in states if L[strat[y]] > 0)
    assert viol <= 1e-12, viol
    pos = {y: i for i, y in enumerate(states)}
    r, c, v = [], [], []
    for x, mv in raw.items():
        for t, ty in mv:
            key = (strat[x], ty)
            if UB.get(key, 0) == 0 or W[t] <= 0:
                continue
            r.append(pos[x]); c.append(pos[t]); v.append(rho[key] / UB[key] * L[strat[t]] / W[t])
    N = len(states)
    Q = sp.csr_matrix((v, (r, c)), shape=(N, N))
    m0 = np.array([m[strat[y]] for y in states])
    V = spla.spsolve((sp.identity(N, format="csr") - Q).T.tocsc(), m0)
    err = max(abs(V[pos[y]] - h[strat[y]]) / h[strat[y]] for y in states)
    out = [V[pos[y]] for y in outs]
    spread = (max(out) - min(out)) / max(out)
    return err, spread, sum(out)


def run(n=6, d=2, seeds=(1, 2), modes=("class", "type", "all", "split"), sweeps_list=(1, 3, 30),
        verbose=False):
    S, states, strat, raw, outs = build(n, d)
    cs = count_structures(states, strat, raw)
    res = []
    for seed in seeds:
        rng = random.Random(seed)
        UB, rho = make_params(states, strat, raw, rng, slack=0.0 if seed % 2 else 0.1)
        for mode in modes:
            for sw in sweeps_list:
                e, spread, tot = solve_design_g(states, strat, raw, outs, UB, rho, mode, sw, len(S.P),
                                                cs)
                res.append((seed, mode, sw, e, spread, tot))
                if verbose:
                    print(f"  n={n} seed {seed} lower bound {mode:5s} sweeps {sw:2d}: max rel |V-h| = {e:.1e}, "
                          f"output spread = {spread:.1e}, success prob = {tot:.4f}", flush=True)
    return len(states), len(set(strat.values())), res


if __name__ == "__main__":
    import time
    for n, seeds in ((6, (1, 2)), (7, (1,))):
        t0 = time.time()
        ns, nst, res = run(n, 2, seeds=seeds, verbose=True)
        print(f"n={n} d=2: {ns} states, {nst} strata (L, j, components); {time.time() - t0:.0f}s", flush=True)
        for seed, mode, sw, e, spread, tot in res:
            assert e < 1e-8 and spread < 1e-8
