"""FULL-C probe (exact_sampling.md §113): one-step defect of the product-form MLE bound.

For a residual degree sequence y on m vertices (after removing forced vertices: degree 0, or degree m-1), let
beta = beta*(y) be the beta-model MLE, p_jk = sigmoid(beta_j + beta_k), and define
    U(y) := M*(y) * prod_j P(PB_j = y_j),   M*(y) := prod_{j<k}(1 + e^{beta_j+beta_k}) e^{-sum beta_j y_j},
where PB_j = sum_{k != j} Ber(p_jk) (vertex j's degree law in the fitted model).
Exposing vertex v with neighbour set S (|S| = y_v) gives child_S; define the one-step defect
    Def(y) := sum_S U(child_S) / U(y).
For the TRUE count N, sum_S N(child_S) / N(y) = 1 exactly.  If sup_y Def(y) <= 1 + C/m for a constant C, then
U * prod_m (1 + C/m) is superadditive at every node (no fallback, no non-explicit constants) and its excess at the
root is n^{O(C)}: an exact sampler with explicit constants.  This script measures Def exactly (all children
enumerated) on small m, for typical and atypical sequences, and also N(y)/U(y) (BASE counts) for reference."""
import sys
import itertools
import math
import random
import numpy as np
sys.path.insert(0, ".")


def reduce_seq(y):
    """Remove forced vertices; return (reduced sequence, log of the M-factor contribution) or None if infeasible."""
    y = list(y)
    while True:
        m = len(y)
        if m == 0:
            return y
        if any(v < 0 or v > m - 1 for v in y):
            return None
        if sum(y) % 2:
            return None
        zeros = [i for i, v in enumerate(y) if v == 0]
        if zeros:
            y = [v for i, v in enumerate(y) if i not in set(zeros)]
            continue
        fulls = [i for i, v in enumerate(y) if v == m - 1]
        if fulls:
            i = fulls[0]
            y = [v - 1 for k, v in enumerate(y) if k != i]
            continue
        return y


def beta_star(y, iters=200):
    try:
        with np.errstate(over="ignore", divide="ignore", invalid="ignore"):
            return _beta_star(y, iters)
    except np.linalg.LinAlgError:
        return None, None


def _beta_star(y, iters=200):
    y = np.asarray(y, dtype=float)
    m = len(y)
    lam = y.mean() / (m - 1)
    b = np.full(m, 0.5 * math.log(lam / (1 - lam))) + 0.0
    for _ in range(iters):
        x = b[:, None] + b[None, :]
        p = 1 / (1 + np.exp(-x)); np.fill_diagonal(p, 0)
        F = p.sum(1) - y
        if np.abs(F).max() < 1e-12:
            break
        w = p * (1 - p); np.fill_diagonal(w, 0)
        J = np.diag(w.sum(1)) + w
        step = np.linalg.solve(J, F)
        t = 1.0
        while t > 1e-6:
            nb = b - t * step
            nx = nb[:, None] + nb[None, :]
            npp = 1 / (1 + np.exp(-nx)); np.fill_diagonal(npp, 0)
            if np.abs(npp.sum(1) - y).max() < np.abs(F).max():
                break
            t /= 2
        b = b - t * step
    x = b[:, None] + b[None, :]
    p = 1 / (1 + np.exp(-x)); np.fill_diagonal(p, 0)
    if not np.all(np.isfinite(b)) or np.abs(p.sum(1) - y).max() > 1e-7 or np.abs(b).max() > 30:
        return None, None
    return b, p


def pb_point(probs, k):
    """P(sum of independent Bernoulli(probs) = k), by DP."""
    dist = np.zeros(len(probs) + 1); dist[0] = 1.0
    for q in probs:
        dist[1:] = dist[1:] * (1 - q) + dist[:-1] * q
        dist[0] *= 1 - q
    return dist[k]


def logU(y):
    r = reduce_seq(y)
    if r is None:
        return -math.inf
    if len(r) == 0:
        return 0.0
    b, p = beta_star(r)
    if b is None:
        return -math.inf      # treated as non-graphical (beta* does not exist)
    m = len(r)
    x = b[:, None] + b[None, :]
    iu = np.triu_indices(m, 1)
    logM = np.log1p(np.exp(x[iu])).sum() - float(np.dot(b, r))
    logP = sum(math.log(pb_point(np.delete(p[j], j), r[j])) for j in range(m))
    return logM + logP


BOUNDARY = {"count": 0}


def defect(y, v=0):
    """Exact Def(y). Children that are feasible (positive N) but have no MLE (boundary of the degree polytope)
    are counted in BOUNDARY['count'] and contribute 0 here (their U is undefined in the product form)."""
    y = list(y)
    others = [k for k in range(len(y)) if k != v]
    lu = logU(y)
    tot = 0.0
    for S in itertools.combinations(others, y[v]):
        c = [y[k] - (k in S) for k in others]
        lc = logU(c)
        if lc > -math.inf:
            tot += math.exp(lc - lu)
        elif reduce_seq(c) is not None and count_N(c) > 0:
            BOUNDARY["count"] += 1
    return tot


def count_N(y):
    """Exact number of graphs with degree sequence y (memoised recursion over sorted sequences)."""
    from functools import lru_cache

    @lru_cache(maxsize=None)
    def N(t):
        t = list(t)
        if not t:
            return 1
        if any(v < 0 or v > len(t) - 1 for v in t) or sum(t) % 2:
            return 0
        v = t[0]
        rest = t[1:]
        tot = 0
        for S in itertools.combinations(range(len(rest)), v):
            c = list(rest)
            for k in S:
                c[k] -= 1
            tot += N(tuple(sorted(c, reverse=True)))
        return tot
    return N(tuple(sorted(y, reverse=True)))


def random_graph_degrees(m, p, rng):
    y = [0] * m
    for a, b in itertools.combinations(range(m), 2):
        if rng.random() < p:
            y[a] += 1; y[b] += 1
    return y


def run(ms=(10, 12, 14), reps=12, seed=1, with_N=True):
    rng = random.Random(seed)
    rows = []
    for m in ms:
        for kind in ("regular", "binomial", "spread", "extreme"):
            for r in range(reps if kind != "regular" else 3):
                if kind == "regular":
                    d = rng.choice([2, 3, 4, m // 2 - 1])
                    if (m * d) % 2:
                        d += 1
                    y = [d] * m
                elif kind == "binomial":
                    y = random_graph_degrees(m, rng.uniform(0.2, 0.5), rng)
                elif kind == "spread":
                    # heterogeneous: union of a dense and a sparse part
                    p1, p2 = rng.uniform(0.5, 0.8), rng.uniform(0.05, 0.2)
                    y = [0] * m
                    h = m // 2
                    for a, b in itertools.combinations(range(m), 2):
                        q = p1 if (a < h and b < h) else p2
                        if rng.random() < q:
                            y[a] += 1; y[b] += 1
                else:
                    y = random_graph_degrees(m, rng.uniform(0.2, 0.4), rng)
                    y[0] = max(1, min(m - 2, rng.choice([1, m - 2])))   # one extreme exposed vertex
                    if sum(y) % 2:
                        y[1] += 1 if y[1] < m - 2 else -1
                if reduce_seq(y) is None or len(reduce_seq(y)) != m or logU(y) == -math.inf:
                    continue
                for v in (0, int(np.argmax(y))):
                    D = defect(y, v)
                    ratio = None
                    if with_N and m <= 12:
                        Nn = count_N(y)
                        ratio = Nn / math.exp(logU(y)) if Nn > 0 else 0.0
                    rows.append((m, kind, v, D, ratio, float(np.var(y)), float(np.mean(y))))
    return rows


if __name__ == "__main__":
    rows = run()
    from collections import defaultdict
    agg = defaultdict(list)
    for m, kind, v, D, ratio, var, mean in rows:
        agg[(m, kind)].append((D, ratio, var / max(mean * (1 - mean / (m - 1)), 1e-9)))
    print("one-step defect Def(y) = sum_S U(child_S)/U(y) of the product-form MLE bound (exact enumeration)")
    print(" m  kind      count  min Def  max Def  max (Def-1)*m  N/U range (m<=12)   max var/binom-var")
    for (m, kind), L in sorted(agg.items()):
        Ds = [a for a, _, _ in L]
        Rs = [b for _, b, _ in L if b is not None]
        vr = max(c for _, _, c in L)
        rr = f"[{min(Rs):.3f}, {max(Rs):.3f}]" if Rs else "-"
        print(f"{m:2d}  {kind:8s}  {len(L):5d}  {min(Ds):.4f}   {max(Ds):.4f}   {max((d - 1) * m for d in Ds):8.3f}"
              f"      {rr:18s}  {vr:.2f}")


def defect_mc(y, v=0, samples=400, rng=None):
    """Unbiased importance-sampling estimate of Def(y): S ~ q = P_beta(row_v = S | |S| = y_v) with beta = beta*(y)."""
    rng = rng or np.random.default_rng(0)
    r = reduce_seq(y)
    assert r is not None and len(r) == len(y)
    b, p = beta_star(y)
    m = len(y)
    others = [k for k in range(m) if k != v]
    pr = np.array([p[v, k] for k in others])
    k = y[v]
    # suffix DP for conditional Bernoulli sampling: T[i][c] = P(sum_{l>=i} X_l = c)
    L = len(others)
    T = np.zeros((L + 1, k + 2)); T[L, 0] = 1.0
    for i in range(L - 1, -1, -1):
        T[i, 0] = T[i + 1, 0] * (1 - pr[i])
        T[i, 1:k + 1] = T[i + 1, 1:k + 1] * (1 - pr[i]) + T[i + 1, 0:k] * pr[i]
    Pk = T[0, k]
    lu = logU(y)
    vals = []
    for _ in range(samples):
        S, need = [], k
        for i in range(L):
            if need == 0:
                break
            take = pr[i] * T[i + 1, need - 1] / T[i, need]
            if rng.random() < take:
                S.append(others[i]); need -= 1
        Sset = set(S)
        logq = sum(math.log(pr[i]) if others[i] in Sset else math.log(1 - pr[i]) for i in range(L)) - math.log(Pk)
        c = [y[j] - (j in Sset) for j in others]
        lc = logU(c)
        vals.append(0.0 if lc == -math.inf else math.exp(lc - lu - logq))
    vals = np.array(vals)
    return vals.mean(), vals.std() / math.sqrt(len(vals))


def run_mc(ms=(20, 40, 80), seed=2, per=4, samples=300):
    rng = random.Random(seed)
    nrng = np.random.default_rng(seed)
    out = []
    for m in ms:
        for kind in ("regular", "binomial", "spread", "extreme"):
            done = 0
            while done < per:
                if kind == "regular":
                    d = rng.choice([3, max(3, m // 8), m // 3])
                    if (m * d) % 2:
                        d += 1
                    y = [d] * m
                elif kind == "binomial":
                    y = random_graph_degrees(m, rng.uniform(0.1, 0.5), rng)
                elif kind == "spread":
                    p1, p2 = rng.uniform(0.5, 0.8), rng.uniform(0.03, 0.15)
                    y = [0] * m; h = m // 2
                    for a, b2 in itertools.combinations(range(m), 2):
                        q = p1 if (a < h and b2 < h) else p2
                        if rng.random() < q:
                            y[a] += 1; y[b2] += 1
                else:
                    y = random_graph_degrees(m, rng.uniform(0.15, 0.4), rng)
                    y[0] = rng.choice([1, 2, m - 3, m - 2])
                    if sum(y) % 2:
                        y[1] += 1 if y[1] < m - 2 else -1
                rr = reduce_seq(y)
                if rr is None or len(rr) != m or beta_star(y)[0] is None:
                    continue
                v = 0 if kind != "spread" else int(np.argmax(y))
                D, se = defect_mc(y, v, samples, nrng)
                out.append((m, kind, D, se))
                done += 1
    return out


def adversarial(m, seed=0, steps=150, start=None):
    """Hill-climb over degree sequences on m vertices (exact Def), maximising max over exposure choices
    {lowest index, max degree, min degree} of Def(y)."""
    rng = random.Random(seed)
    def score(y):
        rr = reduce_seq(y)
        if rr is None or len(rr) != m or beta_star(y)[0] is None:
            return -1.0, None
        best = (-1.0, None)
        for v in sorted(set([0, int(np.argmax(y)), int(np.argmin(y))])):
            D = defect(y, v)
            if D > best[0]:
                best = (D, v)
        return best
    y = start or random_graph_degrees(m, 0.4, rng)
    while score(y)[0] < 0:
        y = random_graph_degrees(m, rng.uniform(0.2, 0.6), rng)
    cur, v = score(y)
    for _ in range(steps):
        z = list(y)
        a, b = rng.sample(range(m), 2)
        if rng.random() < 0.5:
            z[a] += 1; z[b] -= 1
        else:
            s = rng.choice([-1, 1]); z[a] += s; z[b] += s
        sc, vv = score(z)
        if sc >= cur:
            y, cur, v = z, sc, vv
    return cur, y, v


def beta_spread(y):
    b, _ = beta_star(y)
    return None if b is None else float(b.max() - b.min())


def adversarial_tame(m, cmax, seed=0, steps=100):
    """As adversarial(), restricted to sequences whose MLE spread is <= cmax (and whose children all have an MLE)."""
    rng = random.Random(seed)
    def score(y):
        rr = reduce_seq(y)
        if rr is None or len(rr) != m:
            return -1.0, None
        sp = beta_spread(y)
        if sp is None or sp > cmax:
            return -1.0, None
        best = (-1.0, None)
        for v in sorted(set([0, int(np.argmax(y)), int(np.argmin(y))])):
            BOUNDARY["count"] = 0
            D = defect(y, v)
            if BOUNDARY["count"]:
                return -1.0, None
            if D > best[0]:
                best = (D, v)
        return best
    y = random_graph_degrees(m, 0.4, rng)
    while score(y)[0] < 0:
        y = random_graph_degrees(m, rng.uniform(0.25, 0.55), rng)
    cur, v = score(y)
    for _ in range(steps):
        z = list(y)
        a, b = rng.sample(range(m), 2)
        if rng.random() < 0.5:
            z[a] += 1; z[b] -= 1
        else:
            s = rng.choice([-1, 1]); z[a] += s; z[b] += s
        sc, vv = score(z)
        if sc >= cur:
            y, cur, v = z, sc, vv
    return cur, y, v, beta_spread(y)
