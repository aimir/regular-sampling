"""Lemma NC (notes/exact_sampling.md §33).  For a simple graph G_s with degrees s_x (the single-edge
graph of a phase-3 multigraph), the number of ordered pairs of vertex-disjoint ordered 2-paths is
 B_s = F_s^2 - sum_x W_x^2 + 2 sum_{(u,v) ordered edge} (s_v - 1)[2(s_u + s_v - 2) + 2 c_uv]
       + sum_{u != w} [2 c_uw (s_u + s_w - 2) A_uw + 2 c_uw^2] - 2 F_s - 24 Tri_s,
 F_s = sum s(s-1),  W_x = s_x(s_x - 1) + 2 sum_{y~x}(s_y - 1).
N_C = B(M) - B_s (anchors using at least one double half).  Checked by brute force; then the
non-(j,q) part of N_C is measured on multigraphs with equal (j, q) built by moving doubles."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.b_range_multigraph import B_formula as B_M, mult_matrix
from experiments.stage0_q_check import random_multigraph

def B_s_formula(A):
    A = A.astype(np.int64); n = len(A)
    s = A.sum(axis=1)
    F = int((s * (s - 1)).sum())
    W = s * (s - 1) + 2 * (A @ (s - 1))
    A2 = A @ A
    c = A2 - np.diag(np.diag(A2))
    tri = int(np.trace(A2 @ A)) // 6
    t1 = 0
    us, vs = np.nonzero(A)
    t1 = int(((s[vs] - 1) * (2 * (s[us] + s[vs] - 2) + 2 * c[us, vs])).sum())
    off = ~np.eye(n, dtype=bool)
    t2 = int((2 * c * (s[:, None] + s[None, :] - 2) * A)[off].sum() + (2 * c ** 2)[off].sum())
    return F * F - int((W ** 2).sum()) + 2 * t1 + t2 - 2 * F - 24 * tri

def B_s_brute(A):
    n = len(A)
    T = [(u, v, w) for v in range(n) for u in range(n) for w in range(n) if u != w and A[u, v] and A[v, w]]
    return sum(1 for p in T for q in T if len(set(p) | set(q)) == 6)

if __name__ == "__main__":
    rng = random.Random(21)
    for (n, d) in [(10, 3), (12, 4), (14, 5)]:
        for _ in range(4):
            M = mult_matrix(random_multigraph(n, d, rng), n)
            S = (M == 1).astype(np.int64)
            assert B_s_formula(S) == B_s_brute(S)
    print("B_s formula (non-regular simple graph) == brute force on 12 single-edge graphs (n <= 14)")


def nc_spread(n, d, samples, seed):
    from collections import defaultdict
    rng = random.Random(seed)
    groups = defaultdict(list)
    for _ in range(samples):
        M = mult_matrix(random_multigraph(n, d, rng), n)
        k = (M == 2).sum(axis=1); j = int(k.sum()) // 2; q = int((k * (k - 1) // 2).sum())
        NC = B_M(M) - B_s_formula((M == 1).astype(np.int64))
        groups[(j, q)].append((NC, int(k.max())))
    out = []
    for (j, q), lst in groups.items():
        if len(lst) >= 5 and j > 0:
            v = [x for x, _ in lst]; K = max(kk for _, kk in lst)
            out.append((j, q, len(lst), (max(v) - min(v)) / np.mean(v), K))
    return out

if __name__ == "__main__":
    for (n, d) in [(60, 8), (100, 10)]:
        res = nc_spread(n, d, 300, 5)
        for j, q, cnt, spr, K in sorted(res)[:6]:
            print(f"n={n} d={d} (j={j}, q={q}, {cnt} samples, K={K}): N_C relative spread {spr:.2e}; "
                  f"K/(nd)+K^2/(nd^2) = {K/(n*d)+K*K/(n*d*d):.2e}; naive 1/sqrt(j) = {1/np.sqrt(j):.2e}")
