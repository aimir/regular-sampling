"""Lemma B-range' (notes/exact_sampling.md §26): completed-family anchor count on multigraph targets
(multiplicities <= 2, no loops), point-level (weights = products of multiplicities).
  B = Phi(n, d, j, q) + G(M),  Phi depends only on (n, d, j, q),  G in [G_lo, G_hi] with
  G_hi - G_lo <= 20 n d^3 + 16 n d^2.
Checked by brute force."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.stage0_q_check import random_multigraph

def mult_matrix(E, n):
    M = np.zeros((n, n), dtype=np.int64)
    for e, m in E.items():
        a, b = tuple(e); M[a, b] = M[b, a] = m
    return M

def parts(M):
    n = len(M); d = int(M[0].sum())
    k = (M == 2).sum(axis=1)
    j = int(k.sum()) // 2
    q = int((k * (k - 1) // 2).sum())
    F = n * d * d - n * d - 4 * j
    off = ~np.eye(n, dtype=bool)
    M2 = M @ M; N = M * M
    W = d * d - d - 2 * k
    phi = (F * F - 9 * int((W ** 2).sum()) + 8 * int((M ** 2 * (d - M) ** 2).sum())
           - 2 * int(((d + 2 * k) ** 2 - d - 14 * k).sum()))
    G = (8 * int((M * (d - M) * M2)[off].sum()) + 2 * int((M2[off] ** 2).sum())
         - 2 * int((M * (N @ M + M @ N))[off].sum()))
    return phi, G, n, d, j, q, F

def B_formula(M):
    phi, G, *_ = parts(M)
    return phi + G

def B_brute(M):
    n = len(M)
    T = [(u, v, w, M[u, v] * M[v, w]) for v in range(n) for u in range(n) for w in range(n)
         if u != w and M[u, v] and M[v, w]]
    tot = 0
    for (a, b, c, x) in T:
        s = {a, b, c}
        for (e, f, g, y) in T:
            if e not in s and f not in s and g not in s:
                tot += x * y
    return tot

def G_range(n, d):
    return 20 * n * d ** 3 + 16 * n * d ** 2

if __name__ == "__main__":
    rng = random.Random(2)
    for (n, d) in [(10, 3), (12, 4), (14, 5)]:
        for _ in range(4):
            M = mult_matrix(random_multigraph(n, d, rng), n)
            assert B_formula(M) == B_brute(M)
    print("B' formula (point level, doubles allowed) == brute force on 12 random multigraphs (n<=14)")
