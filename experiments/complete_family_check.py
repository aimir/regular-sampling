"""Lemma B-free (notes/exact_sampling.md §23): for a simple d-regular graph, the number of ordered pairs
of vertex-disjoint (ordered) 2-paths is
  B = F^2 - F(9d^2 - 17d + 10) + 24(2d-3) Tri + 2 Q2,   F = n d (d-1),  Q2 = sum_{u!=w} codeg(u,w)^2
    = ... with Q2 = 8 #C4 + n d (d-1).
Checked by brute force; then B for Paley vs random regular graphs (relative difference)."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.c4_imbalance_check import random_regular, paley, latin_square_graph, b_fast

def B_formula(A):
    A = A.astype(np.int64); n = len(A); d = int(A[0].sum())
    F = n * d * (d - 1)
    A2 = A @ A
    tri = int(np.trace(A2 @ A)) // 6
    off = A2 - np.diag(np.diag(A2))
    Q2 = int((off ** 2).sum())
    return F * F - F * (9 * d * d - 17 * d + 10) + 24 * (2 * d - 3) * tri + 2 * Q2

def B_brute(A):
    n = len(A)
    T = [(u, v, w) for v in range(n) for u in range(n) for w in range(n) if u != w and A[u, v] and A[v, w]]
    return sum(1 for p in T for q in T if len(set(p) | set(q)) == 6)

if __name__ == "__main__":
    for seed in range(3):
        A = random_regular(12, 4, seed); assert B_formula(A) == B_brute(A)
    A = latin_square_graph(5, 3); assert B_formula(A) == B_brute(A)
    print("B formula == brute force (3 random 4-regular n=12, L_3(5))")
    for q in [61, 89, 101]:
        S = paley(q); n = q; d = int(S[0].sum())
        Rs = [random_regular(n, d, s) for s in range(3)]
        BS = B_formula(S); BR = np.mean([B_formula(R) for R in Rs])
        bS = b_fast(S); bR = np.mean([b_fast(R) for R in Rs])
        print(f"Paley({q}) n={n} d={d}: constrained b: {bS/bR-1:+.2e}  |  complete-family B: {BS/BR-1:+.2e}"
              f"  (1/(n d^2) = {1/(n*d*d):.1e})")
    for m, k in [(11, 3), (13, 4)]:
        S = latin_square_graph(m, k); n = m * m; d = int(S[0].sum())
        Rs = [random_regular(n, d, s) for s in range(2)]
        BS = B_formula(S); BR = np.mean([B_formula(R) for R in Rs])
        print(f"L_{k}({m}) n={n} d={d}: complete-family B: {BS/BR-1:+.2e}")
