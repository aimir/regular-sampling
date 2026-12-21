"""Lemma B-loop (notes/exact_sampling.md §38): inverse anchor count of the completed loop switching at a
target y: weighted non-loop 2-paths (x, v, z), x != z (weight M_xv M_vz), times oriented non-loop pairs
(a, b) with {x, v, z, a, b} distinct.
  B_L = F * 2N1 - sum_P w(P) [ sum_{u in P} 2(d - 2 l_u) - 2(M_xv + M_vz + M_xz) ],
evaluated in closed form:
  sum_P w(P) sum_{u in P} 2(d-2l_u) = 2 sum_u (d - 2 l_u) W_u,
  W_u = [(d-2l_u)^2 - sum_y M_uy^2] + 2 sum_y M_uy (d - 2 l_y - M_uy),
  sum_P w(P)(M_xv + M_vz) = 2 sum_{x,v} M_xv^2 (d - 2 l_v - M_xv),
  sum_P w(P) M_xz = sum_{x != z} (M^2)_xz M_xz = tr(M^3)."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.f_loop_check import random_pairing_loops

def B_loop_formula(M, l, n, d):
    s = d - 2 * l
    N1 = n * d // 2 - int(l.sum())
    F = int((s ** 2 - (M ** 2).sum(axis=1)).sum())
    W = s ** 2 - (M ** 2).sum(axis=1) + 2 * (M * (s[None, :] - M)).sum(axis=1)
    t1 = 2 * int((s * W).sum())
    t2 = 2 * int((M ** 2 * (s[None, :] - M)).sum())
    t3 = int(np.trace(M @ M @ M))
    return F * 2 * N1 - (t1 - 2 * (t2 + t3))

def B_loop_brute(M, l, n, d):
    tot = 0
    P = [(x, v, z, M[x, v] * M[v, z]) for v in range(n) for x in range(n) for z in range(n)
         if x != z and M[x, v] and M[v, z]]
    Q = [(a, b, M[a, b]) for a in range(n) for b in range(n) if M[a, b]]
    for (x, v, z, w) in P:
        for (a, b, m) in Q:
            if len({x, v, z, a, b}) == 5:
                tot += w * m
    return tot

if __name__ == "__main__":
    rng = random.Random(51)
    for (n, d) in [(8, 3), (10, 3), (9, 4), (12, 5)]:
        for _ in range(3):
            mate, M, l = random_pairing_loops(n, d, rng)
            assert B_loop_formula(M, l, n, d) == B_loop_brute(M, l, n, d)
        print(f"n={n} d={d}: B_loop formula == brute force (3 targets with loops)")
