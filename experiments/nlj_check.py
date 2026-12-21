"""Lemma N-LJ (notes/exact_sampling.md §53): loop-jump anchors at a phase-L target:
weighted 2-path (x, v, z), x != z (weight M_xv M_vz), times non-loop pairs (x, b) with b not in {v, z}
(weight M_xb).  Formula:  N_LJ = sum_{x,v} M_xv (s_x - M_xv)(s_v - M_xv) - tr(M^3),  s_x = d - 2 l_x."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.f_loop_check import random_pairing_loops

def nlj_formula(M, l, d):
    s = d - 2 * l
    return int((M * (s[:, None] - M) * (s[None, :] - M)).sum()) - int(np.trace(M @ M @ M))

def nlj_brute(M):
    n = len(M); tot = 0
    for x in range(n):
        for v in range(n):
            if not M[x, v]: continue
            for z in range(n):
                if z == x or not M[v, z]: continue
                for b in range(n):
                    if b in (v, z, x) or not M[x, b]: continue
                    tot += M[x, v] * M[v, z] * M[x, b]
    return tot

if __name__ == "__main__":
    rng = random.Random(91)
    c = 0
    for (n, d) in [(8, 3), (10, 3), (9, 4), (12, 5)]:
        for _ in range(3):
            mate, M, l = random_pairing_loops(n, d, rng)
            assert nlj_formula(M, l, d) == nlj_brute(M)
            c += 1
    print(f"N_LJ formula == brute force on {c} targets with loops")
