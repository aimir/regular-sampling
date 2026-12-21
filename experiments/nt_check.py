"""Lemma NT (notes/exact_sampling.md §45): for a simple d-regular graph, the number of completed
triple-source anchors (ordered edge (u,v); ordered 2-path u2-u-u3 with u2,u3 in N(u)\\{v}; ordered 2-path
v2-v-v3 with v2,v3 in N(v)\\{u}; all six vertices distinct) is
   N_T = sum_{ordered edges} [ ((d-1)(d-2))^2 - 4 c_uv (d-2)^2 + 2 c_uv (c_uv - 1) ],
hence max N_T - N_T(y) <= (24 (d-2)^2 + 12) Tri(y)."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.c4_imbalance_check import random_regular, latin_square_graph, paley

def nt_formula(A):
    A = A.astype(np.int64); d = int(A[0].sum())
    C = A @ A
    us, vs = np.nonzero(A)
    c = C[us, vs]
    return int((((d - 1) * (d - 2)) ** 2 - 4 * c * (d - 2) ** 2 + 2 * c * (c - 1)).sum())

def nt_brute(A):
    n = len(A); cnt = 0
    N = [list(np.flatnonzero(A[x])) for x in range(n)]
    for u in range(n):
        for v in N[u]:
            Lu = [w for w in N[u] if w != v]; Lv = [w for w in N[v] if w != u]
            for u2 in Lu:
                for u3 in Lu:
                    if u3 == u2: continue
                    for v2 in Lv:
                        for v3 in Lv:
                            if v3 != v2 and len({u, v, u2, u3, v2, v3}) == 6:
                                cnt += 1
    return cnt

if __name__ == "__main__":
    for name, A in [("rand(12,4)", random_regular(12, 4, 0)), ("rand(14,5)", random_regular(14, 6, 1)),
                    ("L_3(5)", latin_square_graph(5, 3)), ("Paley(13)", paley(13))]:
        assert nt_formula(A) == nt_brute(A), name
    print("N_T formula == brute force on rand(12,4), rand(14,6), L_3(5), Paley(13)")
