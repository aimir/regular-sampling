"""Lemma NT'' (§71): exact overlap formula for multigraph targets. For an ordered adjacent pair (u, v),
O_uv := sum over ordered (u2,u3,v2,v3), u2!=u3, v2!=v3, none in {u,v}, {u2,u3} meets {v2,v3}, of
M_uu2 M_uu3 M_vv2 M_vv3. Claim (inclusion-exclusion over the 4 placements; only two pairwise intersections
are possible):
 O_uv = 4 S1 - 2 S2,
 S1 = sum_w M_uw M_vw (d - M_uv - M_uw)(d - M_uv - M_vw),  S2 = c_uv^2 - sum_w M_uw^2 M_vw^2,  c = (M^2)_uv."""
import itertools, sys
import numpy as np
sys.path.insert(0, ".")
from experiments.nt_multi_check import loopless_multigraph

def O_brute(M, u, v):
    n = len(M); L = [x for x in range(n) if x not in (u, v)]; tot = 0
    for u2, u3 in itertools.permutations(L, 2):
        if not (M[u, u2] and M[u, u3]): continue
        for v2, v3 in itertools.permutations(L, 2):
            if M[v, v2] and M[v, v3] and len({u2, u3, v2, v3}) < 4:
                tot += M[u, u2] * M[u, u3] * M[v, v2] * M[v, v3]
    return tot

def O_formula(M, u, v):
    d = int(M[0].sum()); m = M[u, v]
    S1 = int((M[u] * M[v] * (d - m - M[u]) * (d - m - M[v])).sum())
    c = int((M[u] * M[v]).sum())
    S2 = c * c - int((M[u] ** 2 * M[v] ** 2).sum())
    return 4 * S1 - 2 * S2

if __name__ == "__main__":
    rng = np.random.default_rng(7); cnt = 0
    for (n, d) in [(8, 3), (9, 4), (10, 5), (8, 6)]:
        for _ in range(3):
            M = loopless_multigraph(n, d, rng)
            for u in range(n):
                for v in range(n):
                    if M[u, v]:
                        assert O_brute(M, u, v) == O_formula(M, u, v), (n, d, u, v); cnt += 1
    print(f"O_uv formula == brute force on {cnt} adjacent ordered pairs of 12 random multigraphs")
