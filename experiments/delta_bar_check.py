"""R1-c sanity check (notes/exact_sampling.md §62): anchor-weighted mean of Delta = k_{c1} + k_{c2}
(centres of the two 2-paths) over completed anchors, Delta_bar(y) = sum_{(P1,P2) disjoint} w1 w2 (k_c1 + k_c2) / B.
Computed exactly: for each weighted 2-path P1 = (u,c,w), #weighted P2 disjoint = F - meet(P1) with
meet = W_u + W_c + W_w - W_uc - W_cw - W_uw + W_ucw (point-level weights).  Group by (j, q): compare the
within-group spread with the across-group spread and with 1/(nd)."""
import sys, random
import numpy as np
from collections import defaultdict
sys.path.insert(0, ".")
from experiments.b_range_multigraph import mult_matrix, B_formula
from experiments.stage0_q_check import random_multigraph

def delta_bar(M, d):
    n = len(M)
    k = (M == 2).sum(axis=1)
    sig = (M ** 2).sum(axis=1)
    Wx = 3 * (d * d - sig)
    M2 = M @ M
    Wxy = 4 * M * (d - M) + 2 * M2
    F = int((d * d - sig).sum())
    num = 0; tot = 0
    for c in range(n):
        nb = np.flatnonzero(M[c])
        for u in nb:
            for w in nb:
                if u == w: continue
                w1 = int(M[u, c] * M[c, w])
                meet = Wx[u] + Wx[c] + Wx[w] - Wxy[u, c] - Wxy[c, w] - Wxy[u, w] \
                    + 2 * (M[u, c] * M[c, w] + M[u, c] * M[u, w] + M[u, w] * M[c, w])
                cnt = w1 * (F - int(meet))
                tot += cnt; num += cnt * int(k[c])
    assert tot == B_formula(M)
    return 2 * num / tot

if __name__ == "__main__":
    rng = random.Random(17)
    for (n, d) in [(50, 8), (80, 10)]:
        g = defaultdict(list); allv = []
        for _ in range(300):
            M = mult_matrix(random_multigraph(n, d, rng), n)
            k = (M == 2).sum(axis=1); j = int(k.sum()) // 2; q = int((k * (k - 1) // 2).sum())
            v = delta_bar(M, d); g[(j, q)].append(v); allv.append(v)
        within = [np.ptp(v) / np.mean(v) for v in g.values() if len(v) >= 5]
        print(f"n={n} d={d}: Delta_bar across all samples: rel spread {np.ptp(allv)/np.mean(allv):.3f}; "
              f"within (j,q) groups ({len(within)} groups >=5): median rel spread {np.median(within):.2e}, "
              f"max {max(within):.2e}; 1/(nd) = {1/(n*d):.1e}")
