"""Exact decomposition of B_s (notes/exact_sampling.md §60, pc_c_full IV.2(2)).
G_s simple, degrees a_x = d - 2k_x.  B_s = Prof + Corr + Cyc with
 Prof = F^2 - sum p_x^2 + 8 p(d) sum_y k_y a_y - 16 sum_y k_y^2 a_y + 4 sum a(a-1)(a-2)
        + 4 d sum a(a-1) - 8 (d-1) sum k a - 2F,      F = sum a(a-1),  p(s) = s(s + 2d - 3), p_x = p(a_x)
 Corr = -8 R_a - 16 R_b + 16 R_2,
        R_a = sum_{(x,y) ordered edges} (p(d) - p_x) k_y,  R_b = sum_{y != y'} k_y k_y' c_{yy'},
        R_2 = sum_{(u,v) ordered edges} k_u k_v
 Cyc  = 4 sum_{(u,v)} (a_v - 1) c_uv + sum_{u!=w} 2 c_uw (a_u + a_w - 2) A_uw + 2 sum_{u!=w} c_uw^2 - 24 Tri.
Prof depends only on the multiset {k_x} (given n, d).  Bounds: 0 <= R_a <= 8d R_2, 0 <= R_b <= 2j d^2 kmax,
0 <= R_2 <= 2j d kmax.  Checked on single-edge graphs of random multigraphs."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.nc_check import B_s_formula
from experiments.b_range_multigraph import mult_matrix
from experiments.stage0_q_check import random_multigraph

def k_vec(M):
    return (M == 2).sum(axis=1).astype(np.int64)

def decomp(M, d):
    k = (M == 2).sum(axis=1).astype(np.int64)
    A = (M == 1).astype(np.int64); a = A.sum(axis=1)
    assert (a == d - 2 * k).all()
    p = lambda s: s * (s + 2 * d - 3)
    px = p(a); pd = p(d)
    F = int((a * (a - 1)).sum())
    prof = (F * F - int((px ** 2).sum()) + 8 * pd * int((k * a).sum()) - 16 * int((k ** 2 * a).sum())
            + 4 * int((a * (a - 1) * (a - 2)).sum()) + 4 * d * int((a * (a - 1)).sum())
            - 8 * (d - 1) * int((k * a).sum()) - 2 * F)
    us, vs = np.nonzero(A)
    Ra = int(((pd - px[us]) * k[vs]).sum())
    C = A @ A; c = C - np.diag(np.diag(C))
    Rb = int((np.outer(k, k) * c).sum())
    R2 = int((k[us] * k[vs]).sum())
    corr = -8 * Ra - 16 * Rb + 16 * R2
    tri = int(np.trace(C @ A)) // 6
    off = ~np.eye(len(A), dtype=bool)
    cyc = (4 * int(((a[vs] - 1) * c[us, vs]).sum()) + int((2 * c * (a[:, None] + a[None, :] - 2) * A)[off].sum())
           + 2 * int((c ** 2)[off].sum()) - 24 * tri)
    j = int(k.sum()) // 2; kmax = int(k.max())
    return prof, corr, cyc, Ra, Rb, R2, j, kmax, B_s_formula(A)

if __name__ == "__main__":
    rng = random.Random(5)
    worst = 0.0
    for (n, d) in [(30, 6), (40, 8), (60, 10), (100, 12)]:
        for _ in range(10):
            M = mult_matrix(random_multigraph(n, d, rng), n)
            prof, corr, cyc, Ra, Rb, R2, j, kmax, Bs = decomp(M, d)
            assert Bs == prof + corr + cyc
            assert 0 <= Ra <= 8 * d * R2 and 0 <= Rb <= 2 * j * d * d * kmax and 0 <= R2 <= 2 * j * d * kmax
            sk2 = int((k_vec(M) ** 2).sum())
            assert R2 <= d * sk2 and Rb <= d * d * sk2   # spectral bounds (§70)
            bound = 64 * d * R2 + 16 * Rb + 16 * R2
            worst = max(worst, abs(corr) / max(bound, 1))
    print(f"B_s = Prof + Corr + Cyc exact on 40 graphs; R_a, R_b, R_2 bounds (incl. spectral R_2 <= d sum k^2, R_b <= d^2 sum k^2) hold; max |Corr|/bound = {worst:.3f}")
