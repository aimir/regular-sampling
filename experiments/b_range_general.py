"""Lemma B-range'' (notes/exact_sampling.md §51): completed-family anchor count for loopless multigraph
targets with ANY multiplicities (point level), written purely in M (sigma_v = sum_x M_xv^2, N = M o M):
  B = F^2 - 9 sum_x (d^2 - sigma_x)^2
      + 2 sum_{u,v} M_uv (d - M_uv) [4 M_uv (d - M_uv) + 2 (M^2)_uv]
      + sum_{u!=w} (M^2)_uw [4 M_uw (d - M_uw) + 2 (M^2)_uw]
      - 2 [ sum_v (sigma_v^2 - sum_u M_uv^4) + sum_{u!=w} M_uw ((NM)_uw + (MN)_uw) ],
  F = sum_v (d^2 - sigma_v).   Checked by brute force on multigraphs with triples."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.b_range_multigraph import B_brute
from experiments.f_triple_check import random_pairing_triples

def B_general(M):
    M = M.astype(np.int64); n = len(M); d = int(M[0].sum())
    sig = (M ** 2).sum(axis=1)
    F = int((d * d - sig).sum())
    M2 = M @ M; N = M * M
    off = ~np.eye(n, dtype=bool)
    t_pair = 2 * int((M * (d - M) * (4 * M * (d - M) + 2 * M2)).sum())
    t_end = int((M2 * (4 * M * (d - M) + 2 * M2))[off].sum())
    t_tri = 2 * (int((sig ** 2 - (M ** 4).sum(axis=0)).sum()) + int((M * (N @ M + M @ N))[off].sum()))
    return F * F - 9 * int(((d * d - sig) ** 2).sum()) + t_pair + t_end - t_tri

if __name__ == "__main__":
    rng = random.Random(71)
    cnt = 0
    for (n, d) in [(8, 4), (9, 4), (10, 5), (12, 4)]:
        for _ in range(3):
            mate, _ = random_pairing_triples(n, d, rng)
            M = np.zeros((n, n), dtype=np.int64)
            for p in range(n * d):
                M[p // d, mate[p] // d] += 1
            assert B_general(M) == B_brute(M), (n, d)
            cnt += 1
    print(f"B'' general-multiplicity formula == brute force on {cnt} multigraphs with triples")
