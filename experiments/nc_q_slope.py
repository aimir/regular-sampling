"""Fourth review (notes/exact_sampling.md §60): dependence of N_C = B(M) - B_s on q at fixed j.
Prediction: dN_C/dq ~ -16 F_s ~ -16 n d^2 (from F_s = sum a(a-1) containing +4 sum k^2 = 4(2j + 2q))."""
import sys, random
import numpy as np
from collections import defaultdict
sys.path.insert(0, ".")
from experiments.nc_check import B_s_formula
from experiments.b_range_multigraph import B_formula as B_M, mult_matrix
from experiments.stage0_q_check import random_multigraph

if __name__ == "__main__":
    rng = random.Random(3)
    for (n, d) in [(60, 10), (100, 12)]:
        g = defaultdict(list)
        for _ in range(400):
            M = mult_matrix(random_multigraph(n, d, rng), n)
            k = (M == 2).sum(axis=1); j = int(k.sum()) // 2; q = int((k * (k - 1) // 2).sum())
            g[j].append((q, B_M(M) - B_s_formula((M == 1).astype(np.int64))))
        slopes = []
        for j, lst in g.items():
            qs = np.array([x for x, _ in lst]); ns = np.array([y for _, y in lst], dtype=float)
            if len(lst) >= 15 and qs.std() > 0:
                slopes.append(np.polyfit(qs, ns, 1)[0])
        print(f"n={n} d={d}: fitted dN_C/dq over {len(slopes)} j-groups: median {np.median(slopes):.3g}; "
              f"prediction -16 n d^2 = {-16*n*d*d:.3g}; N_C/B ~ 16 j/(n d) share; relative slope per q "
              f"{np.median(slopes)/(n*n*d**4):.2e} vs 16/(n d^2) = {16/(n*d*d):.2e}")
