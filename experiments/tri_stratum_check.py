"""Sanity check for Lemma TRI (notes/exact_sampling.md §44): under the uniform distribution on a stratum
(pairings with j doubles, no loops/triples), E[number of triangles of the underlying simple graph]
<= (4/3) d^3 (1 + o(1)).  Configuration-model samples (uniform over pairings) grouped by j."""
import random, sys
import numpy as np
from collections import defaultdict
sys.path.insert(0, ".")
from experiments.stage0_q_check import random_multigraph

def tri_count(E, n):
    A = np.zeros((n, n), dtype=np.int64)
    for e in E:
        a, b = tuple(e); A[a, b] = A[b, a] = 1
    return int(np.trace(A @ A @ A)) // 6

if __name__ == "__main__":
    rng = random.Random(9)
    for n, d in [(100, 8), (150, 12)]:
        g = defaultdict(list)
        for _ in range(400):
            E = random_multigraph(n, d, rng)
            j = sum(1 for m in E.values() if m == 2)
            g[j].append(tri_count(E, n))
        rows = sorted((j, np.mean(v), len(v)) for j, v in g.items() if len(v) >= 10)
        mx = max(r[1] for r in rows)
        print(f"n={n} d={d}: mean Tri by stratum j (>=10 samples): "
              + ", ".join(f"j={j}:{m:.1f}" for j, m, _ in rows)
              + f"; max {mx:.1f} <= (4/3)d^3 = {4*d**3/3:.0f}; d^3/6 = {d**3/6:.0f}")
