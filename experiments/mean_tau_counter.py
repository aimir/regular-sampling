"""§72: MEAN-tau fails in the worst case. The anchor-mean of the codegree of 3-path endpoints, which drives
the source-side triangle creation in Delta tau, is ~ d^2/n for a random d-regular graph but ~ d/2 for a
triangle-free union of C5 blow-ups. So it is not controlled by (j, q, tau)."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.c4_imbalance_check import random_regular

def c5_blowup_union(n, d):
    """Disjoint copies of the C5 blow-up with parts of size d/2 (d even, n divisible by 5d/2): d-regular
    and triangle-free."""
    s = d // 2; blk = 5 * s; assert n % blk == 0
    A = np.zeros((n, n), dtype=np.int64)
    for b in range(n // blk):
        base = b * blk
        for i in range(5):
            P = range(base + i * s, base + (i + 1) * s); Q = range(base + ((i + 1) % 5) * s, base + ((i + 1) % 5 + 1) * s)
            for x in P:
                for y in Q:
                    A[x, y] = A[y, x] = 1
    return A

def stats(A):
    A2 = A @ A; A3 = A2 @ A
    tri = int(np.trace(A3)) // 6
    # walk-based anchor mean of codeg(u2, v2) over 3-walks u2-u1-v1-v2 with u2 != v2
    off = ~np.eye(len(A), dtype=bool)
    num = int((A3 * A2)[off].sum()); den = int(A3[off].sum())
    return tri, num / den

if __name__ == "__main__":
    n, d = 200, 8
    for name, A in [("random", random_regular(n, d, 0)), ("C5 blow-ups", c5_blowup_union(n, d))]:
        assert (A.sum(1) == d).all()
        tri, m = stats(A)
        print(f"{name:12s} n={n} d={d}: Tri={tri}, anchor-mean codeg(3-path ends)={m:.3f} "
              f"(d^2/n={d*d/n:.3f}, d/2={d/2})")
