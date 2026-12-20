"""Do exact couplings of uniform bipartite realizations exist along single moves?

(H) hinge:     margins (r, c) vs (r, c - e_x + e_y):  H' = H - ux + uy for some row u.
(M) monotone:  margins (r, c) vs (r + e_a + e_a', c + e_b + e_b'):  H subset of H', |H' - H| = 2.

A coupling of the two uniform laws supported on such pairs exists iff a transportation
problem is feasible (max-flow with supplies |Omega'| and demands |Omega|).  Both properties
together give gap(M) >= 1/8 for the cut chain (notes/fqw_port.md, section 6).

Usage: python experiments/bipartite_couplings.py --max-m 4 --max-n 4
"""
import argparse
import sys
from itertools import combinations, product
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.sparse.csgraph import maximum_flow

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.enumerate import binary_matrices  # noqa: E402


def coupling_exists(A, B, related):
    """Uniform on A and uniform on B coupled along `related(a, b)`?"""
    nA, nB = len(A), len(B)
    if nA == 0 or nB == 0:
        return None
    src, sink = 0, nA + nB + 1
    rows, cols, cap = [], [], []
    for i in range(nA):
        rows.append(src); cols.append(1 + i); cap.append(nB)
    for j in range(nB):
        rows.append(1 + nA + j); cols.append(sink); cap.append(nA)
    big = nA * nB
    Bset = {b: j for j, b in enumerate(B)}
    for i, a in enumerate(A):
        for b in related(a):
            j = Bset.get(b)
            if j is not None:
                rows.append(1 + i); cols.append(1 + nA + j); cap.append(big)
    G = sp.csr_matrix((np.array(cap, dtype=np.int32), (rows, cols)), shape=(sink + 1, sink + 1))
    return maximum_flow(G, src, sink).flow_value == nA * nB


def hinge_neighbours(x, m, n, cx, cy):
    out = []
    for u in range(m):
        if x >> (u * n + cx) & 1 and not x >> (u * n + cy) & 1:
            out.append(x ^ (1 << (u * n + cx)) ^ (1 << (u * n + cy)))
    return out


def plus_two_neighbours(x, m, n, ra, ra2, cb, cb2):
    out = []
    for (u1, v1), (u2, v2) in (((ra, cb), (ra2, cb2)), ((ra, cb2), (ra2, cb))):
        b1, b2 = u1 * n + v1, u2 * n + v2
        if not x >> b1 & 1 and not x >> b2 & 1:
            out.append(x | (1 << b1) | (1 << b2))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-m", type=int, default=4)
    ap.add_argument("--max-n", type=int, default=4)
    a = ap.parse_args()
    stats = {"H": [0, 0], "M": [0, 0]}
    fails = {"H": [], "M": []}
    for m in range(2, a.max_m + 1):
        for n in range(2, a.max_n + 1):
            for r in product(range(n + 1), repeat=m):
                if list(r) != sorted(r, reverse=True):
                    continue  # rows up to symmetry
                for c in product(range(m + 1), repeat=n):
                    if sum(c) != sum(r):
                        continue
                    A = binary_matrices(r, c)
                    if not A:
                        continue
                    # (H)
                    for cx in range(n):
                        for cy in range(n):
                            if cx == cy:
                                continue
                            c2 = list(c); c2[cx] -= 1; c2[cy] += 1
                            if c2[cx] < 0 or c2[cy] > m:
                                continue
                            B = binary_matrices(r, c2)
                            ok = coupling_exists(A, B, lambda x: hinge_neighbours(x, m, n, cx, cy))
                            if ok is None:
                                continue
                            stats["H"][0] += 1
                            if not ok:
                                stats["H"][1] += 1
                                fails["H"].append((r, c, cx, cy, len(A), len(B)))
                    # (M)
                    for ra, ra2 in combinations(range(m), 2):
                        for cb, cb2 in combinations(range(n), 2):
                            r2 = list(r); r2[ra] += 1; r2[ra2] += 1
                            c2 = list(c); c2[cb] += 1; c2[cb2] += 1
                            if max(r2) > n or max(c2) > m:
                                continue
                            B = binary_matrices(r2, c2)
                            ok = coupling_exists(A, B, lambda x: plus_two_neighbours(x, m, n, ra, ra2, cb, cb2))
                            if ok is None:
                                continue
                            stats["M"][0] += 1
                            if not ok:
                                stats["M"][1] += 1
                                fails["M"].append((r, c, (ra, ra2), (cb, cb2), len(A), len(B)))
    for k in stats:
        print(f"({k}) tested {stats[k][0]} margin pairs, coupling fails in {stats[k][1]}")
        for f in fails[k][:8]:
            print("    ", f)


if __name__ == "__main__":
    main()
