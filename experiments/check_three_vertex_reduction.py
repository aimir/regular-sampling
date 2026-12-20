"""Check that every graph three-vertex model has exactly the same K3 spectrum as its FQW
equivalent (regsamp.three_vertex.fqw_equivalent).  Usage: --max-cols 7."""
import argparse
import sys
from itertools import combinations_with_replacement
from pathlib import Path

import numpy as np
import scipy.linalg as la

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.three_vertex import (fqw_equivalent, three_vertex_blocks,  # noqa: E402
                                  three_vertex_states)


def spectrum(p, q, D, tri):
    S = three_vertex_states(p, q, D, tri)
    if not S:
        return np.array([])
    K = sum(B.dense() for B in three_vertex_blocks(S)) / 3
    return np.sort(la.eigvalsh(K))


ap = argparse.ArgumentParser()
ap.add_argument("--max-cols", type=int, default=6)
a = ap.parse_args()
checked = maxdiff = 0
by_e = {}
for tot in range(a.max_cols + 1):
    for p in range(tot + 1):
        q = tot - p
        for D in combinations_with_replacement(range(p + q + 3), 3):
            g = spectrum(p, q, D, True)
            if len(g) == 0:
                continue
            p2, q2, D2 = fqw_equivalent(p, q, D)
            b = spectrum(p2, q2, D2, False)
            assert len(b) == len(g), (p, q, D, len(g), len(b))
            maxdiff = max(maxdiff, float(np.abs(g - b).max()))
            checked += 1
            e = (sum(D) - p - 2 * q) // 2
            by_e[e] = by_e.get(e, 0) + 1
print(f"{checked} non-empty graph models (by triangle edge count: {dict(sorted(by_e.items()))}); "
      f"max |eigenvalue difference| vs FQW model = {maxdiff:.2e}")
