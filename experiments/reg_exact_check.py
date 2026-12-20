"""Exact uniformity check of the REG switching framework at tiny sizes (notes §9.4).
Computes the exact output law of phases 1 (loops) and 3 (double edges, classes A and B, cycling)
and checks it is uniform over simple pairings, hence over graphs.
Usage: python experiments/reg_exact_check.py n d
"""
import sys
from collections import Counter
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.reg_framework import reg_exact_law  # noqa: E402

n, d = map(int, sys.argv[1:3])
S, out1, out3, (UB3, LB3) = reg_exact_law(n, d)
simple = [k for k in range(len(S.P)) if S.is_simple(k)]
probs = np.array([out3.get(k, 0.0) for k in simple])
graphs = Counter()
for k in simple:
    graphs[S.graph_of(k)] += out3.get(k, 0.0)
g = np.array(list(graphs.values()))
print(f"n={n} d={d}: pairings {len(S.P)}, simple pairings {len(simple)}, graphs {len(graphs)}")
print(f"  phase-3 UB {UB3}  LB {LB3}")
print(f"  P(output) = {probs.sum():.6f}")
print(f"  per-pairing output prob: min {probs.min():.3e} max {probs.max():.3e}  rel.spread {(probs.max()-probs.min())/probs.mean():.2e}")
print(f"  per-graph output prob:   min {g.min():.3e} max {g.max():.3e}  rel.spread {(g.max()-g.min())/g.mean():.2e}")
cl = Counter(c for k in range(len(S.P)) for _, c in [])  # placeholder
