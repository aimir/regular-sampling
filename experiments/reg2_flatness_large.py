"""Large-n flatness check (notes/reg2_spec.md §6): exact merged count
b^tot(P) = sum_{u1 != v1} G(a, b, c) via the closed form, and the dominant adjacency term of GW's
b_A, Adj(P) = sum_{u1 != v1} e(A, B) * (a-1)(b-1) (pairs with u2 ~ v2), on random pairings with
no loops or triples, grouped by the number i of double edges. Reports relative std within strata.
Usage: python experiments/reg2_flatness_large.py n d samples
"""
import sys
from collections import defaultdict

import numpy as np

n, d, samples = map(int, sys.argv[1:4])
rng = np.random.default_rng(37)
N = n * d
res = defaultdict(list)
got = 0
while got < samples:
    perm = rng.permutation(N)
    a_, b_ = perm[0::2] // d, perm[1::2] // d
    L = int(np.sum(a_ == b_))
    M = np.zeros((n, n), dtype=np.int64)
    keep = a_ != b_
    np.add.at(M, (a_[keep], b_[keep]), 1)
    M = M + M.T
    if M.max() >= 3:
        continue
    i = int((M == 2).sum() // 2)
    S = (M == 1).astype(np.int64)           # single-edge adjacency
    Adj = (M >= 1).astype(np.int64)
    s = S.sum(1)
    C = S @ S                                # common single neighbours
    a = s[:, None] - S                       # a = s_u1 - [v1 in N_s(u1)]
    b = s[None, :] - S                       # b = s_v1 - [u1 in N_s(v1)]
    c = C - 0                                # u1, v1 themselves are never common neighbours of each other
    G = c * (c - 1) * (b - 2) * (b - 3) + 2 * c * (a - c) * (b - 1) * (b - 2) + (a - c) * (a - c - 1) * b * (b - 1)
    np.fill_diagonal(G, 0)
    btot = G.sum()
    E = S @ Adj @ S                          # e(N_s(u1), N_s(v1)) (ordered, approx: ignores u1/v1 exclusions)
    adjterm = (E * (a - 1) * (b - 1))
    np.fill_diagonal(adjterm, 0)
    res[i].append((float(btot), float(adjterm.sum()), L))
    got += 1
rows = [(i, L, bt, ad) for i in res for (bt, ad, L) in res[i]]
X = np.array([[1, i, L, i * i, L * L, i * L] for i, L, _, _ in rows], float)
for col, name in ((2, "b^tot"), (3, "adjacency term")):
    y = np.array([r[col] for r in rows])
    beta, *_ = np.linalg.lstsq(X, y, rcond=None)
    resid = y - X @ beta
    mean_bt = np.mean([r[2] for r in rows])
    print(f"n={n} d={d}: {name}: residual std after regressing on (i, L) = {resid.std() / mean_bt:.2e} of mean b^tot ({len(rows)} samples)")
