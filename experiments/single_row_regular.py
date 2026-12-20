"""Theorem SR-reg checks (notes section 8.9), d-regular, every vertex z, on L^2_0(N(z)):
   (a) eigenvalues of the compression of sum_{theta not containing z} R_theta are l(m+1-l)/2, m = n-1;
   (b) lambda_max of the compression of sum_{u != z} E_u is <= 3;
   (c) single-row R': lambda_min of the compression of I + Q - sum_{u != z} E_u is >= 0.
Usage: python experiments/single_row_regular.py 6:2 6:3 7:2 8:2 8:3
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.linalg as la

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import BlockOp, StateSpace, group_labels  # noqa: E402
from regsamp.enumerate import pair_list, pidx, realizations  # noqa: E402


def mask(n, pairs):
    m = 0
    for a, b in pairs:
        m |= 1 << pidx(n, a, b)
    return m


for arg in sys.argv[1:]:
    n, d = map(int, arg.split(":"))
    S_ = StateSpace(realizations((d,) * n))
    N = len(S_)
    P = pair_list(n)
    lab = lambda keep: BlockOp(group_labels(S_, keep))
    z = 0
    star = lambda v: [p for p in P if v in p]
    off = lambda th: [p for p in P if not set(p) & set(th)]
    Ez = lab(mask(n, star(z))).dense()
    w, V = la.eigh(Ez - np.ones((N, N)) / N)
    B = V[:, w > 0.5]                                  # basis of L^2_0(N(z))
    apply = lambda op, X: np.stack([op.apply(X[:, k]) for k in range(X.shape[1])], axis=1)
    RB = np.zeros_like(B)
    QB = np.zeros_like(B)
    for th in combinations(range(n), 2):
        Rth = B - apply(lab(mask(n, off(th))), B)
        QB += Rth
        if z not in th:
            RB += Rth
    SB = sum(apply(lab(mask(n, star(u))), B) for u in range(n) if u != z)
    m = n - 1
    ev_off = np.sort(la.eigvalsh(B.T @ RB))
    predicted = sorted(l * (m + 1 - l) / 2 for l in range(1, min(d, m - d) + 1)
                       for _ in range(1))
    levels = sorted(set(np.round(ev_off, 8)))
    print(f"n={n} d={d} N={N}: off-star eigenvalues {levels} (predicted l(m+1-l)/2: {predicted}); "
          f"max row-sum eigenvalue {la.eigvalsh(B.T @ SB).max():.4f} (<= 3); "
          f"single-row R' min eig {la.eigvalsh(B.T @ (B + QB - SB)).min():.4f} (>= 0)", flush=True)
