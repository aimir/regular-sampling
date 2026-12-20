"""Adversarial check of (P*) for single-row functions (notes section 8.10):
   F(g) = <g,Qg> + (m-3) max_{theta not containing z} |R_theta g|^2 - (m-1)|g|^2  >= 0  for all g in L^2_0(N(z)).
F is a max of quadratic forms, so we minimise max_theta g^T A_theta g on the unit sphere by
projected subgradient descent from many starts (eigenvectors of Q, of each A_theta, random).
Also checks Lemma D: sum_{u != z} |E_u g|^2 <= m|g|^2 - (m-3)|R_theta g|^2 for every theta.
Usage: python experiments/check_pstar.py NMIN NMAX MAXSTATES [C]   (coefficient m-C; default C=3; C=0 is the per-row-block necessary condition of section 8.11)
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.linalg as la

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import BlockOp, StateSpace, group_labels  # noqa: E402
from regsamp.enumerate import graphical_sequences, pair_list, pidx, realizations  # noqa: E402

COEF = int(sys.argv[4]) if len(sys.argv) > 4 else 3
rng = np.random.default_rng(0)


def mask(n, pairs):
    m = 0
    for a, b in pairs:
        m |= 1 << pidx(n, a, b)
    return m


def minimise(As, starts, iters=300):
    best = np.inf
    for x in starts:
        x = x / np.linalg.norm(x)
        step = 0.2
        for _ in range(iters):
            vals = [x @ A @ x for A in As]
            j = int(np.argmax(vals))
            best = min(best, vals[j])
            g = 2 * As[j] @ x
            g -= (g @ x) * x
            x = x - step * g / (np.linalg.norm(g) + 1e-12)
            x /= np.linalg.norm(x)
            step *= 0.99
        best = min(best, max(x @ A @ x for A in As))
    return best


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worstP, worstD = (np.inf, None), (np.inf, None)
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            N = len(realizations(seq))
            if N < 2 or N > maxs:
                continue
            S_ = StateSpace(realizations(seq))
            P = pair_list(n)
            E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
            star = lambda v: [p for p in P if v in p]
            off = lambda th: [p for p in P if not set(p) & set(th)]
            I = np.eye(N)
            Ev = {v: E(mask(n, star(v))) for v in range(n)}
            R = {th: I - E(mask(n, off(th))) for th in combinations(range(n), 2)}
            Q = sum(R.values())
            m = n - 1
            for z in range(n):
                w, V = la.eigh(Ev[z] - np.ones((N, N)) / N)
                B = V[:, w > 0.5]
                k = B.shape[1]
                if k == 0:
                    continue
                Qc = B.T @ Q @ B
                Rc = {th: B.T @ R[th] @ B for th in R if z not in th}
                Sc = B.T @ sum(Ev[u] for u in range(n) if u != z) @ B
                As = [Qc + (m - COEF) * Rc[th] - (m - 1) * np.eye(k) for th in Rc]
                # Lemma D as matrix inequalities
                for th, Rt in Rc.items():
                    dmin = la.eigvalsh(m * np.eye(k) - (m - 3) * Rt - Sc).min()
                    if dmin < worstD[0]:
                        worstD = (round(dmin, 8), ("".join(map(str, seq)), z, th))
                starts = list(la.eigh(Qc)[1].T) + [la.eigh(A)[1][:, 0] for A in As]
                starts += list(rng.standard_normal((10, k)))
                val = minimise(As, starts, iters=150 if k > 30 else 300)
                if val < worstP[0]:
                    worstP = (round(val, 6), ("".join(map(str, seq)), N, z))
        print(f"n<={n}: P* min found {worstP}   Lemma D min eig {worstD}", flush=True)


if __name__ == "__main__":
    main()
