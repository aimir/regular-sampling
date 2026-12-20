"""Sanity check for the pair-profile reduction (notes section 8.11).
K_u = sigma(x_zu, N(z) cap N(u), N(z) xor N(u))  (the data of G[V - {z,u}] that matters, Lemma 1).
(Star)  sum_{u != z} |E[g | K_u]|^2  <=  |g|^2 + sum_{theta not containing z} |R_theta g|^2
for g in L^2_0(N(z)). Reports min eigenvalue of RHS - LHS (want >= 0) and the worst case.
Usage: python experiments/check_pair_profile.py NMIN NMAX MAXSTATES
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.linalg as la

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import BlockOp, StateSpace, group_labels  # noqa: E402
from regsamp.enumerate import graphical_sequences, pair_list, pidx, realizations  # noqa: E402


def mask(n, pairs):
    m = 0
    for a, b in pairs:
        m |= 1 << pidx(n, a, b)
    return m


def nbhd(n, s, v):
    return frozenset(w for w in range(n) if w != v and s >> pidx(n, v, w) & 1)


def labels_by(keys):
    d = {}
    return np.array([d.setdefault(k, len(d)) for k in keys])


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = (np.inf, None)
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            reals = realizations(seq)
            N = len(reals)
            if N < 2 or N > maxs:
                continue
            S_ = StateSpace(reals)
            P = pair_list(n)
            I = np.eye(N)
            off = lambda th: [p for p in P if not set(p) & set(th)]
            R = {th: I - BlockOp(group_labels(S_, mask(n, off(th)))).dense()
                 for th in combinations(range(n), 2)}
            nb = [[nbhd(n, s, v) for v in range(n)] for s in reals]
            for z in range(n):
                Ez = BlockOp(labels_by([nb[k][z] for k in range(N)])).dense()
                w, V = la.eigh(Ez - np.ones((N, N)) / N)
                B = V[:, w > 0.5]
                if B.shape[1] == 0:
                    continue
                K = sum(BlockOp(labels_by([(z in nb[k][u], (nb[k][z] & nb[k][u]) - {z, u},
                                             (nb[k][z] ^ nb[k][u]) - {z, u})
                                            for k in range(N)])).dense()
                        for u in range(n) if u != z)
                Qoff = sum(R[th] for th in R if z not in th)
                val = la.eigvalsh(B.T @ (I + Qoff - K) @ B).min()
                if val < worst[0]:
                    worst = (round(float(val), 6), ("".join(map(str, seq)), N, z))
        print(f"n<={n}: min eig of |g|^2 + Qoff - sum E_K  = {worst}", flush=True)


if __name__ == "__main__":
    main()
