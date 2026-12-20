"""Sanity check for the degree-class decomposition of row-z functions (notes section 8.12).
V - z splits into degree classes C_i; k_i = |N(z) cap C_i|. H0 = centred functions of the count
vector k; H0perp = its orthogonal complement inside L^2_0(N(z)). Both are invariant under
A = sum_{u != z} E_u and Q (compressed). Reports, over all vertices of all sequences:
  A_perp   = max eig of A on H0perp                          (claim: <= 3)
  Qcls     = min eig of same-class-block energy on H0perp    (claim: >= min_i over active classes ...)
  Rp_perp  = min eig of I + Q - A on H0perp                  (single-row R' margin)
  Rp_H0    = min eig of I + Q - A on H0
  inv      = max off-diagonal block norm of A, Q between H0 and H0perp (claim: 0)
Usage: python experiments/check_class_split.py NMIN NMAX MAXSTATES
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


def basis(Pr, tol=0.5):
    w, V = la.eigh(Pr)
    return V[:, w > tol]


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    W = {"A_perp": (-9, None), "Rp_perp": (9, None), "Rp_H0": (9, None), "inv": (-9, None),
         "Qcls_minus_bound": (9, None)}
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            reals = realizations(seq)
            N = len(reals)
            if N < 2 or N > maxs:
                continue
            S_ = StateSpace(reals)
            P = pair_list(n)
            I = np.eye(N)
            J = np.ones((N, N)) / N
            off = lambda th: [p for p in P if not set(p) & set(th)]
            R = {th: I - BlockOp(group_labels(S_, mask(n, off(th)))).dense()
                 for th in combinations(range(n), 2)}
            Q = sum(R.values())
            nb = [[nbhd(n, s, v) for v in range(n)] for s in reals]
            Ev = [BlockOp(labels_by([nb[k][v] for k in range(N)])).dense() for v in range(n)]
            name = "".join(map(str, seq))
            for z in range(n):
                classes = sorted({seq[v] for v in range(n) if v != z})
                C = {c: [v for v in range(n) if v != z and seq[v] == c] for c in classes}
                Bz = basis(Ev[z] - J)
                if Bz.shape[1] == 0:
                    continue
                Ek = BlockOp(labels_by([tuple(len(nb[k][z] & set(C[c])) for c in classes)
                                        for k in range(N)])).dense()
                B0 = basis(Ek - J)
                Bp = basis(Ev[z] - Ek)
                A = sum(Ev[u] for u in range(n) if u != z)
                for X in (A, Q):
                    if B0.shape[1] and Bp.shape[1]:
                        v = np.abs(B0.T @ X @ Bp).max()
                        if v > W["inv"][0]:
                            W["inv"] = (v, (name, z))
                M = I + Q - A
                if B0.shape[1]:
                    v = la.eigvalsh(B0.T @ M @ B0).min()
                    if v < W["Rp_H0"][0]:
                        W["Rp_H0"] = (round(v, 6), (name, N, z))
                if Bp.shape[1]:
                    v = la.eigvalsh(Bp.T @ A @ Bp).max()
                    if v > W["A_perp"][0]:
                        W["A_perp"] = (round(v, 6), (name, N, z))
                    v = la.eigvalsh(Bp.T @ M @ Bp).min()
                    if v < W["Rp_perp"][0]:
                        W["Rp_perp"] = (round(v, 6), (name, N, z))
                    Qc = sum(R[th] for th in R if z not in th and seq[th[0]] == seq[th[1]])
                    # claimed bound: same-class energy >= (1/2) min over active-class patterns;
                    # crude version checked here: >= (1/2) * min_i c_i over classes with c_i >= 2
                    cmin = min(len(C[c]) for c in classes if len(C[c]) >= 2)
                    v = la.eigvalsh(Bp.T @ Qc @ Bp).min() - cmin / 2
                    if v < W["Qcls_minus_bound"][0]:
                        W["Qcls_minus_bound"] = (round(v, 6), (name, N, z))
        print(f"n<={n}: {W}", flush=True)


if __name__ == "__main__":
    main()
