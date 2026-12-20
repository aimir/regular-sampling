"""Overlap bound K2 and the quadratic-form target (notes section 8.17).
For g in L^2_0(N(z)), w != z:
  K2   : kappa_uw(g) <= 2<E_u g, E_w g> - |E_u E_w g|^2                      (proved; checked here)
  (**) : sum_{u not in {z,w}} [2<E_u g,E_w g> - |E_u E_w g|^2] <= D_w(g) + Delta_w(g)
  (**sum): the same summed over w != z  (sufficient for Conjecture O)
Reports min eigenvalues of RHS - LHS on L^2_0(N(z)) and on H0(z).
Usage: python experiments/check_overlap_k2.py NMIN NMAX MAXSTATES
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.linalg as la

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import BlockOp, StateSpace, group_labels  # noqa: E402
from regsamp.enumerate import graphical_sequences, pair_list, pidx, realizations  # noqa: E402

rng = np.random.default_rng(2)


def mask(n, pairs):
    m = 0
    for a, b in pairs:
        m |= 1 << pidx(n, a, b)
    return m


def labels_by(keys):
    d = {}
    return np.array([d.setdefault(k, len(d)) for k in keys])


def sym(M):
    return (M + M.T) / 2


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = {"K2": (9, None), "**": (9, None), "**sum": (9, None), "**_H0": (9, None), "**sum_H0": (9, None)}
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            reals = realizations(seq)
            N = len(reals)
            if N < 2 or N > maxs:
                continue
            S_ = StateSpace(reals)
            P = pair_list(n)
            I, J = np.eye(N), np.ones((N, N)) / N
            E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
            star = lambda v: [p for p in P if v in p]
            off = lambda th: [p for p in P if not set(p) & set(th)]
            Ev = {v: E(mask(n, star(v))) for v in range(n)}
            Eth = {th: E(mask(n, off(th))) for th in combinations(range(n), 2)}
            Euw = {(u, w): E(mask(n, star(u) + star(w))) for u, w in combinations(range(n), 2)}
            Euw.update({(w, u): M for (u, w), M in list(Euw.items())})
            nb = [[frozenset(v for v in range(n) if v != z and s >> pidx(n, z, v) & 1)
                   for z in range(n)] for s in reals]
            name = "".join(map(str, seq))
            RHS = {}
            for w in range(n):
                Dw = sum(I - Eth[th] for th in Eth if w in th)
                Dlw = sum(E(mask(n, off(th) + [(w, th[0]), (w, th[1])])) - Eth[th]
                          for th in Eth if w not in th)
                RHS[w] = Dw + Dlw
            for z in range(n):
                wz, Vz = la.eigh(Ev[z] - J)
                B = Vz[:, wz > 0.5]
                if not B.shape[1]:
                    continue
                others = [v for v in range(n) if v != z]
                C = [[v for v in others if seq[v] == c] for c in sorted({seq[v] for v in others})]
                Ek = BlockOp(labels_by([tuple(len(nb[k][z] & set(c)) for c in C)
                                        for k in range(N)])).dense()
                w0, V0 = la.eigh(Ek - J)
                B0 = V0[:, w0 > 0.5]
                tot = 0
                for w in others:
                    L = 0
                    for u in others:
                        if u == w:
                            continue
                        Mk = 2 * sym(Ev[u] @ Ev[w]) - Ev[w] @ Ev[u] @ Ev[w]
                        L = L + Mk
                        # K2 check on random row-z functions
                        kap = Ev[u] + Ev[w] - Euw[(u, w)]
                        for _ in range(3):
                            g = B @ rng.standard_normal(B.shape[1])
                            v = g @ (Mk - kap) @ g / (g @ g)
                            if v < worst["K2"][0]:
                                worst["K2"] = (round(float(v), 6), (name, z, u, w))
                    G = RHS[w] - L
                    tot = tot + G
                    for tag, BB in (("**", B), ("**_H0", B0)):
                        if BB.shape[1]:
                            v = la.eigvalsh(BB.T @ sym(G) @ BB).min()
                            if v < worst[tag][0]:
                                worst[tag] = (round(float(v), 4), (name, N, z, w))
                for tag, BB in (("**sum", B), ("**sum_H0", B0)):
                    if BB.shape[1]:
                        v = la.eigvalsh(BB.T @ sym(tot) @ BB).min()
                        if v < worst[tag][0]:
                            worst[tag] = (round(float(v), 4), (name, N, z))
        print(f"n<={n}: {worst}", flush=True)


if __name__ == "__main__":
    main()
