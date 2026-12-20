"""H0 at vertex z (class-count functions of row z, notes section 8.14): compare
   min eig of X_z          on H0(z)   (= single-row R' margin there)
   min eig of sum_w X_w    on H0(z)   (the summed Key, x = 1)
   min eig of sum_{w != z} X_w on H0(z)
Usage: python experiments/check_h0_key.py NMIN NMAX MAXSTATES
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


def labels_by(keys):
    d = {}
    return np.array([d.setdefault(k, len(d)) for k in keys])


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = {"Xz": (9, None), "sum": (9, None), "others": (9, None)}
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
            X = {}
            for w in range(n):
                Kw = sum(Ev[u] + Ev[w] - E(mask(n, star(u) + star(w))) for u in range(n) if u != w)
                Dlw = sum(E(mask(n, off(th) + [(w, th[0]), (w, th[1])])) - Eth[th]
                          for th in Eth if w not in th)
                Dw = sum(I - Eth[th] for th in Eth if w in th)
                Xw = Ev[w] + Dw + Dlw - Kw
                X[w] = (Xw + Xw.T) / 2
            tot = sum(X.values())
            nb = [[frozenset(v for v in range(n) if v != z and s >> pidx(n, z, v) & 1)
                   for z in range(n)] for s in reals]
            name = "".join(map(str, seq))
            for z in range(n):
                C = [[v for v in range(n) if v != z and seq[v] == c]
                     for c in sorted({seq[v] for v in range(n) if v != z})]
                Ek = BlockOp(labels_by([tuple(len(nb[k][z] & set(c)) for c in C)
                                        for k in range(N)])).dense()
                w_, V = la.eigh(Ek - J)
                B = V[:, w_ > 0.5]
                if not B.shape[1]:
                    continue
                for key, M in (("Xz", X[z]), ("sum", tot), ("others", tot - X[z])):
                    v = la.eigvalsh(B.T @ M @ B).min()
                    if v < worst[key][0]:
                        worst[key] = (round(float(v), 4), (name, N, z))
        print(f"n<={n}: {worst}", flush=True)


if __name__ == "__main__":
    main()
