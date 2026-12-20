"""Summed Key on single-row functions (notes section 8.15). For g in L^2_0(N(z)):
   sum_w <g, X_w g> = [|g|^2 + Q(g) - A(g)] + Q(g) + Delta(g) - 2 sum_{u<w, both != z} kappa_uw(g)   (identity)
   (Key with x = 1 is K - Delta <= S + 2Q, i.e. sum_w X_w >= 0.)
 Checks (min eig of the compressed forms, on H0(z) and on all of L^2_0(N(z))):
   exact   : Q + Delta - 2 sum kappa                                (contribution of the other vertices)
   cs      : Q + Delta - 4 sum_{u<w} <E_u g, E_w g>                 (kappa <= 2<E_u g,E_w g>, Lemma KC)
   lowDel  : Q + Qoff + sum_{theta not z} E[Var/(t-1)] - 2 sum kappa  (Delta lower bound, Lemma DL)
   both    : single-row margin + lowDel-with-cs   (the sufficient condition for Key on row functions)
   ident   : |identity residual|
Usage: python experiments/check_key_rowfn.py NMIN NMAX MAXSTATES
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
    keys = ["exact", "cs", "lowDel", "both"]
    worst = {s: {k: (9, None) for k in keys} for s in ("H0", "all")}
    ident = 0.0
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
            Q = sum(I - M for M in Eth.values())
            Et = {(w, th): E(mask(n, off(th) + [(w, th[0]), (w, th[1])]))
                  for th in Eth for w in range(n) if w not in th}
            Delta = sum(Et[k] - Eth[k[1]] for k in Et)
            Euw = {(u, w): E(mask(n, star(u) + star(w))) for u, w in combinations(range(n), 2)}
            nb = [[frozenset(v for v in range(n) if v != z and s >> pidx(n, z, v) & 1)
                   for z in range(n)] for s in reals]
            K = sum(Ev[u] + Ev[w] - Euw[(u, w)] for u, w in Euw) * 2  # ordered pairs
            Sop = sum(Ev.values())
            keyslack = Sop + 2 * Q + Delta - K
            name = "".join(map(str, seq))
            for z in range(n):
                others = [u for u in range(n) if u != z]
                A = sum(Ev[u] for u in others)
                kap = sum(Ev[u] + Ev[w] - Euw[(u, w)] for u, w in combinations(others, 2))
                corr = A @ A - A  # sum_{u != w} E_u E_w  (as a form: 2 sum_{u<w} <E_u g, E_w g>)
                Qoff = sum(I - Eth[th] for th in Eth if z not in th)
                lowD = Qoff + sum(Et[(w, th)] - Eth[th] for th in Eth if z not in th
                                  for w in range(n) if w not in th and w != z)
                single = I + Q - A
                forms = {"exact": Q + Delta - 2 * kap, "cs": Q + Delta - 2 * corr,
                         "lowDel": Q + lowD - 2 * kap, "both": single + Q + lowD - 2 * corr}
                w_, V = la.eigh(Ev[z] - J)
                Ball = V[:, w_ > 0.5]
                if not Ball.shape[1]:
                    continue
                C = [[v for v in others if seq[v] == c] for c in sorted({seq[v] for v in others})]
                Ek = BlockOp(labels_by([tuple(len(nb[k][z] & set(c)) for c in C)
                                        for k in range(N)])).dense()
                w0, V0 = la.eigh(Ek - J)
                B0 = V0[:, w0 > 0.5]
                ident = max(ident, np.abs(Ball.T @ (keyslack - (single + Q + Delta - 2 * kap)) @ Ball).max())
                for tag, B in (("H0", B0), ("all", Ball)):
                    if not B.shape[1]:
                        continue
                    for k in keys:
                        M = forms[k]
                        v = la.eigvalsh(B.T @ ((M + M.T) / 2) @ B).min()
                        if v < worst[tag][k][0]:
                            worst[tag][k] = (round(float(v), 4), (name, N, z))
        print(f"n<={n}: ident {ident:.1e}", flush=True)
        for tag in worst:
            print(f"   {tag}: {worst[tag]}", flush=True)


if __name__ == "__main__":
    main()
