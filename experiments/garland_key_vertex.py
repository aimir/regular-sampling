"""Per-vertex form of the Key inequality (notes section 8.8):
   X_w = E_w + D_w + Dl_w - K_w  >= 0  on L^2_0, where
   K_w  = sum_{u != w} (E_u + E_w - E_uw),  Dl_w = sum_{theta not containing w} (Et_w_theta - E_theta),
   D_w  = sum_{theta containing w} (I - E_theta).
Equivalent to: R' deficit at size n <= average R' deficit on the fibres of N(w).
Reports, over sequences with 2 <= |Omega| <= MAX:
   worst_all  = min over sequences of min over w of lambda_min(X_w)   (does every vertex work?)
   worst_best = min over sequences of max over w of lambda_min(X_w)   (does some vertex work?)
   worst_avg  = min over sequences of lambda_min(sum_w X_w)            (the summed Key, x = 1)
Usage: python experiments/garland_key_vertex.py NMIN NMAX MAXSTATES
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


def analyse(seq):
    n = len(seq)
    S_ = StateSpace(realizations(seq))
    N = len(S_)
    P = pair_list(n)
    E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
    star = lambda v: [p for p in P if v in p]
    off = lambda th: [p for p in P if not set(p) & set(th)]
    I = np.eye(N)
    Ev = {v: E(mask(n, star(v))) for v in range(n)}
    Eth = {th: E(mask(n, off(th))) for th in combinations(range(n), 2)}
    U = la.null_space(np.ones((1, N)))
    mins = []
    tot = np.zeros((N, N))
    for w in range(n):
        Kw = sum(Ev[u] + Ev[w] - E(mask(n, star(u) + star(w))) for u in range(n) if u != w)
        Dlw = sum(E(mask(n, off(th) + [(w, th[0]), (w, th[1])])) - Eth[th]
                  for th in combinations(range(n), 2) if w not in th)
        Dw = sum(I - Eth[th] for th in combinations(range(n), 2) if w in th)
        Xw = Ev[w] + Dw + Dlw - Kw
        tot += Xw
        mins.append(la.eigvalsh(U.T @ ((Xw + Xw.T) / 2) @ U).min())
    return min(mins), max(mins), la.eigvalsh(U.T @ ((tot + tot.T) / 2) @ U).min()


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = {"all": (9, None), "best": (9, None), "avg": (9, None)}
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            N = len(realizations(seq))
            if N < 2 or N > maxs:
                continue
            a, b, c = analyse(seq)
            tag = ("".join(map(str, seq)), N)
            for k, v in (("all", a), ("best", b), ("avg", c)):
                if v < worst[k][0]:
                    worst[k] = (round(v, 6), tag)
        print(f"n<={n}: every-vertex {worst['all']}  some-vertex {worst['best']}  summed {worst['avg']}",
              flush=True)


if __name__ == "__main__":
    main()
