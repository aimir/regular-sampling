"""Weighted Garland recursion for Hypothesis R' (notes section 8.8).

Operators on L^2_0(Omega):
  S   = sum_v E_v,                         E_v  = E[. | N(v)]
  Q   = sum_theta (I - E_theta),           E_theta = E[. | G[V - theta]]
  K   = sum_{u != w} (E_u + E_w - E_uw),   E_uw = E[. | N(u), N(w)]
  Dl  = sum_w sum_{theta not containing w} (Et_w_theta - E_theta),
        Et_w_theta = E[. | G[V - theta], x_{w a}, x_{w b}]   (theta = {a, b})
Checks, for every sequence with 2 <= |Omega| <= MAX:
  rec  = min eig of 2n I + (n-2) Q + K - Dl - (n+1) S      (recursion; >= 0 if R' holds on fibres)
  key0 = min eig of 2I + 3Q - (K - Dl)                       (Key with x = 0)
  key1 = min eig of S + 2Q - (K - Dl)                        (Key with x = 1)
  keyh = min eig of 0.5 S + I + 2.5 Q - (K - Dl)             (Key with x = 1/2)
Usage: python experiments/garland_key.py NMAX MAXSTATES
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
        m |= 1 << pidx(n, a, b)     # OR, not sum: pair lists may repeat a pair
    return m


def ops(seq):
    n = len(seq)
    S_ = StateSpace(realizations(seq))
    N = len(S_)
    P = pair_list(n)
    E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
    star = lambda v: [p for p in P if v in p]
    Ev = {v: E(mask(n, star(v))) for v in range(n)}
    Euw = {(u, w): E(mask(n, star(u) + star(w))) for u, w in combinations(range(n), 2)}
    off = lambda th: [p for p in P if not set(p) & set(th)]
    Eth = {th: E(mask(n, off(th))) for th in combinations(range(n), 2)}
    I = np.eye(N)
    S = sum(Ev.values())
    Q = sum(I - M for M in Eth.values())
    K = 2 * (n - 1) * S - 2 * sum(Euw.values())
    Dl = np.zeros((N, N))
    for th in combinations(range(n), 2):
        for w in range(n):
            if w in th:
                continue
            Et = E(mask(n, off(th) + [(w, th[0]), (w, th[1])]))
            Dl += Et - Eth[th]
    U = la.null_space(np.ones((1, N)))
    r = lambda M: la.eigvalsh(U.T @ ((M + M.T) / 2) @ U).min()
    KD = K - Dl
    return N, {
        "rec": r(2 * n * I + (n - 2) * Q + KD - (n + 1) * S),
        "key0": r(2 * I + 3 * Q - KD),
        "key1": r(S + 2 * Q - KD),
        "keyh": r(0.5 * S + I + 2.5 * Q - KD),
    }


def main():
    nmax, maxs = int(sys.argv[1]), int(sys.argv[2])
    worst = {}
    for n in range(int(sys.argv[3]) if len(sys.argv) > 3 else 4, nmax + 1):
        for seq in graphical_sequences(n):
            N = len(realizations(seq))
            if N < 2 or N > maxs:
                continue
            _, res = ops(seq)
            for k, v in res.items():
                if k not in worst or v < worst[k][0]:
                    worst[k] = (v, "".join(map(str, seq)), N)
        print(f"n<={n}:", {k: (round(v[0], 6), v[1], v[2]) for k, v in worst.items()}, flush=True)


if __name__ == "__main__":
    main()
