"""Exact path-coupling constant of the cut chain M in the switch metric.

For every pair (G, G') of realizations one switch apart, compute
    kappa(G, G') = E_cut W1( M_cut(G, .), M_cut(G', .) ),
with W1 the optimal-transport distance for the switch-graph metric on Omega.  If
max kappa <= 1 - c then M contracts W1 by 1 - c, so every non-trivial eigenvalue has
|lambda| <= 1 - c and gap(M) >= c (path coupling + Lipschitz argument, as in FQW Lemma 5.3).

Usage: python experiments/cut_chain_w1.py 222222 3333 ...   or   --all-n 5
"""
import argparse
import sys
from collections import deque
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import StateSpace, cut_keep, graph_switch_neighbours, group_labels  # noqa: E402
from regsamp.enumerate import graphical_sequences, realizations  # noqa: E402


def switch_distances(n, S):
    N = len(S)
    nb = [[S.index[t] for t in graph_switch_neighbours(n, s)] for s in S.states]
    D = np.full((N, N), -1, dtype=np.int64)
    for s in range(N):
        D[s, s] = 0
        dq = deque([s])
        while dq:
            v = dq.popleft()
            for w in nb[v]:
                if D[s, w] < 0:
                    D[s, w] = D[s, v] + 1
                    dq.append(w)
    return D, nb


def w1(idx_a, idx_b, D):
    """W1 between uniform on idx_a and uniform on idx_b."""
    if set(idx_a) == set(idx_b):
        return 0.0
    a, b = len(idx_a), len(idx_b)
    C = D[np.ix_(idx_a, idx_b)].astype(float).ravel()
    A_eq = np.zeros((a + b, a * b))
    for i in range(a):
        A_eq[i, i * b:(i + 1) * b] = 1
    for j in range(b):
        A_eq[a + j, j::b] = 1
    b_eq = np.concatenate([np.full(a, 1 / a), np.full(b, 1 / b)])
    res = linprog(C, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    return res.fun


def kappa_max(seq):
    n = len(seq)
    S = StateSpace(realizations(seq))
    N = len(S)
    if N < 2:
        return None
    D, nb = switch_distances(n, S)
    labs = [group_labels(S, cut_keep(n, [i for i in range(n - 1) if m >> i & 1]))
            for m in range(1 << (n - 1))]
    fibres = []
    for lab in labs:
        groups = {}
        for k, g in enumerate(lab):
            groups.setdefault(g, []).append(k)
        fibres.append((lab, groups))
    worst = 0.0
    cache = {}
    for s in range(N):
        for t in nb[s]:
            if t < s:
                continue
            tot = 0.0
            for ci, (lab, groups) in enumerate(fibres):
                ga, gb = lab[s], lab[t]
                key = (ci, min(ga, gb), max(ga, gb))
                if key not in cache:
                    cache[key] = w1(groups[ga], groups[gb], D)
                tot += cache[key]
            worst = max(worst, tot / len(fibres))
    return worst


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("seqs", nargs="*")
    ap.add_argument("--all-n", type=int, nargs="*", default=[])
    ap.add_argument("--max-states", type=int, default=400)
    a = ap.parse_args()
    seqs = [tuple(int(c) for c in s) for s in a.seqs]
    for n in a.all_n:
        seqs += [s for s in graphical_sequences(n) if 2 <= len(realizations(s)) <= a.max_states]
    overall = (0, None)
    for seq in seqs:
        k = kappa_max(seq)
        if k is None:
            continue
        print(f"{''.join(map(str, seq))}\tN={len(realizations(seq))}\tmax kappa={k:.6f}\t=> gap(M) >= {1 - k:.6f}",
              flush=True)
        overall = max(overall, (k, seq))
    print("worst:", overall)


if __name__ == "__main__":
    main()
