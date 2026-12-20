"""Candidate sufficient conditions for single-row R' (notes section 8.10), on L^2_0(N(z)):
   R1  = lambda_max of compression of sum_{u != z} E_u            (want <= 3)
   P1  = lambda_min of compression of Q                           (want >= 2)
   P1o = lambda_min of compression of sum_{theta not containing z} R_theta  (off-star part)
   P1s = lambda_min of compression of sum_{theta containing z} R_theta      (star part, D_z)
Reports extremes over all vertices of all sequences with 2 <= |Omega| <= MAX.
Usage: python experiments/single_row_pieces.py NMIN NMAX MAX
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


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = {"R1": (-9, None), "P1": (9, None), "P1o": (9, None), "P1s": (9, None)}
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
            for z in range(n):
                w, V = la.eigh(Ev[z] - np.ones((N, N)) / N)
                B = V[:, w > 0.5]
                if B.shape[1] == 0:
                    continue
                c = lambda M: la.eigvalsh(B.T @ M @ B)
                tag = ("".join(map(str, seq)), N, z)
                r1 = c(sum(Ev[u] for u in range(n) if u != z)).max()
                p1 = c(sum(R.values())).min()
                p1o = c(sum(R[t] for t in R if z not in t)).min()
                p1s = c(sum(R[t] for t in R if z in t)).min()
                if r1 > worst["R1"][0]: worst["R1"] = (round(r1, 6), tag)
                for k, v in (("P1", p1), ("P1o", p1o), ("P1s", p1s)):
                    if v < worst[k][0]: worst[k] = (round(v, 6), tag)
        print(f"n<={n}:", worst, flush=True)


if __name__ == "__main__":
    main()
