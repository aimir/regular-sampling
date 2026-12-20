"""Single-row R' split (notes section 8.9).  For each vertex z, on row-z functions g in L^2_0(N(z)):
   (BE)  sum_u |E[g|x_uz]|^2 - |g|^2            <=  sum_{theta containing z}     |R_theta g|^2
   (CD)  sum_u |E_u g - E[g|x_uz]|^2            <=  sum_{theta not containing z} |R_theta g|^2
   (SR)  sum_u |E_u g|^2                        <=  |g|^2 + <g, Q g>     (single-row R'; = BE + CD)
Reports min over sequences and vertices of lambda_min(RHS - LHS) compressed to L^2_0(N(z)).
Usage: python experiments/single_row_split.py NMIN NMAX MAXSTATES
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
    R = {th: I - E(mask(n, off(th))) for th in combinations(range(n), 2)}
    out = {"BE": 9.0, "CD": 9.0, "SR": 9.0}
    for z in range(n):
        # orthonormal basis of L^2_0(N(z)) inside L^2(Omega) (uniform weights)
        Pz = Ev[z] - np.ones((N, N)) / N
        w, V = la.eigh(Pz)
        B = V[:, w > 0.5]
        if B.shape[1] == 0:
            continue
        Bx = sum(E(mask(n, [(u, z)])) for u in range(n) if u != z)
        Su = sum(Ev[u] for u in range(n) if u != z)
        Dz = sum(R[th] for th in R if z in th)
        Dn = sum(R[th] for th in R if z not in th)
        c = lambda M: la.eigvalsh(B.T @ ((M + M.T) / 2) @ B).min()
        out["BE"] = min(out["BE"], c(Dz - (Bx - I)))
        out["CD"] = min(out["CD"], c(Dn - (Su - Bx)))
        out["SR"] = min(out["SR"], c(I + Dz + Dn - Su))
    return out


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = {}
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            N = len(realizations(seq))
            if N < 2 or N > maxs:
                continue
            for k, v in analyse(seq).items():
                if k not in worst or v < worst[k][0]:
                    worst[k] = (round(v, 6), "".join(map(str, seq)), N)
        print(f"n<={n}:", worst, flush=True)


if __name__ == "__main__":
    main()
