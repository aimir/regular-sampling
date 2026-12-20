"""Spectral structure of the cut chain M relative to V1 = span{centred edge indicators}.

Reports, per degree sequence:
  gap        = 1 - lambda_2(M)
  gapV1      = 1 - max_{f in V1} <f,Mf>/<f,f>        (compression of M to V1)
  gapPerp    = 1 - max_{f perp V1, mean 0} <f,Mf>/<f,f>
  overlap    = squared norm of the projection of the top non-constant eigenvector onto V1
  offdiag    = || P_perp M P_V1 ||  (operator norm of the off-diagonal block)
  block_bound = 1 - lambda_max([[1-gapV1, offdiag], [offdiag, 1-gapPerp]]), a rigorous lower
               bound on gap(M) given the three numbers (two-block lemma, notes section 7)
Usage: python experiments/cut_chain_degree_split.py 2222222 22222222 ...  or  --all-n 6
"""
import argparse
import sys
from pathlib import Path

import numpy as np
import scipy.linalg as la
import scipy.sparse.linalg as spla

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import StateSpace, cut_blocks, cut_chain_apply  # noqa: E402
from regsamp.enumerate import graphical_sequences, pair_list, realizations  # noqa: E402
from regsamp.samplers import from_bitmask  # noqa: E402


def analyse(seq):
    n = len(seq)
    S = StateSpace(realizations(seq))
    N = len(S)
    blocks = cut_blocks(n, S)
    A = from_bitmask(n, S.states)
    X = np.stack([A[:, i, j] for i, j in pair_list(n)], axis=1).astype(float)
    X -= X.mean(axis=0)
    # orthonormal basis of V1 (as functions on Omega, uniform inner product / N)
    U, s, _ = la.svd(X, full_matrices=False)
    U = U[:, s > 1e-8 * s.max()]                 # columns orthonormal in R^N
    one = np.ones(N) / np.sqrt(N)
    Mop = lambda f: cut_chain_apply(blocks, f)
    MU = np.stack([Mop(U[:, k]) for k in range(U.shape[1])], axis=1)
    gapV1 = 1 - la.eigvalsh(U.T @ MU).max() if U.shape[1] else float("nan")

    def proj_perp(f):
        f = f - one * (one @ f)
        return f - U @ (U.T @ f)

    Pp = spla.LinearOperator((N, N), matvec=lambda f: proj_perp(Mop(proj_perp(np.ravel(f)))), dtype=float)
    Mc = spla.LinearOperator((N, N), matvec=lambda f: Mop(np.ravel(f)) - one * (one @ np.ravel(f)), dtype=float)
    k = min(3, N - 2)
    if N <= 600:
        Md = np.stack([Mop(e) for e in np.eye(N)], axis=1)
        w, V = la.eigh(Md)
        lam2, v = w[-2], V[:, -2]
        P = np.eye(N) - np.outer(one, one) - U @ U.T
        lp = la.eigvalsh(P @ Md @ P)
        lamP = lp[-1]
    else:
        w, V = spla.eigsh(Mc, k=1, which="LA", tol=1e-9)
        lam2, v = w[0], V[:, 0]
        lamP = spla.eigsh(Pp, k=1, which="LA", tol=1e-9, return_eigenvectors=False)[0]
    overlap = float(np.sum((U.T @ v) ** 2) / np.sum(v ** 2))
    # off-diagonal block norm c = || P_perp M P_V1 ||
    PMU = np.stack([proj_perp(MU[:, k]) for k in range(MU.shape[1])], axis=1)
    c = float(np.sqrt(max(la.eigvalsh(PMU.T @ PMU).max(), 0.0)))
    a_, b_ = 1 - gapV1, lamP
    bound = 1 - ((a_ + b_) / 2 + np.sqrt(((a_ - b_) / 2) ** 2 + c ** 2))
    return N, U.shape[1], 1 - lam2, gapV1, 1 - lamP, overlap, c, bound


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("seqs", nargs="*")
    ap.add_argument("--all-n", type=int, nargs="*", default=[])
    ap.add_argument("--max-states", type=int, default=600)
    a = ap.parse_args()
    seqs = [tuple(int(c) for c in s) for s in a.seqs]
    for n in a.all_n:
        seqs += [s for s in graphical_sequences(n) if 3 <= len(realizations(s)) <= a.max_states]
    print("seq\tN\tdimV1\tgap\tgapV1\tgapPerp\toverlap\toffdiag\tblock_bound")
    for seq in seqs:
        N, dv, g, gv, gp, ov, c, bd = analyse(seq)
        print(f"{''.join(map(str, seq))}\t{N}\t{dv}\t{g:.4f}\t{gv:.4f}\t{gp:.4f}\t{ov:.4f}\t{c:.4f}\t{bd:.4f}",
              flush=True)


if __name__ == "__main__":
    main()
