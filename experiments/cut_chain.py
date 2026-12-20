"""The cut chain M and the reduction Q >= 4 (I - M)  (notes/fqw_port.md, section 6).

  python experiments/cut_chain.py all --nmax 7      # every graphical sequence: gap(M), check of Q - 4(I-M) >= 0
  python experiments/cut_chain.py seq 22222222 33333333 222222222   # gap(M) for given sequences (Lanczos)
"""
import argparse
import sys
import time
from math import comb
from pathlib import Path

import numpy as np
import scipy.linalg as la
import scipy.sparse.linalg as spla

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import StateSpace, cut_blocks, cut_chain_apply, graph_pair_blocks  # noqa: E402
from regsamp.enumerate import graphical_sequences, realizations  # noqa: E402


def dense_analysis(seq):
    n = len(seq)
    S = StateSpace(realizations(seq))
    N = len(S)
    I = np.eye(N)
    M = sum(B.dense() for B in cut_blocks(n, S)) / 2 ** (n - 1)
    Q = sum(I - B.dense() for B in graph_pair_blocks(n, S).values())
    gapM = 1 - np.sort(la.eigvalsh(M))[-2]
    lamQ = np.sort(la.eigvalsh(Q))[1]
    sandwich = la.eigvalsh(Q - 4 * (I - M)).min()
    return N, gapM, lamQ, sandwich


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    a1 = sub.add_parser("all")
    a1.add_argument("--nmax", type=int, default=7)
    a1.add_argument("--dense-limit", type=int, default=900)
    a2 = sub.add_parser("seq")
    a2.add_argument("seqs", nargs="+")
    a = ap.parse_args()
    if a.cmd == "all":
        print("seq\tN\tgapM\tlambdaQ\tmin_eig(Q-4(I-M))\tlambdaQ/(4gapM)")
        for n in range(4, a.nmax + 1):
            for seq in graphical_sequences(n):
                N = len(realizations(seq))
                if N < 2 or N > a.dense_limit:
                    continue
                N, g, lq, sw = dense_analysis(seq)
                print(f"{''.join(map(str, seq))}\t{N}\t{g:.6f}\t{lq:.6f}\t{sw:.2e}\t{lq / (4 * g):.4f}",
                      flush=True)
    else:
        for s in a.seqs:
            seq = tuple(int(c) for c in s)
            t0 = time.time()
            S = StateSpace(realizations(seq))
            N = len(S)
            if N < 4:
                print(s, N, "too small")
                continue
            blocks = cut_blocks(len(seq), S)
            A = spla.LinearOperator((N, N), matvec=lambda f: cut_chain_apply(blocks, np.ravel(f)),
                                    dtype=float)
            ev = np.sort(spla.eigsh(A, k=3, which="LA", return_eigenvectors=False, tol=1e-9))
            print(f"{s}\tN={N}\tgap(M)={1 - ev[-2]:.6f}\t({time.time() - t0:.0f}s)", flush=True)


if __name__ == "__main__":
    main()
