"""Where do the slow modes of the cut chain M live inside the complement of V1?

For the top eigenvector v of P M P (P = projection onto mean-zero functions orthogonal to V1),
report the fraction of |v|^2 captured by
  V2path  = span of x_uv x_uw   (two edges sharing a vertex), projected off V0 + V1,
  V2match = span of x_uv x_wz   (two disjoint edges),       projected off V0 + V1,
  V2      = both,
and the Rayleigh quotient 1 - <f,Mf>/<f,f> of the best function in each subspace.
Usage: python experiments/cut_chain_complement_modes.py 2222222 3333332 22222222
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.linalg as la

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import StateSpace, cut_blocks, cut_chain_apply  # noqa: E402
from regsamp.enumerate import pair_list, realizations  # noqa: E402
from regsamp.samplers import from_bitmask  # noqa: E402


def orth(X, tol=1e-8):
    if X.shape[1] == 0:
        return X
    U, s, _ = la.svd(X, full_matrices=False)
    return U[:, s > tol * max(s.max(), 1e-300)]


def main():
    for arg in sys.argv[1:]:
        seq = tuple(int(c) for c in arg)
        n = len(seq)
        S = StateSpace(realizations(seq))
        N = len(S)
        blocks = cut_blocks(n, S)
        A = from_bitmask(n, S.states).astype(float)
        P2 = pair_list(n)
        X1 = np.stack([A[:, i, j] for i, j in P2], axis=1)
        base = orth(np.hstack([np.ones((N, 1)), X1]))
        path, match = [], []
        for (e, f) in combinations(P2, 2):
            col = A[:, e[0], e[1]] * A[:, f[0], f[1]]
            (path if set(e) & set(f) else match).append(col)

        def off_base(cols):
            Y = np.stack(cols, axis=1) if cols else np.zeros((N, 0))
            return orth(Y - base @ (base.T @ Y))

        Vp, Vm = off_base(path), off_base(match)
        V2 = orth(np.hstack([Vp, Vm]))
        Mop = lambda f: cut_chain_apply(blocks, f)
        if N <= 3000:
            Md = np.stack([Mop(e) for e in np.eye(N)], axis=1)
            Pperp = np.eye(N) - base @ base.T
            w, V = la.eigh(Pperp @ Md @ Pperp)
            v = V[:, -1]
            lam_perp = w[-1]
        else:
            raise SystemExit("use N <= 3000")

        def frac(B):
            return float(np.sum((B.T @ v) ** 2)) if B.shape[1] else 0.0

        def best(B):
            if B.shape[1] == 0:
                return float("nan")
            MB = np.stack([Mop(B[:, k]) for k in range(B.shape[1])], axis=1)
            return 1 - la.eigvalsh(B.T @ MB).max()

        print(f"{arg}: N={N}  gapPerp={1 - lam_perp:.4f}  top complement mode: "
              f"{frac(Vp):.3f} in V2path, {frac(Vm):.3f} in V2match, {frac(V2):.3f} in V2;  "
              f"best Rayleigh gap: V2path {best(Vp):.4f}, V2match {best(Vm):.4f}, V2 {best(V2):.4f}",
              flush=True)


if __name__ == "__main__":
    main()
