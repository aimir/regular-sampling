"""Rigorous local lower bound for the level-1 gap of the cut chain (regular graphs).

For d-regular graphs, M compressed to V1 is the scalar 1 - gapV1 with
    gapV1 = E_sigma[ 1{u in L, v in R or vice versa} * E_G Var(x_uv | G[L], G[R]) ] / Var(x_uv).
By total variance, for any a in L - {u} (and the fibre's bipartite row-pair block {u, a}),
    Var(x_uv | fibre) >= E[ 1{x_uv != x_av} * (k/|T|)(1 - k/|T|) | fibre ],
where T = {w in R : x_uw != x_aw}, k = #{w in T : x_uw = 1}.  Averaging over a (rows side)
or over b in R - {v} (columns side), and taking the better of the two per cut, gives
    L1 <= gapV1.
Usage: python experiments/level1_bound.py 2222222 22222222 33333333 222222222
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import StateSpace, cut_blocks, cut_chain_apply  # noqa: E402
from regsamp.enumerate import realizations  # noqa: E402
from regsamp.samplers import from_bitmask  # noqa: E402


def side_term(A, u, v, L, R):
    """(1/(|L|-1)) sum_{a in L-u} E_G[1{x_uv != x_av} * phi(u, a)], rows u, a; columns R."""
    if len(L) < 2:
        return 0.0
    tot = 0.0
    Rl = list(R)
    for a in L:
        if a == u:
            continue
        diff = A[:, u, Rl] != A[:, a, Rl]                   # T as a mask over R
        T = diff.sum(axis=1)
        k = (diff & A[:, u, Rl]).sum(axis=1)
        with np.errstate(invalid="ignore", divide="ignore"):
            phi = np.where(T > 0, (k / T) * (1 - k / T), 0.0)
        ind = A[:, u, v] != A[:, a, v]
        tot += float(np.mean(ind * phi))
    return tot / (len(L) - 1)


def main():
    for arg in sys.argv[1:]:
        seq = tuple(int(c) for c in arg)
        n, d = len(seq), seq[0]
        assert len(set(seq)) == 1, "regular sequences only"
        S = StateSpace(realizations(seq))
        A = from_bitmask(n, S.states)
        p = d / (n - 1)
        var = p * (1 - p)
        u, v = 0, 1
        acc = 0.0
        cuts = 0
        for m in range(1 << n):
            L = [i for i in range(n) if m >> i & 1]
            R = [i for i in range(n) if not m >> i & 1]
            cuts += 1
            if (u in L) == (v in L):
                continue
            if u not in L:
                L, R = R, L
            rows = side_term(A, u, v, L, R)
            cols = side_term(A, v, u, R, L)  # A is symmetric: row v of the cut matrix
            acc += max(rows, cols)
        L1 = acc / cuts / var
        # exact gapV1 for comparison
        blocks = cut_blocks(n, S)
        f = A[:, u, v].astype(float) - p
        gapV1 = 1 - (f @ cut_chain_apply(blocks, f)) / (f @ f)
        print(f"{arg}: N={len(S)}  level-1 local bound L1 = {L1:.4f}   exact gapV1 = {gapV1:.4f}   "
              f"ratio {L1 / gapV1:.3f}", flush=True)


if __name__ == "__main__":
    main()
