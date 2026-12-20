"""Spectral quantities for the Fu-Qin-Wang style local-to-global argument."""
from __future__ import annotations

from itertools import combinations

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from .chains import BlockOp, StateSpace, group_labels

DENSE_LIMIT = 2500


def spectral_gap(P) -> float:
    """1 - lambda_2 for a symmetric stochastic matrix (uniform stationary law)."""
    N = P.shape[0]
    if N <= 1:
        return 1.0
    if N <= DENSE_LIMIT:
        A = P.toarray() if sp.issparse(P) else np.asarray(P)
        ev = la.eigvalsh(A)
        return float(1.0 - ev[-2])
    ev = spla.eigsh(P, k=2, which="LA", return_eigenvectors=False, tol=1e-10)
    return float(1.0 - np.sort(ev)[0])


def local_heat_bath_gaps(space: StateSpace, outer_keep: int, sub_blocks: list[BlockOp]):
    """Gaps of the local heat-bath (1/k) sum_i E_i on each fibre of `outer_keep`.

    `sub_blocks` must be blocks whose conditioning refines the fibres of `outer_keep`
    (e.g. pairs inside a triple T when outer_keep = variables outside T).
    Returns the list of gaps over fibres with at least two states.
    """
    fib = group_labels(space, outer_keep)
    gaps = []
    for f in range(int(fib.max()) + 1):
        idx = np.flatnonzero(fib == f)
        if len(idx) < 2:
            continue
        K = np.zeros((len(idx), len(idx)))
        for B in sub_blocks:
            lab = B.labels[idx]
            same = (lab[:, None] == lab[None, :]).astype(float)
            K += same / same.sum(axis=1, keepdims=True)
        K /= len(sub_blocks)
        ev = la.eigvalsh(K)
        gaps.append(1.0 - ev[-2])
    return gaps


def local_decomposition_constants(space: StateSpace, outer_keep: int, sub_blocks: dict,
                                  tol: float = 1e-9) -> dict:
    """decomposition_constants restricted to each fibre of `outer_keep`; returns minima.

    Used with outer_keep = variables outside a vertex set W and sub_blocks = the pair
    blocks inside W, to test local (|W| = 3 or 4) versions of the global inequalities.
    """
    fib = group_labels(space, outer_keep)
    res = {"min_dis": np.inf, "min_ovl": np.inf, "min_all": np.inf}
    for f in range(int(fib.max()) + 1):
        idx = np.flatnonzero(fib == f)
        if len(idx) < 2:
            continue
        local = {t: BlockOp(np.unique(B.labels[idx], return_inverse=True)[1])
                 for t, B in sub_blocks.items()}
        dc = decomposition_constants(local, len(idx), tol)
        for k in res:
            if not np.isnan(dc[k]):
                res[k] = min(res[k], dc[k])
    return res


def decomposition_constants(blocks: dict, N: int, tol: float = 1e-9) -> dict:
    """Generalised Rayleigh quotients behind the Caputo/FQW reduction.

    With R_t = I - E_t, A(f) = sum_t |R_t f|^2 = <f, Q f>, and
      S_ovl(f) = sum over ordered pairs t != t' sharing a vertex/row of <R_t f, R_t' f>,
      S_dis(f) = sum over ordered disjoint pairs of <R_t f, R_t' f>,
    return the minima over f (not in ker Q) of S_ovl/A, S_dis/A and (S_ovl+S_dis)/A.
    The last one equals (smallest positive eigenvalue of Q) - 1, so it is >= 0 iff the
    pair heat-bath chain has gap >= 1/#blocks.  FQW prove S_dis >= 0 (commutation) and
    S_ovl >= 0 (three-row inequality) in the bipartite case.
    """
    keys = list(blocks)
    I = np.eye(N)
    R = {t: I - blocks[t].sparse() @ I for t in keys}
    Q = sum(R.values())
    M_dis = np.zeros((N, N))
    M_ovl = np.zeros((N, N))
    for t in keys:
        D_dis = np.zeros((N, N))
        D_ovl = np.zeros((N, N))
        for u in keys:
            if u == t:
                continue
            if set(t) & set(u):
                D_ovl += R[u]
            else:
                D_dis += R[u]
        M_dis += R[t] @ D_dis
        M_ovl += R[t] @ D_ovl
    M_dis = (M_dis + M_dis.T) / 2
    M_ovl = (M_ovl + M_ovl.T) / 2
    lam, U = la.eigh(Q)
    pos = lam > tol
    W = U[:, pos] / np.sqrt(lam[pos])
    out = {"lambda_min_pos_Q": float(lam[pos].min()) if pos.any() else float("nan")}
    for name, M in (("dis", M_dis), ("ovl", M_ovl), ("all", M_dis + M_ovl)):
        out["min_" + name] = float(la.eigvalsh(W.T @ M @ W).min()) if pos.any() else float("nan")
    return out


def disjoint_commutators(blocks: dict, N: int) -> list[tuple[tuple, tuple, float]]:
    """Operator norm of [E_t, E_u] for every unordered disjoint pair of blocks."""
    keys = list(blocks)
    Es = {t: blocks[t].sparse() for t in keys}
    out = []
    for t, u in combinations(keys, 2):
        if set(t) & set(u):
            continue
        C = (Es[t] @ Es[u] - Es[u] @ Es[t]).toarray()
        out.append((t, u, float(la.norm(C, 2)) if N else 0.0))
    return out
