"""The conditional three-vertex model of the graph switch chain.

Fix a triple T = {0,1,2} of vertices and the induced graph on V - T.  Outside vertices
with residual degree 0 or 3 towards T are forced and dropped.  What remains:

* p outside vertices of residual 1 ("P-columns"): each is joined to exactly one vertex of T,
* q outside vertices of residual 2 ("Q-columns"): each misses exactly one vertex of T,
* the three triangle edges t01, t02, t12 inside T,

subject to deg_T-part(i) = D_i for i in T, where for vertex i
    D_i = |A_i| + (q - |B_i|) + sum_{j != i} t_ij
(A_i = P-columns joined to i, B_i = Q-columns missing i).

The block for the pair T - {i} conditions on F_i = sigma(A_i, B_i) (the induced graph on
V - {j,k} contains no triangle edge).  Dropping t (forcing t = 0) gives exactly the
Fu-Qin-Wang three-row model, which serves as a sanity check.

The graph analogue of FQW Theorem 5.1 is:  gap((P_0 + P_1 + P_2)/3) >= 1/3.
"""
from __future__ import annotations

from itertools import product

import numpy as np

from .chains import BlockOp
from .spectral import spectral_gap


def three_vertex_states(p: int, q: int, D, with_triangle: bool = True):
    """Return list of states (A, B, t) where A[c] in {0,1,2} for P-columns, B likewise for Q."""
    ts = list(product((0, 1), repeat=3)) if with_triangle else [(0, 0, 0)]
    states = []
    for A in product(range(3), repeat=p):
        a = [A.count(i) for i in range(3)]
        for B in product(range(3), repeat=q):
            b = [B.count(i) for i in range(3)]
            for t01, t02, t12 in ts:
                tdeg = (t01 + t02, t01 + t12, t02 + t12)
                if all(a[i] + q - b[i] + tdeg[i] == D[i] for i in range(3)):
                    states.append((A, B, (t01, t02, t12)))
    return states


def three_vertex_blocks(states) -> list[BlockOp]:
    blocks = []
    for i in range(3):
        keys: dict = {}
        lab = np.empty(len(states), dtype=np.int64)
        for k, (A, B, _t) in enumerate(states):
            key = (tuple(c == i for c in A), tuple(c == i for c in B))
            lab[k] = keys.setdefault(key, len(keys))
        blocks.append(BlockOp(lab))
    return blocks


def three_vertex_gap(p: int, q: int, D, with_triangle: bool = True):
    import scipy.sparse as sp
    states = three_vertex_states(p, q, D, with_triangle)
    N = len(states)
    if N < 2:
        return N, None
    blocks = three_vertex_blocks(states)
    K = sp.csr_matrix((N, N))
    for B in blocks:
        K = K + B.sparse()
    return N, spectral_gap(K / 3)


def triangle_edge_count(p: int, q: int, D) -> int | None:
    """Number of edges inside T, which is the same for every state of the model:
    sum_i D_i = p + 2q + 2 e_T.  Returns None if the model is empty for parity reasons."""
    r = sum(D) - p - 2 * q
    if r % 2 or not 0 <= r // 2 <= 3:
        return None
    return r // 2


def fqw_equivalent(p: int, q: int, D):
    """Parameters (p', q', D') of an FQW three-row model isomorphic to the graph model.

    e_T = 0: triangle empty, same model.            e_T = 3: triangle full, D' = D - 2.
    e_T = 1: the unique edge is T - {r}; r plays the role of one extra Q-column (missed by r).
    e_T = 2: the missing edge is T - {r}; r plays the role of one extra P-column (taken by r).
    The bijection maps F_i = sigma(A_i, B_i) to FQW's row sigma-algebra sigma(A'_i, B'_i).
    """
    e = triangle_edge_count(p, q, D)
    if e is None:
        return None
    if e == 0:
        return p, q, tuple(D)
    if e == 1:
        return p, q + 1, tuple(D)
    if e == 2:
        return p + 1, q, tuple(x - 1 for x in D)
    return p, q, tuple(x - 2 for x in D)
