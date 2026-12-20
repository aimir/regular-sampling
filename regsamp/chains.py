"""Transition operators on small, exactly enumerated state spaces.

All chains here are reversible w.r.t. the uniform distribution, so their transition
matrices are symmetric and spectral gaps are computed with symmetric eigensolvers.

Normalisations (chosen to match Fu-Qin-Wang, arXiv:2606.22636):

* bipartite swap chain on m x n 0/1 matrices: lazy 1/2, then a uniform row pair and a
  uniform column pair; each legal swap has probability 1 / (2 C(m,2) C(n,2)).
* graph switch chain on n vertices ("vertex-pair" form): lazy 1/2, then a uniform vertex
  pair {a,b} and a uniform pair {u,v} from the other n-2 vertices; switch rows a,b on
  columns u,v if legal.  Each legal switch (an alternating 4-cycle) is seen from two
  (row-pair, column-pair) choices, so it has probability 1 / (C(n,2) C(n-2,2)).
  This is the standard switch chain (pick two edges, rewire) up to the holding
  probability, so spectral gaps differ by an explicit factor only.
"""
from __future__ import annotations

from dataclasses import dataclass, field
from itertools import combinations
from math import comb

import numpy as np
import scipy.sparse as sp

from .enumerate import pair_list, pidx


@dataclass
class StateSpace:
    states: list[int]
    index: dict[int, int] = field(init=False)

    def __post_init__(self):
        self.index = {s: k for k, s in enumerate(self.states)}

    def __len__(self):
        return len(self.states)


# ----------------------------------------------------------------------------
# switch moves


def graph_switch_neighbours(n: int, g: int) -> list[int]:
    """All graphs obtained from g by one switch (distinct results, each exactly once)."""
    edges = [p for k, p in enumerate(pair_list(n)) if g >> k & 1]
    out = []
    for (a, b), (c, d) in combinations(edges, 2):
        if len({a, b, c, d}) < 4:
            continue
        rem = (1 << pidx(n, a, b)) | (1 << pidx(n, c, d))
        for (x1, y1), (x2, y2) in (((a, c), (b, d)), ((a, d), (b, c))):
            e1, e2 = pidx(n, x1, y1), pidx(n, x2, y2)
            if g >> e1 & 1 or g >> e2 & 1:
                continue
            out.append((g & ~rem) | (1 << e1) | (1 << e2))
    return out


def matrix_swap_neighbours(m: int, n: int, x: int) -> list[int]:
    out = []
    for a, b in combinations(range(m), 2):
        for u, v in combinations(range(n), 2):
            bits = [a * n + u, a * n + v, b * n + u, b * n + v]
            vals = [x >> t & 1 for t in bits]
            if vals == [1, 0, 0, 1] or vals == [0, 1, 1, 0]:
                mask = sum(1 << t for t in bits)
                out.append(x ^ mask)
    return out


def switch_chain_matrix(space: StateSpace, neighbours, p_move: float) -> sp.csr_matrix:
    """Sparse transition matrix: each neighbour gets p_move, the rest is holding."""
    N = len(space)
    rows, cols, vals = [], [], []
    for k, s in enumerate(space.states):
        nb = neighbours(s)
        for t in nb:
            rows.append(k)
            cols.append(space.index[t])
            vals.append(p_move)
        rows.append(k)
        cols.append(k)
        vals.append(1.0 - p_move * len(nb))
    return sp.csr_matrix((vals, (rows, cols)), shape=(N, N))


def graph_switch_matrix(n: int, space: StateSpace) -> sp.csr_matrix:
    p = 1.0 / (comb(n, 2) * comb(n - 2, 2))
    return switch_chain_matrix(space, lambda g: graph_switch_neighbours(n, g), p)


def graph_switch_matrix_std(n: int, space: StateSpace) -> sp.csr_matrix:
    """Standard switch chain (as in regsamp.samplers.switch_chain): two uniform distinct
    edges, one of two rewirings; each legal switch has probability 1/(2 C(m,2))."""
    m = bin(space.states[0]).count("1")
    p = 1.0 / (2 * comb(m, 2))
    return switch_chain_matrix(space, lambda g: graph_switch_neighbours(n, g), p)


def bipartite_swap_matrix(m: int, n: int, space: StateSpace) -> sp.csr_matrix:
    p = 1.0 / (2 * comb(m, 2) * comb(n, 2))
    return switch_chain_matrix(space, lambda x: matrix_swap_neighbours(m, n, x), p)


# ----------------------------------------------------------------------------
# block heat-bath operators.  A block is described by a bitmask `keep`: E_block is the
# conditional expectation given the bits in `keep` (the variables outside the block).


def group_labels(space: StateSpace, keep: int) -> np.ndarray:
    keys: dict[int, int] = {}
    lab = np.empty(len(space), dtype=np.int64)
    for k, s in enumerate(space.states):
        lab[k] = keys.setdefault(s & keep, len(keys))
    return lab


class BlockOp:
    """Conditional expectation onto a partition of the state space (uniform measure)."""

    def __init__(self, labels: np.ndarray):
        self.labels = labels
        self.ngroups = int(labels.max()) + 1 if len(labels) else 0
        self.sizes = np.bincount(labels, minlength=self.ngroups).astype(float)

    def apply(self, f: np.ndarray) -> np.ndarray:
        """E f for f of shape (N,) or (N, k)."""
        if f.ndim == 1:
            s = np.bincount(self.labels, weights=f, minlength=self.ngroups)
            return (s / self.sizes)[self.labels]
        out = np.empty_like(f, dtype=float)
        for c in range(f.shape[1]):
            out[:, c] = self.apply(f[:, c])
        return out

    def sparse(self) -> sp.csr_matrix:
        N = len(self.labels)
        order = np.argsort(self.labels, kind="stable")
        rows, cols, vals = [], [], []
        start = 0
        lab_sorted = self.labels[order]
        while start < N:
            end = start
            while end < N and lab_sorted[end] == lab_sorted[start]:
                end += 1
            members = order[start:end]
            w = 1.0 / len(members)
            for i in members:
                for j in members:
                    rows.append(i)
                    cols.append(j)
                    vals.append(w)
            start = end
        return sp.csr_matrix((vals, (rows, cols)), shape=(N, N))

    def dense(self) -> np.ndarray:
        N = len(self.labels)
        E = np.zeros((N, N))
        same = self.labels[:, None] == self.labels[None, :]
        E[same] = 1.0
        E /= self.sizes[self.labels][:, None]
        return E


def graph_vertex_pair_keep(n: int, theta) -> int:
    """Bitmask of pairs NOT touching any vertex of theta (i.e. the induced graph on V-theta)."""
    th = set(theta)
    keep = 0
    for k, (i, j) in enumerate(pair_list(n)):
        if i not in th and j not in th:
            keep |= 1 << k
    return keep


def matrix_row_keep(m: int, n: int, rows_block) -> int:
    rb = set(rows_block)
    keep = 0
    for i in range(m):
        if i in rb:
            continue
        for j in range(n):
            keep |= 1 << (i * n + j)
    return keep


def graph_pair_blocks(n: int, space: StateSpace) -> dict[tuple[int, int], BlockOp]:
    return {th: BlockOp(group_labels(space, graph_vertex_pair_keep(n, th)))
            for th in combinations(range(n), 2)}


def matrix_rowpair_blocks(m: int, n: int, space: StateSpace) -> dict[tuple[int, int], BlockOp]:
    return {th: BlockOp(group_labels(space, matrix_row_keep(m, n, th)))
            for th in combinations(range(m), 2)}


def heat_bath_matrix(blocks: dict, N: int) -> sp.csr_matrix:
    P = sp.csr_matrix((N, N))
    for B in blocks.values():
        P = P + B.sparse()
    return P / len(blocks)


# ----------------------------------------------------------------------------
# cut chain M (notes/fqw_port.md, section 6): pick a uniform random bipartition (L, R) of
# the vertices and resample all L-R edges uniformly given G[L] and G[R].


def cut_keep(n: int, L) -> int:
    """Bitmask of the pairs NOT crossing the cut (L, V - L)."""
    Ls = set(L)
    keep = 0
    for k, (i, j) in enumerate(pair_list(n)):
        if (i in Ls) == (j in Ls):
            keep |= 1 << k
    return keep


def cut_blocks(n: int, space: StateSpace) -> list[BlockOp]:
    """One BlockOp per cut; L and V - L give the same cut, so fix vertex n-1 in R."""
    return [BlockOp(group_labels(space, cut_keep(n, [i for i in range(n - 1) if m >> i & 1])))
            for m in range(1 << (n - 1))]


def cut_chain_apply(blocks: list[BlockOp], f):
    return sum(B.apply(f) for B in blocks) / len(blocks)
