"""Exact enumeration of small state spaces.

Graphs on vertex set {0,...,n-1} are stored as Python ints: bit pair_index(i,j) is set
iff {i,j} is an edge.  Binary m x n matrices are stored the same way with bit i*n+j.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import combinations


@lru_cache(maxsize=None)
def pair_list(n: int) -> tuple[tuple[int, int], ...]:
    return tuple(combinations(range(n), 2))


@lru_cache(maxsize=None)
def pair_index_table(n: int) -> dict[tuple[int, int], int]:
    return {p: k for k, p in enumerate(pair_list(n))}


def pidx(n: int, i: int, j: int) -> int:
    if i > j:
        i, j = j, i
    return pair_index_table(n)[(i, j)]


def edges_of(n: int, g: int) -> list[tuple[int, int]]:
    return [p for k, p in enumerate(pair_list(n)) if g >> k & 1]


def degrees(n: int, g: int) -> tuple[int, ...]:
    deg = [0] * n
    for i, j in edges_of(n, g):
        deg[i] += 1
        deg[j] += 1
    return tuple(deg)


def is_graphical(seq) -> bool:
    """Erdos-Gallai test."""
    d = sorted(seq, reverse=True)
    if sum(d) % 2:
        return False
    n = len(d)
    for k in range(1, n + 1):
        lhs = sum(d[:k])
        rhs = k * (k - 1) + sum(min(x, k) for x in d[k:])
        if lhs > rhs:
            return False
    return True


def graphical_sequences(n: int) -> list[tuple[int, ...]]:
    """All non-increasing graphical degree sequences of length n."""
    out = []

    def rec(prefix, maxv):
        if len(prefix) == n:
            if is_graphical(prefix):
                out.append(tuple(prefix))
            return
        for v in range(maxv, -1, -1):
            rec(prefix + [v], v)

    rec([], n - 1)
    return out


def realizations(degseq) -> list[int]:
    """All labelled simple graphs with the given (labelled) degree sequence."""
    n = len(degseq)
    pairs = pair_list(n)
    m = len(pairs)
    # remaining number of pairs (i, j) with j > current that still involve vertex i,
    # used for pruning: rem_slots[k][v] = number of pairs at positions >= k containing v
    rem_slots = [[0] * n for _ in range(m + 1)]
    for k in range(m - 1, -1, -1):
        rem_slots[k] = rem_slots[k + 1][:]
        i, j = pairs[k]
        rem_slots[k][i] += 1
        rem_slots[k][j] += 1
    need = list(degseq)
    out: list[int] = []

    def rec(k, g):
        if k == m:
            if not any(need):
                out.append(g)
            return
        i, j = pairs[k]
        slots = rem_slots[k]
        # prune: every vertex must still be able to reach its degree
        # (only i and j change at this step; others were checked when they changed)
        # option 1: add edge
        if need[i] > 0 and need[j] > 0:
            need[i] -= 1
            need[j] -= 1
            if need[i] <= slots[i] - 1 and need[j] <= slots[j] - 1:
                rec(k + 1, g | (1 << k))
            need[i] += 1
            need[j] += 1
        # option 2: skip edge
        if need[i] <= slots[i] - 1 and need[j] <= slots[j] - 1:
            rec(k + 1, g)

    rec(0, 0)
    return out


def regular_graphs(n: int, d: int) -> list[int]:
    return realizations((d,) * n)


# ----------------------------------------------------------------------------
# bipartite / binary matrices with fixed margins


def binary_matrices(rows, cols) -> list[int]:
    """All m x n 0/1 matrices with row sums `rows` and column sums `cols` (bit i*n+j)."""
    m, n = len(rows), len(cols)
    out: list[int] = []
    colneed = list(cols)

    def rec(i, g):
        if i == m:
            if not any(colneed):
                out.append(g)
            return
        rows_left = m - i  # including row i
        for S in combinations(range(n), rows[i]):
            if any(colneed[j] == 0 for j in S):
                continue
            for j in S:
                colneed[j] -= 1
            # columns must still be fillable by remaining rows
            if all(c <= rows_left - 1 for c in colneed):
                gi = g
                for j in S:
                    gi |= 1 << (i * n + j)
                rec(i + 1, gi)
            for j in S:
                colneed[j] += 1

    rec(0, 0)
    return out
