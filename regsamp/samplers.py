"""Samplers for d-regular (or general degree-sequence) graphs.

Most samplers run K independent chains at once in numpy.  State: a boolean adjacency tensor
`adj` of shape (K, n, n), plus, for switch chains, an edge list `E` of shape (K, m, 2).

Chains run for a FIXED NUMBER OF STEPS (attempted moves, rejected ones included).
`switch_jump_chain` counts successful switches instead.  It samples the jump chain, which is
biased towards graphs with many legal switches.  It is kept only to demonstrate that bias;
do not use it as a sampler.
"""
from __future__ import annotations

import numpy as np

from .enumerate import pair_list

# ----------------------------------------------------------------------------
# starting graphs and conversions


def circulant_regular(n: int, d: int) -> np.ndarray:
    """A deterministic d-regular graph on n vertices (requires n*d even, d < n)."""
    if n * d % 2 or not 0 <= d < n:
        raise ValueError("need n*d even and 0 <= d < n")
    A = np.zeros((n, n), dtype=bool)
    for i in range(n):
        for s in range(1, d // 2 + 1):
            A[i, (i + s) % n] = A[(i + s) % n, i] = True
        if d % 2:
            A[i, (i + n // 2) % n] = A[(i + n // 2) % n, i] = True
    assert (A.sum(1) == d).all()
    return A


def havel_hakimi(degseq) -> np.ndarray:
    """Some realization of a graphical degree sequence."""
    n = len(degseq)
    A = np.zeros((n, n), dtype=bool)
    rem = list(degseq)
    for _ in range(n):
        v = max(range(n), key=lambda i: rem[i])
        k = rem[v]
        if k == 0:
            break
        rem[v] = 0
        others = sorted((i for i in range(n) if i != v and not A[v, i]), key=lambda i: -rem[i])[:k]
        if len(others) < k or rem[others[-1]] == 0:
            raise ValueError("degree sequence is not graphical")
        for u in others:
            A[u, v] = A[v, u] = True
            rem[u] -= 1
    return A


def adjacency_to_edges(A: np.ndarray) -> np.ndarray:
    iu, ju = np.nonzero(np.triu(A, 1))
    return np.stack([iu, ju], axis=1)


def to_bitmask(adj: np.ndarray) -> np.ndarray:
    """Pack (K, n, n) adjacency into int64 codes matching regsamp.enumerate (n <= 11)."""
    K, n, _ = adj.shape
    pairs = pair_list(n)
    if len(pairs) > 62:
        raise ValueError("bitmask codes only for n <= 11")
    I = np.array([p[0] for p in pairs])
    J = np.array([p[1] for p in pairs])
    bits = adj[:, I, J].astype(np.int64)
    return bits @ (np.int64(1) << np.arange(len(pairs), dtype=np.int64))


def from_bitmask(n: int, codes) -> np.ndarray:
    pairs = pair_list(n)
    codes = np.asarray(codes, dtype=np.int64)
    adj = np.zeros((len(codes), n, n), dtype=bool)
    for k, (i, j) in enumerate(pairs):
        b = (codes >> k) & 1
        adj[:, i, j] = adj[:, j, i] = b.astype(bool)
    return adj


# ----------------------------------------------------------------------------
# switch chain


def _switch_step(adj, E, rng, active=None):
    """One attempted switch in every chain (or in chains where `active` is True).

    Standard switch chain: choose two distinct edges uniformly, then one of the two
    rewirings uniformly; apply iff the result is simple.  Returns a bool array of which
    chains actually switched.
    """
    K, m, _ = E.shape
    ar = np.arange(K)
    i = rng.integers(0, m, size=K)
    j = rng.integers(0, m - 1, size=K)
    j = j + (j >= i)
    a, b = E[ar, i, 0], E[ar, i, 1]
    c, d = E[ar, j, 0], E[ar, j, 1]
    flip = rng.random(K) < 0.5
    c, d = np.where(flip, d, c), np.where(flip, c, d)
    # rewire {a,b},{c,d} -> {a,c},{b,d}
    ok = (a != c) & (a != d) & (b != c) & (b != d)
    ok &= ~adj[ar, a, c] & ~adj[ar, b, d]
    if active is not None:
        ok &= active
    k = ar[ok]
    a, b, c, d, i, j = a[ok], b[ok], c[ok], d[ok], i[ok], j[ok]
    adj[k, a, b] = adj[k, b, a] = False
    adj[k, c, d] = adj[k, d, c] = False
    adj[k, a, c] = adj[k, c, a] = True
    adj[k, b, d] = adj[k, d, b] = True
    E[k, i, 0], E[k, i, 1] = a, c
    E[k, j, 0], E[k, j, 1] = b, d
    return ok


def switch_chain(A0: np.ndarray, steps: int, K: int, rng) -> np.ndarray:
    """Run K independent switch chains from A0 for exactly `steps` attempted switches."""
    adj = np.repeat(A0[None], K, axis=0).copy()
    E = np.repeat(adjacency_to_edges(A0)[None], K, axis=0).copy()
    for _ in range(steps):
        _switch_step(adj, E, rng)
    return adj


def switch_jump_chain(A0: np.ndarray, successes: int, K: int, rng, max_steps=10**7) -> np.ndarray:
    """BIASED: run until each chain has made `successes` successful switches.

    This samples the jump chain, whose stationary law is proportional to the number of
    legal switches at a graph, not uniform.  Demonstration only.
    """
    adj = np.repeat(A0[None], K, axis=0).copy()
    E = np.repeat(adjacency_to_edges(A0)[None], K, axis=0).copy()
    done = np.zeros(K, dtype=np.int64)
    for _ in range(max_steps):
        active = done < successes
        if not active.any():
            break
        done += _switch_step(adj, E, rng, active)
    return adj


# ----------------------------------------------------------------------------
# Curveball = vertex-pair heat bath


def curveball_chain(A0: np.ndarray, trades: int, K: int, rng) -> np.ndarray:
    """Run K independent undirected Curveball chains for `trades` trades each.

    A trade picks a uniform pair {a,b} and redistributes T = (N(a) xor N(b)) - {a,b}
    uniformly at random, keeping |N(a) cap T|.  This is exactly the vertex-pair heat bath
    E_{a,b} of the notes (Lemma 1); it is reversible w.r.t. the uniform distribution.
    """
    n = A0.shape[0]
    adj = np.repeat(A0[None], K, axis=0).copy()
    ar = np.arange(K)
    cols = np.arange(n)
    for _ in range(trades):
        a = rng.integers(0, n, size=K)
        b = rng.integers(0, n - 1, size=K)
        b = b + (b >= a)
        ra, rb = adj[ar, a], adj[ar, b]                      # (K, n)
        T = ra ^ rb
        T[ar, a] = False
        T[ar, b] = False
        k = (ra & T).sum(axis=1)                             # neighbours of a to keep
        keys = np.where(T, rng.random((K, n)), np.inf)
        rank = np.argsort(np.argsort(keys, axis=1), axis=1)  # rank of each column
        new_a = T & (rank < k[:, None])
        new_b = T & ~new_a
        ra2 = np.where(T, new_a, ra)
        rb2 = np.where(T, new_b, rb)
        adj[ar, a] = ra2
        adj[ar, b] = rb2
        adj[ar[:, None], cols[None, :], a[:, None]] = ra2
        adj[ar[:, None], cols[None, :], b[:, None]] = rb2
    return adj


# ----------------------------------------------------------------------------
# exact samplers (tiny instances only)


def configuration_rejection(n: int, d: int, K: int, rng, max_trials=10**7) -> np.ndarray:
    """Exactly uniform: random pairing of nd points, reject if not simple.

    Expected number of trials ~ exp((d^2 - 1)/4), so only for small d.
    """
    out = np.zeros((K, n, n), dtype=bool)
    pts = np.repeat(np.arange(n), d)
    done = 0
    trials = 0
    while done < K:
        trials += 1
        if trials > max_trials:
            raise RuntimeError("too many rejections")
        perm = rng.permutation(pts).reshape(-1, 2)
        u, v = perm[:, 0], perm[:, 1]
        if (u == v).any():
            continue
        lo, hi = np.minimum(u, v), np.maximum(u, v)
        if len(set(zip(lo.tolist(), hi.tolist()))) < len(lo):
            continue
        out[done, u, v] = out[done, v, u] = True
        done += 1
    return out


def enumeration_sampler(states: list[int], n: int, K: int, rng) -> np.ndarray:
    """Exactly uniform by choosing from a full enumeration (tiny n only)."""
    idx = rng.integers(0, len(states), size=K)
    return from_bitmask(n, np.asarray(states, dtype=np.int64)[idx])
