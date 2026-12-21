"""Route 4' (§73): sequential acceptance-rejection (SAR) over vertex exposure.
Node = degree sequence on the remaining vertices (in order). Children of d = (d_1, ..., d_m): subsets S of
{2..m} with |S| = d_1, child = (d_j - [j in S])_{j>=2}. U is any function with
  U(empty) = 1, U >= 0, and for every node with U(d) > 0: sum_S U(child_S) <= U(d),
and U(d) > 0 whenever d is graphical. Then SAR outputs every graph with probability exactly 1/U(root)
(Lemma SAR)."""
import itertools
from functools import lru_cache
import numpy as np

@lru_cache(maxsize=None)
def count(d):
    """Exact number of labelled simple graphs with degree sequence d (tuple), by the same self-reduction."""
    if len(d) == 0:
        return 1
    if sum(d) % 2 or min(d) < 0 or max(d) > len(d) - 1:
        return 0
    k, rest = d[0], d[1:]
    tot = 0
    for S in itertools.combinations(range(len(rest)), k):
        child = list(rest)
        for j in S:
            child[j] -= 1
        tot += count(tuple(child))
    return tot

def children(d):
    k, rest = d[0], d[1:]
    for S in itertools.combinations(range(len(rest)), k):
        child = list(rest)
        for j in S:
            child[j] -= 1
        yield S, tuple(child)

def sar_sample(d, U, rng):
    """One attempt. Returns the adjacency matrix, or None on rejection."""
    n = len(d); A = np.zeros((n, n), dtype=np.int64); node = tuple(d); off = 0
    while node:
        u = U(node)
        opts = [(S, c, U(c)) for S, c in children(node)]
        tot = sum(w for _, _, w in opts)
        assert tot <= u * (1 + 1e-12), "superadditivity violated"
        r = rng.random() * u
        for S, c, w in opts:
            if r < w:
                for j in S:
                    A[off, off + 1 + j] = A[off + 1 + j, off] = 1
                node = c; off += 1; break
            r -= w
        else:
            return None
    return A

def path_probability(A, U):
    """Exact probability that SAR outputs the graph A: the product of U(child)/U(parent) along its path."""
    n = len(A); node = tuple(int(x) for x in A.sum(1)); p = 1.0
    for v in range(n):
        S = tuple(j - v - 1 for j in range(v + 1, n) if A[v, j])
        child = list(node[1:])
        for j in S:
            child[j] -= 1
        child = tuple(child)
        p *= U(child) / U(node); node = child
    return p

def slack_U(K=lambda m: 1 + 0.3 * m):
    """A valid test bound: U(d) = count(d) * K(len(d)) with K nondecreasing in m and K(0) = 1."""
    def U(d):
        return count(d) * (K(len(d)) if len(d) else 1.0)
    return U
