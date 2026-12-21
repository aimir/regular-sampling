"""Lemma HYP (§81): in a uniform random d-regular graph on [n], the neighbourhood of a fixed vertex is a
uniformly random d-subset of the other vertices (permutation invariance). Hence for any fixed set T not
containing j, e(j, T) is exactly hypergeometric(n-1, d, |T|). Exact check by enumeration."""
import sys
from collections import Counter
from math import comb
sys.path.insert(0, ".")
from regsamp.enumerate import realizations, edges_of

def neighbourhood_counts(n, d, j=0):
    c = Counter()
    for g in realizations((d,) * n):
        nb = tuple(sorted(b if a == j else a for a, b in edges_of(n, int(g)) if j in (a, b)))
        c[nb] += 1
    return c

if __name__ == "__main__":
    for n, d in [(6, 2), (7, 2), (8, 3), (7, 4)]:
        c = neighbourhood_counts(n, d)
        assert len(c) == comb(n - 1, d) and len(set(c.values())) == 1, (n, d)
        print(f"n={n} d={d}: all {comb(n-1, d)} neighbourhoods of vertex 0 equally likely ({next(iter(c.values()))} graphs each)")
