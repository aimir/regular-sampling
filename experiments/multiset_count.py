"""Lemma BASE (§77): exact counting (and hence exact sampling) of labelled graphs with a given degree
sequence on m vertices in time 4^m e^m poly(m), by dynamic programming over degree MULTISETS.
State: sorted tuple of residual degrees. Expose a vertex of the largest degree; its neighbourhood is chosen by
picking k_c vertices from each remaining degree class c (sum k_c = d_1), with weight prod_c C(n_c, k_c).
N(multiset) depends only on the multiset, by symmetry."""
import itertools, sys
from functools import lru_cache
from math import comb
sys.path.insert(0, ".")

@lru_cache(maxsize=None)
def N_ms(ms):
    """ms: sorted tuple (non-increasing) of degrees."""
    if not ms:
        return 1
    m = len(ms)
    if sum(ms) % 2 or ms[0] > m - 1 or ms[-1] < 0:
        return 0
    d1, rest = ms[0], ms[1:]
    classes = sorted(set(rest), reverse=True)
    sizes = [rest.count(c) for c in classes]
    tot = 0
    def rec(i, left, w, newlist):
        nonlocal tot
        if i == len(classes):
            if left == 0:
                tot += w * N_ms(tuple(sorted(newlist, reverse=True)))
            return
        c, nc = classes[i], sizes[i]
        for k in range(0, min(nc, left) + 1):
            rec(i + 1, left - k, w * comb(nc, k), newlist + [c - 1] * k + [c] * (nc - k))
    rec(0, d1, 1, [])
    return tot

def count_seq(d):
    return N_ms(tuple(sorted(d, reverse=True)))

if __name__ == "__main__":
    import numpy as np
    from experiments.sar_sampler import count
    rng = np.random.default_rng(4); checked = 0
    for m in range(2, 10):
        for _ in range(15):
            d = tuple(int(x) for x in rng.integers(0, m, size=m))
            assert count_seq(d) == count(d), d
            checked += 1
    # a larger regular case against known values: 3-regular graphs on 10 vertices = 11180820 (OEIS A002829)
    v = count_seq((3,) * 10)
    print(f"multiset DP == brute self-reduction on {checked} random sequences (m <= 9); "
          f"RG(10,3) = {v} (OEIS A002829: 11180820); states cached: {N_ms.cache_info().currsize}")
