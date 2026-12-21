"""Sanity check for notes/exact_sampling.md §17: the stage-0 count of incremental relaxation
(AGW arXiv:1905.03446, b_d(G',∅) = number of simple ordered 2-paths) in a d-regular multigraph
with only single and double edges equals F(j,q) = n d(d-1) - 8jd + 12j + 8q,
where j = #double edges and q = sum_v C(k_v,2), k_v = #doubles at v."""
import random, itertools
from collections import Counter

def random_multigraph(n, d, rng):
    # configuration model, resample until no loops and no triple edges
    while True:
        pts = [v for v in range(n) for _ in range(d)]
        rng.shuffle(pts)
        E = Counter()
        ok = True
        for a, b in zip(pts[::2], pts[1::2]):
            if a == b: ok = False; break
            E[frozenset((a, b))] += 1
        if ok and max(E.values()) <= 2:
            return E

def check(n, d, rng):
    E = random_multigraph(n, d, rng)
    simple_nb = {v: [] for v in range(n)}
    k = Counter()
    for e, m in E.items():
        a, b = tuple(e)
        if m == 1:
            simple_nb[a].append(b); simple_nb[b].append(a)
        else:
            k[a] += 1; k[b] += 1
    direct = sum(len(L) * (len(L) - 1) for L in simple_nb.values())
    j = sum(1 for m in E.values() if m == 2)
    q = sum(c * (c - 1) // 2 for c in k.values())
    F = n * d * (d - 1) - 8 * j * d + 12 * j + 8 * q
    return direct, F, j, q

if __name__ == "__main__":
    rng = random.Random(1)
    for (n, d) in [(30, 6), (40, 9), (60, 12), (50, 15)]:
        for _ in range(20):
            direct, F, j, q = check(n, d, rng)
            assert direct == F, (n, d, direct, F)
        print(f"n={n} d={d}: 20/20 multigraphs, direct count == F(j,q) (last j={j}, q={q})")
