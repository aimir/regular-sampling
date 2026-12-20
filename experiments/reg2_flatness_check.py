"""REG^2 sanity check (notes/reg2_spec.md): within a stratum S_i (i double edges, no loops or
triples), compare the spread of GW's class-A arrival count b_A(P) (2-path pairs with six distinct
vertices, single pairs, and u_k !~ v_k for k = 1, 2, 3) against the merged count b_A^tot(P) (same,
without the adjacency conditions, which the complementary types I_D/I_T supply).
Usage: python experiments/reg2_flatness_check.py n d samples
"""
import sys
from collections import Counter, defaultdict

import numpy as np

n, d, samples = map(int, sys.argv[1:4])
rng = np.random.default_rng(31)
N = n * d
vert = lambda p: p // d


def counts(P):
    c = Counter()
    for p, q in enumerate(P):
        if p < q:
            c[tuple(sorted((vert(p), vert(q))))] += 1
    if any(a == b or m >= 3 for (a, b), m in c.items()):
        return None
    adj = lambda x, y: c.get(tuple(sorted((x, y))), 0) > 0
    i = sum(1 for m in c.values() if m == 2)
    # labelled 2-paths through w using two single pairs: (end1, w, end2) as vertex triples, ordered
    paths = defaultdict(list)
    for w in range(n):
        sp = [vert(P[p]) for p in range(w * d, w * d + d) if c[tuple(sorted((w, vert(P[p]))))] == 1]
        for a in range(len(sp)):
            for b in range(len(sp)):
                if a != b:
                    paths[w].append((sp[a], sp[b]))
    bA = btot = 0
    for u1 in range(n):
        for v1 in range(n):
            if u1 == v1:
                continue
            a11 = adj(u1, v1)
            for (u2, u3) in paths[u1]:
                for (v2, v3) in paths[v1]:
                    if len({u1, v1, u2, u3, v2, v3}) < 6:
                        continue
                    btot += 1
                    if not (a11 or adj(u2, v2) or adj(u3, v3)):
                        bA += 1
    return i, bA, btot


res = defaultdict(list)
got = 0
while got < samples:
    perm = rng.permutation(N)
    P = [0] * N
    for a, b in zip(perm[0::2], perm[1::2]):
        P[a], P[b] = b, a
    r = counts(P)
    if r is None:
        continue
    i, bA, bt = r
    res[i].append((bA, bt))
    got += 1
print(f"n={n} d={d}: relative std within strata (stratum: count, std(b_A)/mean, std(b_A^tot)/mean)")
for i in sorted(res):
    if len(res[i]) >= 3:
        a = np.array(res[i], float)
        print(f"  i={i:2d}: {len(a):3d}  {a[:,0].std()/a[:,0].mean():.4f}  {a[:,1].std()/a[:,1].mean():.4f}")
