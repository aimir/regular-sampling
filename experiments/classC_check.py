"""Class C (4-cycle-closing d-switching, notes §13): exact reverse count b_C(P) on random pairings
with no loops/triples, versus the lower bound of Lemma C1:
  b_C(P) >= 16 * [ i(i - (d-2)) ] * (d-2)^2 - 16 * i^2 * X,  X = 2*(d-2)*(4+? ) ... (see notes)
Here we report b_C / (16 * i^2 * (d-2)^2) and the explicit Lemma-C1 bound
  LB_C = 16*(d-2)^2 * i*(i-(d-2)) - 16*i*i*(d-2)*(6*d + 3*d*d)   [coincidences + 3 adjacency types].
Usage: python experiments/classC_check.py n d samples
"""
import sys
from collections import Counter

import numpy as np

n, d, samples = map(int, sys.argv[1:4])
rng = np.random.default_rng(9)
N = n * d
v = lambda p: p // d


def bC(P):
    c = Counter()
    for p, q in enumerate(P):
        if p < q:
            c[tuple(sorted((v(p), v(q))))] += 1
    if any(a == b or m >= 3 for (a, b), m in c.items()):
        return None, None
    adj = lambda x, y: c.get(tuple(sorted((x, y))), 0) > 0
    doubles = [e for e, m in c.items() if m == 2]
    i = len(doubles)
    single_pts = {w: [p for p in range(w * d, w * d + d) if c[tuple(sorted((w, v(P[p]))))] == 1] for w in range(n)}
    cnt = 0
    for D1 in doubles:
        for D2 in doubles:
            if set(D1) & set(D2):
                continue
            for u1, u3 in (D1, D1[::-1]):
                for v1, v3 in (D2, D2[::-1]):
                    if adj(u1, v1) or adj(u3, v3):
                        continue
                    for p1 in single_pts[u1]:
                        u2 = v(P[p1])
                        for p2 in single_pts[v1]:
                            v2 = v(P[p2])
                            if len({u1, u3, v1, v3, u2, v2}) < 6 or adj(u2, v2):
                                continue
                            cnt += 4      # 2 x 2 choices of which pair of each double edge is used
    return i, cnt


got = 0
while got < samples:
    perm = rng.permutation(N)
    P = [0] * N
    for a, b in zip(perm[0::2], perm[1::2]):
        P[a], P[b] = b, a
    i, cnt = bC(P)
    if i is None or i < 2:
        continue
    lb = 16 * (d - 2) ** 2 * i * (i - (d - 2)) - 16 * i * i * (d - 2) * (6 * d + 3 * d * d)
    ideal = 16 * i * i * (d - 2) ** 2
    print(f"i={i:3d}  b_C={cnt:9d}  b_C/ideal={cnt / ideal:.3f}  LB_C={lb}  ok={cnt >= lb}")
    got += 1
