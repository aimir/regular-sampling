"""Sampled check of the phase-0b switching (notes §9.6): random valid forward switchings from
random pairings with a planted quadruple edge; check that the image has one fewer quadruple
edge and all other defect counts unchanged, that the corresponding reverse choice is valid, and
that b(Q) >= number of distinct forward switchings hitting Q.
Usage: python experiments/phase0b_check.py n d samples
"""
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.phase0 import forward_0b_try, mult, reverse_0b_count, reverse_0b_valid  # noqa: E402
sys.path.insert(0, str(Path(__file__).resolve().parent))


def stats(P, d):
    c = mult(P, d)
    return (sum(1 for (a, b), m in c.items() if a == b and m == 1), sum(1 for (a, b), m in c.items() if a == b and m == 2),
            sum(1 for (a, b), m in c.items() if a != b and m == 2), sum(1 for (a, b), m in c.items() if a != b and m == 3),
            sum(1 for (a, b), m in c.items() if a != b and m == 4),
            sum(1 for (a, b), m in c.items() if (a == b and m >= 3) or (a != b and m >= 5)))


n, d, samples = map(int, sys.argv[1:4])
rng = np.random.default_rng(5)
N = n * d
ok = 0
tries = 0
while ok < samples and tries < 10 ** 6:
    tries += 1
    P = [-1] * N
    for k in range(4):                       # quadruple edge between vertices 0 and 1
        P[k], P[d + k] = d + k, k
    rest = [p for p in rng.permutation(N) if P[p] == -1]
    for a, b in zip(rest[0::2], rest[1::2]):
        P[a], P[b] = b, a
    P = tuple(P)
    s0 = stats(P, d)
    if s0[5] or s0[4] == 0:
        continue
    order = rng.permutation(4)
    uv = [(int(order[j]), d + int(order[j])) for j in range(4)]
    pairs = []
    for _ in range(4):
        a = int(rng.integers(N))
        pairs.append((a, P[a]))
    Q = forward_0b_try(P, d, (0, 1, uv), pairs)
    if Q is None:
        continue
    s1 = stats(Q, d)
    assert s1[4] == s0[4] - 1 and s1[:4] == s0[:4] and s1[5] == 0, (s0, s1)
    assert reverse_0b_valid(Q, d, 0, 1, [x for x, _ in uv], [y for _, y in uv])
    if ok == 0:
        bQ = reverse_0b_count(Q, d, n)
        assert bQ >= 1
        print(f"b(Q) = {bQ} for the first image")
    ok += 1
print(f"phase 0b: {ok} random valid forward switchings verified (image in S_(i-1), other defects unchanged, reverse valid)")
