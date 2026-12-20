"""Check phase-0a switchings (notes §9.6) on random pairings containing double loops:
(1) forward images lie in S_{i-1} with other defect counts unchanged;
(2) for each image Q, the number of forward switchings from the sampled P that land on Q is at
    most b(Q) (consistency of the reverse rule), and b(Q) >= LB formula with the actual defect
    counts; f(P) <= UB.
Usage: python experiments/phase0_check.py n d trials
"""
import sys
from collections import Counter
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.phase0 import LB_0a, UB_0a, defect_points, forward_0a, mult, reverse_0a_count  # noqa: E402


def stats(P, d):
    c = mult(P, d)
    L = sum(1 for (a, b), m in c.items() if a == b and m == 1)
    L2 = sum(1 for (a, b), m in c.items() if a == b and m == 2)
    D = sum(1 for (a, b), m in c.items() if a != b and m == 2)
    T = sum(1 for (a, b), m in c.items() if a != b and m == 3)
    Q4 = sum(1 for (a, b), m in c.items() if a != b and m == 4)
    bad = sum(1 for (a, b), m in c.items() if (a == b and m >= 3) or (a != b and m >= 5))
    return L, L2, D, T, Q4, bad


n, d, trials = map(int, sys.argv[1:4])
rng = np.random.default_rng(3)
N = n * d
checked = 0
while checked < trials:
    perm = rng.permutation(N)
    # plant a double loop at vertex 0 and pair the rest at random
    rest = [p for p in perm if p >= d] + list(range(4, d))
    P = [-1] * N
    P[0], P[1], P[2], P[3] = 1, 0, 3, 2
    rest = [p for p in rng.permutation(N) if p not in (0, 1, 2, 3)]
    for a, b in zip(rest[0::2], rest[1::2]):
        P[a], P[b] = b, a
    P = tuple(P)
    s0 = stats(P, d)
    if s0[5] or s0[1] == 0:
        continue
    images = forward_0a(P, d)
    f = len(images)
    assert f <= UB_0a(s0[1], n, d)
    hits = Counter(images)
    pi_max = len(defect_points(P, d, mult(P, d)))
    for Q, k in list(hits.items())[:3]:
        s1 = stats(Q, d)
        assert s1[1] == s0[1] - 1 and s1[0] == s0[0] and s1[2:5] == s0[2:5] and s1[5] == 0
        bQ = reverse_0a_count(Q, d, n)
        assert k <= bQ, (k, bQ)
        lb = LB_0a(n, d, pi_max, s0[0])
        assert bQ >= lb
    checked += 1
    print(f"trial {checked}: stats {s0}, f = {f} (UB {UB_0a(s0[1], n, d)}), images {len(hits)}, ok", flush=True)

# bijection check: reverse-valid choices from an image Q give P in S_i whose matching forward
# switching is valid and returns Q
from regsamp.phase0 import reverse_0a_choices, forward_0a  # noqa: E402
Qs = list(hits)[:2]
nrev = 0
for Q in Qs:
    sQ = stats(Q, d)
    for k, (Pstar, lab) in enumerate(reverse_0a_choices(Q, d, n)):
        if k % 97:
            continue
        sP = stats(Pstar, d)
        assert sP[1] == sQ[1] + 1 and sP[0] == sQ[0] and sP[2:5] == sQ[2:5] and sP[5] == 0, (sP, sQ)
        assert Q in set(forward_0a(Pstar, d))
        nrev += 1
        if nrev >= 6:
            break
print(f"bijection check: {nrev} reverse choices verified (pre-image in S_i+1 strata, forward switching valid, returns Q)")
