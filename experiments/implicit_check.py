"""Lemma IMPLICIT (§95), executable check. SAR over vertex exposure on tiny degree sequences, with some nodes
declared IMPLICIT (U := sum of children's U, never computed by the sampler) and accessed only through the
nested coin oracle Coin(v) of §95. Explicit nodes use single-shot proposal + coin steps (valid SAR because their
U dominates max_c U(c)/q(c)). The proposal at every node is uniform over d_1-subsets. Output must be exactly
uniform: checked by Monte Carlo against the harness's full_report. (Brute-force recursion is used only to SET the
explicit U values and envelopes, never to make random decisions.)"""
import itertools, sys
from functools import lru_cache
from math import comb
import numpy as np
sys.path.insert(0, ".")
from experiments.sar_sampler import count, children

def implicit(d):
    return len(d) > 1 and sum(d) % 4 == 0          # arbitrary rule, makes implicit nodes nest

def q(d):
    return 1.0 / comb(len(d) - 1, d[0])            # uniform proposal over d_1-subsets

@lru_cache(maxsize=None)
def U(d):
    """True U values (used to set explicit U's and envelopes only)."""
    if not d:
        return 1.0
    kids = [c for _, c in children(d) if count(c) > 0]
    if implicit(d):
        return sum(U(c) for c in kids)
    base = count(d) * (1 + 0.2 * len(d))
    need = max([U(c) / q(d) for c in kids] + [BZ(c) / q(d) for c in kids if implicit(c)] + [0.0])
    return max(base, need)

@lru_cache(maxsize=None)
def BZ(d):
    """Envelope B_v Z_v for implicit v: >= U(c)/q(c) and >= BZ(c)/q(c) for implicit children c."""
    kids = [c for _, c in children(d) if count(c) > 0]
    return max([U(c) / q(d) for c in kids] + [BZ(c) / q(d) for c in kids if implicit(c)])

def draw_child(d, rng):
    k = d[0]; rest = list(d[1:]); S = sorted(rng.choice(len(rest), k, replace=False)) if k else []
    c = rest[:]
    for j in S: c[j] -= 1
    return tuple(S), tuple(c)

def accept_child(c, scale, rng):
    """Heads with probability U(c)/scale, using Coin(c) if c is implicit (requires BZ(c) <= scale)."""
    if count(c) == 0:
        return False
    if implicit(c):
        return coin(c, rng) and rng.random() < BZ(c) / scale
    return rng.random() < U(c) / scale

def coin(v, rng):
    """Heads with probability exactly U(v)/BZ(v)."""
    _, c = draw_child(v, rng)
    return accept_child(c, q(v) * BZ(v), rng)

def sample(d0, rng):
    n = len(d0); A = np.zeros((n, n), dtype=np.int64); node = tuple(d0); off = 0
    while node:
        if implicit(node):          # rho = 1: repeat until accept
            while True:
                S, c = draw_child(node, rng)
                if accept_child(c, q(node) * BZ(node), rng): break
        else:                        # single shot
            S, c = draw_child(node, rng)
            if not accept_child(c, q(node) * U(node), rng): return None
        for j in S: A[off, off + 1 + j] = A[off + 1 + j, off] = 1
        node = c; off += 1
    return A

if __name__ == "__main__":
    from regsamp.enumerate import realizations
    from regsamp.uniformity import full_report
    rng = np.random.default_rng(16)
    for d0, K in [((2,) * 6, 3500), ((3,) * 6, 3500)]:
        states = realizations(d0); out = []
        n_impl = sum(1 for _ in [0])
        while len(out) < K:
            A = sample(d0, rng)
            if A is not None: out.append(A)
        rep = full_report(np.array(out), states, len(d0))
        print(f"d={d0}: {len(states)} graphs, {K} samples; " + "; ".join(f"{r.name}: p={r.pvalue:.3f}" for r in rep))
