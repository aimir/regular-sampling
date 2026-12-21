"""§104 end-to-end toy check of Lemma LEAF-COIN inside SAR.

Terminal nodes (m <= HM residual vertices) get U(f) := N(f), the exact number of completions, which the sampler
never computes. The parent v of terminal nodes (m = HM + 1) realises its step with coins only:
- propose a child S uniformly among the L children with nonnegative residual degrees (the others have N = 0);
- run the f/b-rejection sampler FB ONCE on child_S (success probability c_S * N(child_S), with c_S the CPROB
  per-completion probability, computable);
- AND flip an independent coin of probability t_S := L / (c_S * U(v)), which must be <= 1.
So P(move to S) = (1/L) * c_S N(child_S) * L / (c_S U(v)) = N(child_S) / U(v) = U(child_S) / U(v).
U(v) := (1 + 1/8) * L * max_S 1/c_S is computable and >= sum_S N(child_S) (since N <= 1/c).
On reaching a terminal node, FB is repeated until success, which outputs a uniform completion.
Nodes above use U := max(count * K, sum of children's U) with exact child sampling, as in handoff_toy.
Output must be exactly uniform (Monte Carlo through the harness report)."""
import sys, random
from functools import lru_cache
from fractions import Fraction
import numpy as np
sys.path.insert(0, ".")
from experiments.sar_sampler import count, children
from experiments.handoff_toy import fb_model, fb_run

HM = 4


def c_fb(y):
    """CPROB per-completion probability of one FB run on y (1 for the empty sequence)."""
    if sum(y) == 0:
        return Fraction(1)
    return fb_model(y)["c"]


@lru_cache(maxsize=None)
def U(y):
    m = len(y)
    if m <= HM:                       # terminal: U = N (used only to define the higher U's and in the analysis)
        return Fraction(count(y))
    kids = [c for _, c in children(y) if min(c, default=0) >= 0]
    if m == HM + 1:                   # coin-realised step: computable U(v) without any N(child)
        return Fraction(9, 8) * len(kids) * max(1 / c_fb(c) for c in kids)
    return max(Fraction(count(y)) * (1 + Fraction(m, 5)), sum(U(c) for c in kids))


def fb_until_success(y, rng):
    while True:
        e = fb_run(y, rng)
        if e is not None:
            return e


def coin_step(y, rng):
    """One SAR step at a node whose children are terminal; returns (S, child) or None (rejection)."""
    opts = [(S, c) for S, c in children(y) if min(c, default=0) >= 0]; L = len(opts)
    S, c = opts[rng.randrange(L)]
    if fb_run(c, rng) is None:                          # one FB run: heads w.p. c_S * N(child_S)
        return None
    t = Fraction(L) / (c_fb(c) * U(y))
    assert t <= 1
    if Fraction(rng.random()) >= t:
        return None
    return S, c


def sample(d0, rng):
    n = len(d0); A = np.zeros((n, n), dtype=np.int64); y = tuple(d0); off = 0
    while len(y) > HM:
        if len(y) == HM + 1:
            nxt = coin_step(y, rng)
        else:
            opts = [(S, c) for S, c in children(y) if U(c) > 0]
            r = Fraction(rng.random()) * U(y); acc = Fraction(0); nxt = None
            for S, c in opts:
                acc += U(c)
                if r < acc:
                    nxt = (S, c); break
        if nxt is None:
            return None
        S, c = nxt
        for j in S:
            A[off, off + 1 + j] = A[off + 1 + j, off] = 1
        y = c; off += 1
    for a, b in fb_until_success(y, rng):
        A[off + a, off + b] = A[off + b, off + a] = 1
    return A


def superadditive_at(y):
    """Check sum of children's U <= U(y) (exact rationals)."""
    return sum(U(c) for _, c in children(y) if min(c, default=0) >= 0) <= U(y)


if __name__ == "__main__":
    from regsamp.enumerate import realizations
    from regsamp.uniformity import full_report
    rng = random.Random(31)
    for d0, K in [((3,) * 6, 3500), ((2,) * 7, 4000)]:
        states = realizations(d0); out = []; tries = 0
        while len(out) < K:
            A = sample(d0, rng); tries += 1
            if A is not None:
                out.append(A)
        rep = full_report(np.array(out), states, len(d0))
        print(f"d={d0}: {len(states)} graphs; coin level m = {HM + 1}; acceptance {K/tries:.4f}; "
              + "; ".join(f"{r.name}: p={r.pvalue:.3f}" for r in rep))
