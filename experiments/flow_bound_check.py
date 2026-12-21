"""Lemma FB (notes/exact_sampling.md §21): for a fixed switching family, every exact scheme built
from it (any f-, b-, t-rejections, any weighted acceptance) has success probability at most
|Omega_0| * min_{y in Omega_0} V_max(y), where V_max are the expected visits of the rejection-free walk
(uniform random switching, w = 1/f(x)).  Checked against the WA sampler of weighted_acceptance_real."""
import sys
from collections import defaultdict
sys.path.insert(0, ".")
from regsamp.reg_framework import Space, d_switchings
from experiments.weighted_acceptance_real import run as wa_run

def vmax(n, d):
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    states = [k for k in range(len(S.P)) if st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0]
    m0 = 1.0 / len(S.P)
    moves = {k: [t for t, cl in d_switchings(S, k) if cl == "A"] for k in states if st[k][2] > 0}
    into = defaultdict(list)
    for k, mv in moves.items():
        for t in mv:
            into[t].append((k, 1.0 / len(mv)))
    V = {}
    for j in range(max(st[k][2] for k in states), -1, -1):
        for y in (k for k in states if st[k][2] == j):
            V[y] = m0 + sum(V[x] * w for x, w in into[y])
    simple = [k for k in states if S.is_simple(k)]
    vals = [V[k] for k in simple]
    return len(simple) * min(vals), min(vals) / (sum(vals) / len(vals)), sum(vals)

if __name__ == "__main__":
    for n, d in [(6, 2), (7, 2)]:
        bound, ratio, reach = vmax(n, d)
        succ = wa_run(n, d)[-1]
        assert succ <= bound + 1e-12
        print(f"n={n} d={d}: WA success {succ:.4f} <= flow bound {bound:.4f} "
              f"(rejection-free walk: P(reach simple) = {reach:.4f}, min/mean of its output law = {ratio:.3f})")
