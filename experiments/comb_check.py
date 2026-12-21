"""Check of Lemma COMB (notes/exact_sampling.md §50) on the exact completed-family phase (d = 2).
Strata = number of doubles j (strictly decreasing at d = 2: main -1, jump -2).  Weighted acceptance with
L_s = min W, UB_s = max f, rate rho = 0.95 (the 5% is rejection, counted in phi_s).
Computes eps_s = 1 - L_s / mean W, phi_s = 1 - rho * mean f / UB, the exact success probability, and the
bound P(A) * (1 - eps)^{T_max} with eps = sup(eps_s + phi_s), T_max = max j (each move lowers j by >= 1)."""
import sys
from collections import defaultdict
import numpy as np
sys.path.insert(0, ".")
from regsamp.reg_framework import Space
from experiments.complete_family_exact import completed_switchings

def run(n, d=2, rho=0.95):
    S = Space(n, d)
    st = [S.stats(k) for k in range(len(S.P))]
    states = [k for k in range(len(S.P)) if st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0]
    ok = set(states)
    lev = {k: st[k][2] for k in states}
    raw = {k: [t for t, _ in completed_switchings(S, k, ok)] for k in states if lev[k] > 0}
    UB = defaultdict(int)
    for k, mv in raw.items():
        UB[lev[k]] = max(UB[lev[k]], len(mv))
    into = defaultdict(list)
    for k, mv in raw.items():
        for t in mv:
            into[t].append(k)
    J = max(lev.values()); m = 1.0 / len(S.P)
    h = {}; eps = {}; phi = {}
    for j in range(J, -1, -1):
        ys = [k for k in states if lev[k] == j]
        if not ys:
            h[j] = m
            continue
        W = np.array([sum(h[lev[x]] * rho / UB[lev[x]] for x in into[y]) for y in ys])
        if j < J and W.max() > 0:
            L = W.min(); eps[j] = 1 - L / W.mean()
        else:
            L = 0.0
        h[j] = m + L
        if j > 0:
            f = np.array([len(raw[k]) for k in ys])
            phi[j] = 1 - rho * f.mean() / UB[j]
    simple = [k for k in states if S.is_simple(k)]
    success = len(simple) * h[0]
    PA = len(states) / len(S.P)
    e = max(eps.get(j, 0) + phi.get(j, 0) for j in range(1, J + 1))
    bound = PA * (1 - e) ** J
    return success, bound, e, J

if __name__ == "__main__":
    for n in (6, 7):
        succ, bound, e, J = run(n)
        assert succ >= bound - 1e-12
        print(f"n={n} d=2: exact success {succ:.4f} >= COMB bound {bound:.4f} "
              f"(sup eps+phi = {e:.3f}, T_max = {J})")
