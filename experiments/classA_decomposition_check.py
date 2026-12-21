"""Check of Lemma IR-2 (notes/exact_sampling.md §20): for the AGW/GW class-A inverse count
b(G) = #{(P1, P2) ordered simple 2-paths, 6 distinct vertices, uu', vv', ww' non-adjacent},
b = F^2 - S1 + R with S1 = sum_x N_T(x)^2 + 2 sum_{u~u'} pi(u)pi(u') + sum_{v~v'} mu(v)mu(v'),
0 <= R <= S2 (pairs of bad events).  Also reports the sizes of S1/F^2 and R/F^2."""
import random, sys
import numpy as np
sys.path.insert(0, ".")
from experiments.stage0_q_check import random_multigraph

def analyse(n, d, rng):
    E = random_multigraph(n, d, rng)
    A = np.zeros((n, n), dtype=np.int64); As = np.zeros((n, n), dtype=np.int64)
    for e, m in E.items():
        a, b = tuple(e)
        A[a, b] = A[b, a] = 1
        if m == 1:
            As[a, b] = As[b, a] = 1
    T = [(u, v, w) for v in range(n) for u in np.flatnonzero(As[v]) for w in np.flatnonzero(As[v]) if u != w]
    T = np.array(T)
    F = len(T)
    NT = np.bincount(T.ravel(), minlength=n)
    pi = np.bincount(T[:, 0], minlength=n)
    mu = np.bincount(T[:, 1], minlength=n)
    S1 = int((NT ** 2).sum() + 2 * (pi @ A @ pi) + mu @ A @ mu)
    b = 0; R = 0; S2 = 0
    for (u, v, w) in T:
        U, V, W = T[:, 0], T[:, 1], T[:, 2]
        ev = [(U == x) | (V == x) | (W == x) for x in (u, v, w)]
        ev += [A[u, U] == 1, A[v, V] == 1, A[w, W] == 1]
        cnt = np.sum(ev, axis=0)
        b += int(np.sum(cnt == 0))
        R += int(np.sum(cnt) - np.sum(cnt > 0))
        S2 += int(np.sum(cnt * (cnt - 1) // 2))
    assert b == F * F - S1 + R and 0 <= R <= S2
    return F, S1, R, S2

if __name__ == "__main__":
    rng = random.Random(4)
    for n, d in [(24, 5), (30, 6), (40, 8), (60, 10)]:
        for _ in range(3):
            F, S1, R, S2 = analyse(n, d, rng)
        print(f"n={n} d={d}: identity b = F^2 - S1 + R exact, 0 <= R <= S2 (3 graphs); last: "
              f"S1/F^2 = {S1/F**2:.3f} (heuristic 3d/n + 9/n = {3*d/n+9/n:.3f}), "
              f"R/F^2 = {R/F**2:.3f} (heuristic (S1/F^2)^2/2 = {(S1/F**2)**2/2:.3f})")
