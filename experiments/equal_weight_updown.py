"""Equal weights with lateral and up moves (notes/exact_sampling.md §29).

Per-state forward move-type probabilities from level s (first-order, completed family):
  jump  p_j = 8(s-1)/(nd),  lateral p_l = 4d/n,  up p_u = 6 (d/n)^2,  main p_m = 1 - p_j - p_l - p_u.
Aggregate anchor totals (proportional): A_s = |S_s| p_m(s) (main, s->s-1), J_s = |S_s| p_j(s) (s->s-2),
U_s = |S_s| p_u(s) (s->s+1), |S_s| ~ mu^s/s!.  Common per-anchor weight c_l at target level l.
Lateral flows cancel; net crossings of the cut (s | s-1) equal T_s = sum_{t>=s} m_t:
   c_{s-1}(A_s + J_{s+1}) + c_{s-2} J_s - c_s U_{s-1} = T_s,  s = 1..H.
Solve (banded) in variables gamma_l = c_l |S_{l+1}|; check gamma >= 0 and the cut residual.
(Level conservation follows by differencing consecutive cut equations.)"""
import numpy as np
from scipy.sparse import diags
from scipy.sparse.linalg import spsolve
from scipy.stats import poisson
from scipy.special import gammaln

def solve(n, d, width=10):
    """Variables gamma_l = c_l |S_{l+1}| (avoids underflow); |S_{s+1}|/|S_s| = mu/(s+1)."""
    mu = (d - 1) ** 2 / 4
    H = int(mu + width * np.sqrt(mu) + 5)
    pj = lambda s: max(8 * (s - 1) / (n * d), 0.0)
    pl, pu = 4 * d / n, 6 * (d / n) ** 2
    pm = lambda s: 1 - pj(s) - pl - pu
    m = poisson.pmf(np.arange(H + 3), mu); m[H + 1:] = 0
    T = np.cumsum(m[::-1])[::-1]
    # equation s (1..H), unknown index k = l:
    #   gamma_{s-1}[pm(s) + (mu/(s+1)) pj(s+1)] + gamma_{s-2}(mu/s) pj(s) - gamma_s (s(s+1)/mu^2) pu = T_s
    main = np.array([pm(s) + mu / (s + 1) * pj(s + 1) for s in range(1, H + 1)])
    sub = np.array([mu / s * pj(s) for s in range(2, H + 1)])
    sup = np.array([-(s * (s + 1) / mu ** 2) * pu for s in range(1, H)])
    M = diags([sub, main, sup], [-1, 0, 1], format="csc")
    g = spsolve(M, T[1:H + 1])
    gg = np.concatenate([g, [0, 0, 0]])
    res = M @ g - T[1:H + 1]
    worst = np.abs(res).max() / T[1]
    M0 = m[0] + gg[0] * (pm(1) + mu / 2 * pj(2))
    return g.min(), worst, M0, m[:H + 1].sum(), H

if __name__ == "__main__":
    for n, d in [(10000, 100), (10000, 500), (10000, 1000), (10000, 1500), (40000, 3000)]:
        cmin, worst, M0, tot, H = solve(n, d)
        print(f"n={n} d={d}: {H} levels; min c = {cmin:.3e} (nonneg: {cmin >= 0}); "
              f"max rel cut-equation residual = {worst:.1e}; mass to level 0 = {M0:.9f} of {tot:.9f}")
