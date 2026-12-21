"""Sign check for Lemma CT (notes/exact_sampling.md §30): from the equal-weight solution of §29,
c_l = gamma_l / |S_{l+1}|, so c_{l+1}/c_l = (gamma_{l+1}/gamma_l) * (l+2)/mu.  The construction-type
rate w_{{e}}(s) = c_s - c_{s-1} must be >= 0 for all bulk s; report where it is negative."""
import sys
import numpy as np
sys.path.insert(0, ".")
import experiments.equal_weight_updown as ew
from scipy.sparse import diags
from scipy.sparse.linalg import spsolve
from scipy.stats import poisson

def gammas(n, d, width=10):
    mu = (d - 1) ** 2 / 4
    H = int(mu + width * np.sqrt(mu) + 5)
    pj = lambda s: max(8 * (s - 1) / (n * d), 0.0)
    pl, pu = 4 * d / n, 6 * (d / n) ** 2
    pm = lambda s: 1 - pj(s) - pl - pu
    m = poisson.pmf(np.arange(H + 3), mu); m[H + 1:] = 0
    T = np.cumsum(m[::-1])[::-1]
    main = np.array([pm(s) + mu / (s + 1) * pj(s + 1) for s in range(1, H + 1)])
    sub = np.array([mu / s * pj(s) for s in range(2, H + 1)])
    sup = np.array([-(s * (s + 1) / mu ** 2) * pu for s in range(1, H)])
    g = spsolve(diags([sub, main, sup], [-1, 0, 1], format="csc"), T[1:H + 1])
    return g, mu, m

if __name__ == "__main__":
    for n, d in [(10000, 100), (10000, 500)]:
        g, mu, m = gammas(n, d)
        ratio = np.array([g[l + 1] / g[l] * (l + 2) / mu for l in range(len(g) - 1)])   # c_{l+1}/c_l
        bulk = [l for l in range(len(ratio)) if m[l] > 1e-6 * m.max()]
        neg_e = [l for l in bulk if ratio[l] < 1]          # c_{l+1} < c_l  => w_{e}(l+1) < 0
        neg_p = [l for l in bulk if ratio[l] > 1]          # c_{l+1} > c_l  => w_{p}(l+2) < 0
        print(f"n={n} d={d} (mu={mu:.0f}): bulk levels {min(bulk)}..{max(bulk)}; "
              f"w_e < 0 on {len(neg_e)} of {len(bulk)} bulk levels, w_p < 0 on {len(neg_p)} -> "
              f"every bulk level has a negative construction rate: {len(neg_e) + len(neg_p) == len(bulk)}")
