"""Equal-weight flows in the level model (notes/exact_sampling.md §28).

Levels s = 0..H (number of doubles).  Mass M_s = m_s + x_{s+1} + y_{s+2} arrives at level s and leaves
by main moves x_s (to s-1) and jump moves y_s (to s-2); no rejection (z = 0).  Equal anchor weights at
target level l require y_{l+2} = kappa x_{l+1}, kappa = phi/(1-phi), phi ~ 2d/n the jump-anchor fraction.
Then M_s = m_s + (1+kappa) x_{s+1} and x_s = M_s - kappa x_{s-1}, i.e. the tridiagonal system
    x_s + kappa x_{s-1} - (1+kappa) x_{s+1} = m_s   (s = 1..H),  x_0 = x_{H+1} = 0.
Lemma EW-flow: its solution is nonnegative (proved in §28); here it is solved and checked numerically,
and all mass reaches level 0 (zero loss)."""
import numpy as np
from scipy.linalg import solve_banded
from scipy.stats import poisson

def solve(n, d, width=12):
    mu = (d - 1) ** 2 / 4
    H = int(mu + width * np.sqrt(mu) + 5)
    m = poisson.pmf(np.arange(H + 2), mu)
    kap = (2 * d / n) / (1 - 2 * d / n)
    # unknowns x_1..x_H ; row s: kap*x_{s-1} + x_s - (1+kap) x_{s+1} = m_s
    ab = np.zeros((3, H))
    ab[0, 1:] = -(1 + kap)        # superdiagonal (x_{s+1})
    ab[1, :] = 1.0                # diagonal
    ab[2, :-1] = kap              # subdiagonal (x_{s-1})
    x = solve_banded((1, 1), ab, m[1:H + 1])
    xs = np.concatenate([[0.0], x, [0.0]])               # x_0..x_{H+1}
    y = kap * xs[:-1]                                   # y_s = kap x_{s-1}, s = 1..H+1 (y_1 = 0)
    M0 = m[0] + xs[1] + (y[1] if H >= 1 else 0)          # y_2 = kap x_1
    return xs, M0, m[:H + 1].sum(), H

if __name__ == "__main__":
    for n, d in [(10000, 50), (10000, 100), (10000, 400), (10000, 1000), (10000, 2500), (40000, 3000)]:
        xs, M0, tot, H = solve(n, d)
        print(f"n={n} d={d}: {H} levels; min x_s = {xs[1:-1].min():.3e} (>= 0: {xs[1:-1].min() >= -1e-15}); "
              f"mass reaching level 0 = {M0:.12f} of {tot:.12f}")
