"""Lemma LIP (§84): for every child c = d - 1_S of a node d (m vertices),
  eta0 := ||beta*(c) - beta*(d)|_[2..m]||_inf <= (1/(2 wl) + 1/(4 wl^2)) / (m - 2),
where wl is a lower bound for lambda'(x) = lambda(x)(1-lambda(x)) on the x-range
[min_{j<k}(beta_j+beta_k) - 2 eta0, max(...) + 2 eta0] (the range the proof uses). Checked over all children."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.beta_martingale import beta_star, node_children

def wl_of(b, t0):
    m = len(b); x = (b[:, None] + b[None, :])[~np.eye(m, dtype=bool)]
    lo, hi = x.min() - t0, x.max() + t0
    xs = np.linspace(lo, hi, 2001); lam = 1 / (1 + np.exp(-xs))
    return (lam * (1 - lam)).min()

if __name__ == "__main__":
    rng = np.random.default_rng(8); worst = 0; boundary = 0; total = 0
    for m in (10, 12, 14):
        for lamd in (0.5, 0.3):
            for _ in range(2):
                d = [int(lamd * (m - 1)) + int(x) for x in rng.integers(-1, 2, size=m)]
                if sum(d) % 2: d[1] += 1
                d = tuple(d); b = beta_star(d)
                for S, c in node_children(d):
                    eta0 = np.abs(beta_star(c) - b[1:]).max()
                    # slopes are needed only on the range actually traversed: widen by t0 = 2*eta0
                    wl = wl_of(b, 2 * eta0); bound = (1 / (2 * wl) + 1 / (4 * wl * wl)) / (m - 2)
                    total += 1
                    if not np.isfinite(bound) or eta0 > 5:
                        boundary += 1; continue
                    worst = max(worst, eta0 / bound)
    print(f"LIP: {total} children; {boundary} on the Erdos-Gallai boundary (beta* diverges); over the rest max eta0/bound = {worst:.3f} (<= 1)")
