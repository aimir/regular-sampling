"""Lemma TAME (§88) check: degree sequences with a near-regular bulk (|d_j - dbar| <= eta0*m) and at most
delta*m outliers, all degrees in [eps*m, (1-eps)*m]. Compare the fitted spread with the lemma's bound
spread(beta_hat) + 2T, T = 1 (beta_hat is the explicit approximate solution of the proof)."""
import sys
import numpy as np
from math import log
sys.path.insert(0, ".")
from experiments.beta_martingale import beta_star

logit = lambda p: log(p / (1 - p))

if __name__ == "__main__":
    rng = np.random.default_rng(13); worst = 0
    for m in (40, 80):
        for lam in (0.5, 0.3):
            for _ in range(4):
                eps, eta0, delta = 0.1, 0.02, 0.05
                k = int(delta * m)
                bulk = np.round(lam * (m - 1) + rng.uniform(-eta0 * m, eta0 * m, m - k)).astype(int)
                outl = rng.integers(int(eps * m) + 1, int((1 - eps) * m), k)
                d = list(bulk) + list(outl)
                if sum(d) % 2: d[0] += 1
                b = beta_star(tuple(d))
                dB = bulk.mean(); bb = 0.5 * logit(dB / (m - 1))
                bo = [logit(x / (m - k)) - bb for x in outl]
                bhat_spread = max(bo + [bb]) - min(bo + [bb])
                worst = max(worst, (b.max() - b.min()) / (bhat_spread + 2))
    print(f"TAME: max fitted spread / (spread(beta_hat) + 2T) = {worst:.3f} (<= 1)")
