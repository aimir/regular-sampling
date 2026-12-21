"""§70: constants with m = 5 and the spectral Corr bound (Lemma CORR-spec):
 per-level NC* correlation + k^3 cost (2 + 2mu/l) * 232 d^2 (l + qbar(l)) / (n^2 d^4),
 with qbar(l) = 4 l^2 / n  (CONDITIONAL on Lemma QV: visit-mean of q at level l is <= 4 l^2/n + l)."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.pcc_constants import total_loss
from experiments.pcc_constants_m5 import init_fail

def total_loss_v3(n, d, m=5):
    t = total_loss(n, d, m=m)
    mu = (d - 1) ** 2 / 4; L = mu + 10 * np.sqrt(mu)
    S0, Sinv, S1 = L, np.log(L) + 0.5772, L * (L + 1) / 2
    S2 = L * (L + 1) * (2 * L + 1) / 6
    # sum_l (2 + 2mu/l) * 232 (l + 4 l^2/n) / (n^2 d^2), times 2 visits
    t["NC* (corr+k^3)"] = 2 * 232 / (n * n * d * d) * (2 * (S1 + 4 * S2 / n) + 2 * mu * (S0 + 4 * S1 / n))
    return t

if __name__ == "__main__":
    for a in (0.62, 0.64, 0.65, 0.66):
        row = []
        for n in (1e8, 1e10, 1e12, 1e14):
            d = n ** a; t = total_loss_v3(n, d); T = sum(t.values())
            top = sorted(t, key=t.get, reverse=True)[:2]
            row.append(f"n=1e{int(np.log10(n))}: loss {T:.3g} [{top[0]} {t[top[0]]:.2g}, {top[1]} {t[top[1]]:.2g}]")
        print(f"d = n^{a}: " + " | ".join(row))
