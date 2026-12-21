"""§69: PC-c with multiplicity cap m = 5 (target range d <= n^{2/3 - delta}). Evaluates the same explicit
level-sum bounds as pcc_constants.py with m = 5, together with the initial-set failure probability
  P(not A) <= d^3/(48 n^2)    [triple loops at a vertex]
            + d^6/(1440 n^4)  [6-fold edges]
            + 6 d/n           [Markov for Lambda_0 > nd/24]."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.pcc_constants import total_loss

def init_fail(n, d):
    return d ** 3 / (48 * n ** 2) + d ** 6 / (1440 * n ** 4) + 6 * d / n

if __name__ == "__main__":
    for a in (0.60, 0.62, 0.64, 0.65, 0.66):
        row = []
        for n in (1e6, 1e8, 1e10, 1e12):
            d = n ** a
            t = total_loss(n, d, m=5)
            T = sum(t.values()); pf = init_fail(n, d)
            succ = max(0.0, 1 - pf) * np.exp(-T)
            row.append(f"n=1e{int(np.log10(n))}: loss {T:.3g}, P(not A) <= {pf:.2g}, success >= {succ:.2g} "
                       f"[{max(t, key=t.get)}]")
        print(f"d = n^{a}: " + " | ".join(row))
