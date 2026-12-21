"""§92 check: ||eta||_1 = O(1) and lambda*m*||eta||_inf = O(1) uniformly in lambda (random children,
including adversarial S = lowest-beta vertices)."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.beta_martingale import beta_star

if __name__ == "__main__":
    rng = np.random.default_rng(14)
    for lam in (0.5, 0.2, 0.08):
        for m in (60, 120):
            d = [max(1, int(lam * (m - 1)) + int(x)) for x in rng.integers(-1, 2, size=m)]
            if sum(d) % 2: d[1] += 1
            d = tuple(d); b = beta_star(d); rest = np.array(d[1:]); k = d[0]
            l1s, linf = [], []
            choices = [rng.choice(m - 1, k, replace=False) for _ in range(15)] + [np.argsort(b[1:])[:k], np.argsort(-b[1:])[:k]]
            for S in choices:
                c = rest.copy(); c[S] -= 1
                eta = beta_star(tuple(c)) - b[1:]
                l1s.append(np.abs(eta).sum()); linf.append(np.abs(eta).max() * lam * m)
            print(f"lam={lam} m={m}: max ||eta||_1 = {max(l1s):.3f}, max lam*m*||eta||_inf = {max(linf):.3f}")
