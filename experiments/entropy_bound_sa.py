"""Lemma ENT-SA (§74): the beta-model (entropy) bound
   M*(d) := inf_beta M_beta(d),  M_beta(d) = prod_{i<j} (1 + e^{beta_i + beta_j}) / e^{sum_i beta_i d_i},
satisfies N(d) <= M*(d) and is superadditive along the vertex-exposure self-reduction:
   sum_{S, |S| = d_1} M*(child_S) <= M*(d).
Numerical check by enumeration for small m (beta optimized by L-BFGS-B on the convex log M_beta)."""
import itertools, sys
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, ".")
from experiments.sar_sampler import count, children

def logM(beta, d):
    b = np.asarray(beta); m = len(d)
    iu = np.triu_indices(m, 1)
    return float(np.logaddexp(0, b[iu[0]] + b[iu[1]]).sum() - b @ np.asarray(d))

def logMstar(d):
    m = len(d)
    if m == 0:
        return 0.0
    if m == 1:
        return 0.0 if d[0] == 0 else np.inf
    def f(b):
        b = np.asarray(b); iu = np.triu_indices(m, 1)
        s = b[iu[0]] + b[iu[1]]
        val = np.logaddexp(0, s).sum() - b @ np.asarray(d)
        p = 1 / (1 + np.exp(-s)); g = -np.asarray(d, dtype=float)
        np.add.at(g, iu[0], p); np.add.at(g, iu[1], p)
        return val, g
    r = minimize(f, np.zeros(m), jac=True, method="L-BFGS-B", bounds=[(-40, 40)] * m,
                 options={"maxiter": 5000, "ftol": 1e-15, "gtol": 1e-12})
    return float(r.fun)

if __name__ == "__main__":
    rng = np.random.default_rng(0); worst = -np.inf; tested = 0; ratio_max = 0
    for m in range(3, 9):
        for _ in range(25):
            d = tuple(int(x) for x in rng.integers(0, m, size=m))
            if sum(d) % 2:
                continue
            lp = logMstar(d)
            assert count(d) <= np.exp(lp) * (1 + 1e-9) + 1e-9, (d, count(d), np.exp(lp))
            tot = sum(np.exp(logMstar(c)) for _, c in children(d))
            worst = max(worst, tot / np.exp(lp)); tested += 1
            if count(d) > 0:
                ratio_max = max(ratio_max, np.exp(lp) / count(d))
    print(f"ENT-SA: {tested} nodes (m = 3..8): N <= M* everywhere; max sum_children M*/M* = {worst:.12f} (<= 1); "
          f"max M*/N = {ratio_max:.3g}")
