"""Lemma DETR (§83): with Q_w(x) the weighted signless Laplacian of K_|x| with weights
w_jk = lam_jk(1 - lam_jk) at beta*(x), for every child c = d - 1_S:
  |Q_w(d)| / |Q_w(c)| <= V_1 * exp(V_1 / ((m-3) w_min(d))) * exp(2 eta0 (m-1)),
where V_1 = sum_k w_1k(d), eta0 = max_j |beta*(c)_j - beta*(d)_j| (j >= 2). Also records m * eta0
(Lemma LIP predicts eta0 = O(1/m))."""
import itertools, sys
import numpy as np
sys.path.insert(0, ".")
from experiments.beta_martingale import beta_star, node_children

def Qw(beta):
    m = len(beta); x = beta[:, None] + beta[None, :]
    lam = 1 / (1 + np.exp(-x)); w = lam * (1 - lam); np.fill_diagonal(w, 0)
    return np.diag(w.sum(1)) + w, w

if __name__ == "__main__":
    rng = np.random.default_rng(6); worst = 0; worst_eta = 0; etas = {}
    for m in (8, 10, 12):
        for _ in range(3):
            d = [int(0.5 * (m - 1)) + int(x) for x in rng.integers(-1, 2, size=m)]
            if sum(d) % 2: d[1] += 1
            d = tuple(d); b = beta_star(d); Q, w = Qw(b)
            V1 = w[0].sum(); wmin = w[~np.eye(m, dtype=bool)].min()
            ld = np.linalg.slogdet(Q)[1]
            for S, c in node_children(d):
                bc = beta_star(c); Qc, _ = Qw(bc)
                eta0 = np.abs(bc - b[1:]).max()
                lhs = ld - np.linalg.slogdet(Qc)[1]
                rhs = np.log(V1) + V1 / ((m - 3) * wmin) + 2 * eta0 * (m - 1)
                worst = max(worst, lhs - rhs); worst_eta = max(worst_eta, m * eta0)
                etas.setdefault(m, []).append(m * eta0)
    for m, v in etas.items():
        v = np.array(v); print(f"m={m}: m*eta0 median {np.median(v):.2f}, 99% {np.quantile(v, .99):.2f}, max {v.max():.1f}, children with eta0 > 1: {(v > m).sum()}/{len(v)}")
    print(f"DETR: max over all children of (log LHS - log RHS) = {worst:.3f} (<= 0); max m*eta0 = {worst_eta:.3f}")
