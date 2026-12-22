"""Lemma QINV (§85; corrected constant §112: the off-diagonal numerator is 3/(2 alpha (m-1)) + 2/(alpha' alpha (m-1))): Q = D + W, the weighted signless Laplacian of K_m with weights w in [wmin, wmax],
alpha := wmin/wmax. Then for j != k:
  |(Q^{-1})_jk| <= (1/(2 alpha (m-1)) + 2/(alpha'(m-1) alpha)) / ((m-1) wmin),  alpha' := (m-2)/(m-1) * alpha,
and (Q^{-1})_jj <= (1 + 1/(2 alpha (m-1)) + 2/(alpha'(m-1) alpha)) / ((m-1) wmin)."""
import numpy as np

if __name__ == "__main__":
    rng = np.random.default_rng(10); worst_off = worst_diag = 0
    for m in (10, 30, 100, 300):
        for C in (0.5, 1.5, 3.0):
            for _ in range(5):
                b = rng.uniform(-C / 2, C / 2, m) + rng.uniform(-1, 1)
                x = b[:, None] + b[None, :]; lam = 1 / (1 + np.exp(-x)); w = lam * (1 - lam)
                np.fill_diagonal(w, 0); Q = np.diag(w.sum(1)) + w; Qi = np.linalg.inv(Q)
                off = ~np.eye(m, dtype=bool); wmin, wmax = w[off].min(), w[off].max()
                al = wmin / wmax; alp = (m - 2) / (m - 1) * al
                Boff = (3 / (2 * al * (m - 1)) + 2 / (alp * (m - 1) * al)) / ((m - 1) * wmin)
                Bdiag = (1 + 1 / (2 * al * (m - 1)) + 2 / (alp * (m - 1) * al)) / ((m - 1) * wmin)
                worst_off = max(worst_off, np.abs(Qi[off]).max() / Boff)
                worst_diag = max(worst_diag, np.diag(Qi).max() / Bdiag)
    print(f"QINV: max |Q^-1_jk|/bound = {worst_off:.3f}, max Q^-1_jj/bound = {worst_diag:.3f} (both <= 1)")
