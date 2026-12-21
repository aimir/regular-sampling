"""Lemma CUM ingredients (§86), Monte Carlo sanity check of the explicit second-moment bounds:
  Var R_3 <= gamma^2 4^3 * 9 * 3!! * s^4 * Sigma_rho,   |E R_4| <= (m^2/2) gamma 2^4 3 s^4,
with gamma = 1.847 (Cauchy bound on c_l, times lambda), s^2 = max Var Z_e, Sigma_rho = sum_{e,f} |Cov(Z_e, Z_f)|.
Here the exact c_3, c_4 are used for R_3, R_4 and compared with the bounds."""
import numpy as np

def c3(l): return -(1/6) * (1 - 2*l) * l * (1 - l)          # times i
def c4(l): return (1/24) * (1 - 6*l*(1 - l)) * l * (1 - l)

if __name__ == "__main__":
    rng = np.random.default_rng(11)
    for m in (30, 60):
        b = rng.uniform(-0.5, 0.5, m) + 0.3
        x = b[:, None] + b[None, :]; lam = 1/(1+np.exp(-x)); w = lam*(1-lam); np.fill_diagonal(w, 0)
        Q = np.diag(w.sum(1)) + w; S = np.linalg.inv(Q)
        iu = np.triu_indices(m, 1); E = np.zeros((len(iu[0]), m)); E[np.arange(len(iu[0])), iu[0]] = 1; E[np.arange(len(iu[0])), iu[1]] = 1
        CZ = E @ S @ E.T; s2 = np.diag(CZ).max(); Srho = np.abs(CZ).sum()
        L = lam[iu]; g = 1.847
        Y = rng.multivariate_normal(np.zeros(m), S, size=20000); Z = Y @ E.T
        R3 = (Z**3 * c3(L)).sum(1); R4 = (Z**4 * c4(L)).sum(1)
        bV3 = g**2 * 4**3 * 9 * 3 * s2**2 * Srho; bE4 = (len(L)) * g * 16 * 3 * s2**2
        print(f"m={m}: Var R3 = {R3.var():.4f} <= {bV3:.2f};  |E R4| = {abs(R4.mean()):.4f} <= {bE4:.2f};  m*s^2 = {m*s2:.2f}, Sigma_rho/m^2 = {Srho/m**2:.2f}")
