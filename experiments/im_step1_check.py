"""Numerical sanity checks for notes/im_explicit.md, step 1 (explicit versions of [IM] `boring`, `ckbound`,
`lambdarange`, and the matrix bounds for hosts K_m minus at most two edges).  These check the inequalities proved in
the notes on grids / random instances; they are not proofs."""
import math
import cmath
import random
import numpy as np


def boring_check():
    worst_a = worst_b = -1.0
    for lam in np.linspace(1e-4, 1 - 1e-4, 400):
        L = lam * (1 - lam)
        for x in np.linspace(-3 * math.pi, 3 * math.pi, 1201):
            v = abs(1 + lam * (cmath.exp(1j * x) - 1))
            xm = abs((x + math.pi) % (2 * math.pi) - math.pi)          # |x|_{2pi}
            worst_a = max(worst_a, v / math.exp(-2 * L * xm ** 2 / math.pi ** 2))
            worst_b = max(worst_b, v / math.exp(-L * x * x / 2 + L * x ** 4 / 24))
    return worst_a, worst_b


def ckbound_check(lmax=40):
    """|c_l(lam)| <= 8 lam (1 - lam) for l >= 2 (Taylor coefficients of log(1 + lam(e^{iz} - 1)))."""
    worst = 0.0
    for lam in np.linspace(1e-3, 1 - 1e-3, 199):
        # Taylor coefficients via FFT on a circle of radius r < radius of convergence
        r, N = 0.9, 4096
        z = r * np.exp(2j * np.pi * np.arange(N) / N)
        f = np.log(1 + lam * (np.exp(1j * z) - 1))
        coef = np.fft.fft(f) / N / r ** np.arange(N)
        for l in range(2, lmax):
            worst = max(worst, abs(coef[l]) / (8 * lam * (1 - lam)))
    # concavity proof check: f(lam) = 8 lam (1-lam) + ln(1 - (e-1) lam) >= 0 on [0, 1/2]
    g = min(8 * l * (1 - l) + math.log(1 - (math.e - 1) * l) for l in np.linspace(0, 0.5, 10001))
    return worst, g


def matrix_check(trials=200, seed=1):
    """For K_m minus <= 2 edges and C-tame beta: Atilde := Q_w / (Lambda m) has diagonal in
    [e^{-6C}(m-3)/m, e^{6C}(m-1)/m], off-diagonal <= e^{6C}/m, and mu_min >= e^{-6C}(m-6)/m."""
    rng = random.Random(seed)
    worst = 0.0
    for _ in range(trials):
        m = rng.randint(8, 60)
        C = rng.uniform(0.2, 2.0)
        lam0 = rng.uniform(0.02, 0.5)
        b0 = 0.5 * math.log(lam0 / (1 - lam0))
        beta = np.array([b0 + rng.uniform(-C / 2, C / 2) for _ in range(m)])
        x = beta[:, None] + beta[None, :]
        p = 1 / (1 + np.exp(-x)); np.fill_diagonal(p, 0)
        A = np.ones((m, m)) - np.eye(m)
        for _ in range(rng.randint(0, 2)):
            a, b = rng.sample(range(m), 2); A[a, b] = A[b, a] = 0
        w = p * (1 - p) * A
        lam = (p * A).sum() / A.sum()
        Lam = lam * (1 - lam)
        Qw = np.diag(w.sum(1)) + w
        At = Qw / (Lam * m)
        ok_diag = (np.diag(At).min() >= math.exp(-6 * C) * (m - 3) / m - 1e-12 and
                   np.diag(At).max() <= math.exp(6 * C) * (m - 1) / m + 1e-12)
        ok_off = (At - np.diag(np.diag(At))).max() <= math.exp(6 * C) / m + 1e-12
        mu = np.linalg.eigvalsh(At).min()
        ok_mu = mu >= math.exp(-6 * C) * (m - 6) / m - 1e-12
        assert ok_diag and ok_off and ok_mu, (m, C)
        worst = max(worst, math.exp(-6 * C) * (m - 6) / m / mu)
    return worst


def qinv_prime_check(trials=300, seed=2):
    """QINV' (notes/im_explicit.md step 2): for G = K_m minus <= 2 edges, weights in [w_min, w_max], alpha = w_min/w_max,
    alpha'' = (m-6) alpha/(m-1):
      |(Q^{-1})_jk| <= (3 pi_max/2 + 2 P_max/alpha'') / D_min  (j != k),
      (Q^{-1})_jj   <= (1 + pi_max/2 + 2 P_max/alpha'') / D_min,
    with pi_max <= (m-1)/(alpha m (m-3)), P_max <= 1/(alpha (m-3)), D_min >= (m-3) w_min.
    Also the covariance bounds for Y_jk = (Lambda m)^{1/2}(Y_j + Y_k): |Cov| <= 4 a0 (intersecting), <= 4 a1/m (disjoint),
    where A^{-1} = Lambda m Q^{-1}, a0 := max_j (A^{-1})_jj and a1/m := max_{j!=k} |(A^{-1})_jk| (bounds from QINV')."""
    rng = random.Random(seed)
    worst = 0.0
    for _ in range(trials):
        m = rng.randint(10, 60)
        wmin = rng.uniform(0.01, 1.0); wmax = wmin * rng.uniform(1, 20)
        W = np.array([[rng.uniform(wmin, wmax) for _ in range(m)] for _ in range(m)])
        W = np.triu(W, 1); W = W + W.T
        for _ in range(rng.randint(0, 2)):
            a, b = rng.sample(range(m), 2); W[a, b] = W[b, a] = 0
        off = W[W > 0]
        al = off.min() / off.max()
        al2 = (m - 6) * al / (m - 1)
        Q = np.diag(W.sum(1)) + W
        Qi = np.linalg.inv(Q)
        Dmin = (m - 3) * off.min()
        pimax = (m - 1) / (al * m * (m - 3)); Pmax = 1 / (al * (m - 3))
        b_off = (1.5 * pimax + 2 * Pmax / al2) / Dmin
        b_diag = (1 + 0.5 * pimax + 2 * Pmax / al2) / Dmin
        offmask = ~np.eye(m, dtype=bool)
        r1 = np.abs(Qi[offmask]).max() / b_off
        r2 = np.diag(Qi).max() / b_diag
        assert r1 <= 1 + 1e-9 and r2 <= 1 + 1e-9, (r1, r2)
        worst = max(worst, r1, r2)
    return worst


if __name__ == "__main__":
    wa, wb = boring_check()
    print(f"boring (a) with constant 2/pi^2 >= 1/5: max ratio = {wa:.6f} (<= 1); (b): max ratio = {wb:.6f} (<= 1)")
    wc, g = ckbound_check()
    print(f"ckbound: max |c_l|/(8 lam(1-lam)) over l <= 39 = {wc:.4f} (<= 1); min of 8l(1-l)+ln(1-(e-1)l) on [0,1/2] = {g:.4f} (>= 0)")
    wm = matrix_check()
    print(f"matrix bounds for K_m minus <= 2 edges: all held on 200 instances; max (lower bound on mu_min)/mu_min = {wm:.3f}")
    wq = qinv_prime_check()
    print(f"QINV' for K_m minus <= 2 edges: all held on 300 instances; max ratio to bound = {wq:.4f}")
