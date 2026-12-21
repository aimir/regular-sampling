"""Check of Lemma BR (notes/exact_sampling.md §36): with random positive per-state coefficients
UB_m(s), UB_J(s), B_min(s) (jump/main ratios ~ eps), build kappa_s (downward recursion) and sigma_s, solve the
level-model flows by the cut recurrence of Lemma EW-flow, recover c, and verify the per-state balance
   m + c_s B_min(s) = c_{s-1} UB_m(s) + c_{s-2} UB_J(s)   for s = 1..H-2 (top two levels exempt)."""
import random
import numpy as np

def run(H, eps, rng):
    UBm = np.array([0.0] + [rng.uniform(0.5, 2.0) * (s + 1) for s in range(1, H + 3)])
    UBJ = np.array([0.0, 0.0] + [eps * rng.uniform(0.5, 2.0) * (s + 1) for s in range(2, H + 3)])
    Bmin = np.array([rng.uniform(0.5, 2.0) * H / 2 for s in range(H + 3)])
    m = 1.0
    kap = np.zeros(H + 3)
    for s in range(H - 2, -1, -1):
        R = Bmin[s + 1] * UBJ[s + 2] / (UBm[s + 1] * UBm[s + 2])
        kap[s] = R / (1 + kap[s + 1])
    sig = np.zeros(H + 3); sig[0] = 1.0
    for s in range(0, H + 1):
        sig[s + 1] = sig[s] * Bmin[s] / (UBm[s + 1] * (1 + kap[s]))
    ms = m * sig[:H + 1]
    T = np.cumsum(ms[::-1])[::-1]
    x = np.zeros(H + 2)                       # x_0 = 0 ; cut: x_s + y_s + y_{s+1} = T_s, y_s = kap_{s-2} x_{s-1}
    for s in range(1, H + 1):
        ys = kap[s - 2] * x[s - 1] if s >= 2 else 0.0
        x[s] = (T[s] - ys) / (1 + kap[s - 1])
    if (x[1:H + 1] < 0).any():
        return None
    c = np.zeros(H + 2)
    for s in range(1, H + 1):
        c[s - 1] = x[s] / (sig[s] * UBm[s])
    worst = 0.0
    for s in range(1, H - 1):
        lhs = m + c[s] * Bmin[s]
        rhs = c[s - 1] * UBm[s] + (c[s - 2] * UBJ[s] if s >= 2 else 0.0)
        worst = max(worst, abs(lhs - rhs) / lhs)
    return worst

if __name__ == "__main__":
    rng = random.Random(1)
    res = [run(rng.randint(20, 80), rng.uniform(0.001, 0.05), rng) for _ in range(200)]
    ok = [r for r in res if r is not None]
    print(f"Lemma BR: {len(ok)}/200 random instances with nonnegative flows; "
          f"max relative (PS) residual = {max(ok):.1e}")
