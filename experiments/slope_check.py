"""R1-b model check (notes/exact_sampling.md §63): slope of ln c_j(q) in q from the per-q-slice BR.
Per-state balance with over-weighted C-anchors (weight c_{j-1}) folded in:
   m + c_j B_eq = c_{j-1} (UB_m - N_C(j,q)) + c_{j-2} UB_J,
   B_eq = B - N_C,  N_C(j,q) = 16 j B/(nd) - 16 n d^2 q   (first order, §60).
Solve slices q and q + dq with Lemma BR (experiments/ew_slices_check.slice_solve) and compare
d ln c_j / dq with the heuristic bound 4 ln(mu/j)/n."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.ew_slices_check import slice_solve

def c_slice(n, d, q):
    A = n * d; mu = (d - 1) ** 2 / 4
    H = int(mu + 8 * np.sqrt(mu) + 5)
    j = np.arange(H + 3, dtype=float)
    B = float(n * d * d) ** 2
    NC = 16 * j * B / (n * d) - 16 * n * d * d * q
    Beq = np.maximum(B - NC, 1.0)
    UBm = np.maximum(4 * j * A * A - NC, 0.0)
    UBm[0] = 0.0
    UBJ = 4 * j * 8 * np.maximum(j - 1, 0) / (n * d) * A * A
    c, x = slice_solve(H, Beq, UBm, UBJ, np.ones(H + 3))
    return c, mu

if __name__ == "__main__":
    for n, d in [(400, 30), (1600, 40)]:
        q0, dq = 50.0, 5.0
        c1, mu = c_slice(n, d, q0); c2, _ = c_slice(n, d, q0 + dq)
        for jj in [int(mu * 0.9), int(mu * 0.5), int(mu * 0.2), int(mu * 0.05)]:
            slope = (np.log(abs(c2[jj])) - np.log(abs(c1[jj]))) / dq
            print(f"n={n} d={d} j={jj} (mu={mu:.0f}): d ln c/dq = {slope:+.2e}; heuristic bound 4 ln(mu/j)/n = "
                  f"{4*np.log(mu/jj)/n:.2e}")
