"""STATUS: exploratory; slice order and naive global solve both mis-specified (see notes §41).  Equal weights on (j,t) strata by slices (notes/exact_sampling.md §41).

Per-state balance (PS), weights c_{j,t} common to all D-typed anchors into (j,t):
   m + c_{j,t} B(j,t) = c_{j-1,t} UBm(j,t) + c_{j-2,t} UBJ(j,t) + c_{j,t-1} UBT(j,t).
Slices t = 0, 1, ...: given c_{.,t-1}, slice t is the 1-D system of Lemma BR with masses
   m'_j = m - c_{j,t-1} UBT(j,t).
Per-state first-order counts (A ~ nd oriented pairs): UBm = 4j A^2, UBJ = 4j * 8(j-1)/(nd) * A^2,
UBT = 12 t A^2, B = (nd^2)^2 (all anchors; free).  Solve each slice by the cut recurrence (Lemma BR);
report min c and whether every c >= 0."""
import numpy as np

def slice_solve(H, B, UBm, UBJ, mprime):
    """Lemma BR for one slice: returns c_0..c_{H-1} (c_s = weight into level s) or None if negative."""
    kap = np.zeros(H + 3)
    for s in range(H - 2, -1, -1):
        R = B[s + 1] * UBJ[s + 2] / (UBm[s + 1] * UBm[s + 2]) if UBm[s + 1] > 0 and UBm[s + 2] > 0 else 0.0
        kap[s] = R / (1 + kap[s + 1])
    lsig = np.zeros(H + 2)                       # log sigma
    for s in range(0, H + 1):
        lsig[s + 1] = lsig[s] + np.log(B[s]) - np.log(UBm[s + 1] * (1 + kap[s]))
    # work in scaled units: sigma_s * m'_s may be huge; scale by max
    sh = lsig[:H + 1].max()
    ms = mprime[:H + 1] * np.exp(lsig[:H + 1] - sh)
    T = np.cumsum(ms[::-1])[::-1]
    x = np.zeros(H + 2)
    for s in range(1, H + 1):
        ys = kap[s - 2] * x[s - 1] if s >= 2 else 0.0
        x[s] = (T[s] - ys) / (1 + kap[s - 1])
    c = np.array([x[s] / (np.exp(lsig[s] - sh) * UBm[s]) for s in range(1, H + 1)])
    return c, x

def run(n, d, tmax):
    A = n * d
    mu = (d - 1) ** 2 / 4
    H = int(mu + 8 * np.sqrt(mu) + 5)
    j = np.arange(H + 3, dtype=float)
    B = np.full(H + 3, float(n * d * d) ** 2)
    UBm = 4 * j * A * A
    UBJ = 4 * j * 8 * np.maximum(j - 1, 0) / (n * d) * A * A
    m = 1.0
    cprev = None; worst = np.inf; allpos = True
    for t in range(tmax + 1):
        UBT = 12 * t * A * A
        mprime = np.full(H + 3, m) - (cprev_full * UBT if cprev is not None else 0.0)
        c, x = slice_solve(H, B, UBm, UBJ, mprime)
        allpos &= bool((x[1:H + 1] >= -1e-12 * np.abs(x).max()).all())
        worst = min(worst, (x[1:H + 1] / np.abs(x).max()).min())
        cprev = c
        cprev_full = np.concatenate([c, np.zeros(3)])
    return allpos, worst

if __name__ == "__main__":
    for n, d, tm in [(800, 44, 20), (2000, 44, 10), (400, 30, 20)]:
        ok, worst = run(n, d, tm)
        print(f"n={n} d={d}, slices t=0..{tm}: all slice flows nonnegative: {ok} (min scaled flow {worst:.2e})")


def run_global(n, d, tmax):
    """Solve the full per-state system (PS) on the (j,t) grid at once (sparse), check c >= 0."""
    from scipy.sparse import lil_matrix
    from scipy.sparse.linalg import spsolve
    A = n * d
    mu = (d - 1) ** 2 / 4
    H = int(mu + 8 * np.sqrt(mu) + 5)
    idx = lambda j, t: j * (tmax + 1) + t
    N = (H + 1) * (tmax + 1)
    M = lil_matrix((N, N)); rhs = np.zeros(N)
    Bv = float(n * d * d) ** 2
    scale = A * A
    for j in range(H + 1):
        for t in range(tmax + 1):
            r = idx(j, t)
            M[r, r] += Bv / scale                     # c_{j,t} B
            if j >= 1: M[r, idx(j - 1, t)] -= 4 * j
            if j >= 2: M[r, idx(j - 2, t)] -= 4 * j * 8 * (j - 1) / (n * d)
            if t >= 1: M[r, idx(j, t - 1)] -= 12 * t
            rhs[r] = -1.0 / scale                     # m = 1 (scaled)
    c = spsolve(M.tocsr(), rhs)
    # PS: m + cB = outflow  <=>  M c = -m  ; we need c >= 0 ... with rhs negative the natural solution is negative:
    return c

if __name__ == "__main__":
    for n, d, tm in [(400, 30, 15), (800, 30, 8)]:
        c = run_global(n, d, tm)
        print(f"global PS n={n} d={d} t<= {tm}: finite={np.isfinite(c).all()}, sign pattern: min {c.min():.2e}, max {c.max():.2e}")
