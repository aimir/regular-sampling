"""Third review of PC-c (notes/exact_sampling.md §59): evaluate the explicit (crude) loss bounds of the
assembled argument for concrete (n, d) and report the resulting lower bound on success per attempt.
Terms (phase M sums over levels l = 1..l_max with <= 2 visits per level, Lemma COMB'):
  B-range''  : 10m/(nd)                         per level
  NC*        : (2 + 2mu/l) * (10(m+1)/(nd) + 80 l/(n^2 d))
  NT' overlap: 4 d / n^2   (via Lemma TRI, NT)
  NT' A-part : 4 g l / (n^2 d^2),  g = 2(m+2)(m+1)
  RP         : C_RP m^4 l d / n^3 ,  C_RP = 4  (overlap-driven max-mean, E[codeg] <= d^2/n)
  f-side     : 100 / n^2
Phase L: L0 = d/2 + 3 sqrt(d) steps x (4 + 2 + 1)/(nd), plus 1/12 (j-variation, §57 b).
Success >= P(A) * exp(-(1 + o(1)) * total), P(A) >= 1/2."""
import numpy as np

def level_sum(fun, L, pts=4000):
    """sum_{l=1}^{L} fun(l) by integrating over log-spaced points (fun smooth in l)."""
    ls = np.unique(np.concatenate([np.arange(1, min(L, 200) + 1), np.geomspace(1, L, pts)]))
    ls = ls[ls <= L]
    vals = fun(ls)
    # trapezoid in l plus the integer points below 200 are exact
    small = ls[ls <= 200]; big = ls[ls > 200]
    tot = fun(np.arange(1, min(L, 200) + 1, dtype=float)).sum()
    if len(big) > 1:
        tot += np.trapezoid(fun(big), big)
    return tot

def total_loss(n, d, m=4, C_RP=8.0, with_R1=True):
    """Level sums (<= 2 visits per level).  With R1 (q-slices): NC* correlation term from the exact B_s
    decomposition (|Corr| <= 96 l d^3 with k_max <= d/2, Sigma k^3 term <= 16 l d^3), plus the cross-slice
    mismatch s d/(nd) + s^2 d^2/n + s^3 d^3 with s = 4 ln(mu/l)/n."""
    mu = (d - 1) ** 2 / 4
    L = mu + 10 * np.sqrt(mu)
    S0, Sinv, S1 = L, np.log(L) + 0.5772, L * (L + 1) / 2
    g = 2 * (m + 2) * (m + 1)
    out = {
        "B-range''": 2 * 10 * m / (n * d) * S0,
        "NC* (cycle)": 2 * 10 * (m + 1) / (n * d) * (2 * S0 + 2 * mu * Sinv),
        "NC* (corr+k^3)": 2 * (96 + 16) / (n * n * d) * (2 * S1 + 2 * mu * S0),
        "NT' overlap": 2 * 4 * d / n ** 2 * S0,
        "NT' A": 2 * 4 * g / (n ** 2 * d ** 2) * S1,
        "RP": 2 * C_RP * m ** 4 / n ** 3 * S1 + 2 * m ** 2 / (n ** 2 * d ** 2) * S1,   # corrected §67
        "f-side": 2 * 100 / n ** 2 * S0,
    }
    if with_R1:
        def mism(l):
            sl = 4 * np.log(np.maximum(mu / l, 1.0) + 1.0) / n
            return sl * d / (n * d) + sl ** 2 * d ** 2 / n + sl ** 3 * l * d ** 2 / n   # §67: 3rd-order mean absorbed
        out["R1 mismatch"] = 2 * level_sum(mism, L)
    L0 = d / 2 + 3 * np.sqrt(d)
    out["phase L"] = L0 * 7 / (n * d) + 1 / 12
    return out

if __name__ == "__main__":
    for a in (0.52, 0.55, 0.58, 0.60, 0.62):
        row = []
        for n in (1e6, 1e8, 1e10):
            d = n ** a
            t = total_loss(n, d)
            T = sum(t.values())
            row.append(f"n=1e{int(np.log10(n))}: total {T:.3g} (success >= {0.5*np.exp(-T):.2g}; largest: "
                       f"{max(t, key=t.get)})")
        print(f"d = n^{a}: " + " | ".join(row))
