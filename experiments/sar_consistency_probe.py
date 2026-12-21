"""Route 4' probe (§73): consistency defect of the McKay–Wormald (1990) dense formula along the
vertex-exposure self-reduction. For a degree sequence d on m vertices,
  F(d) = sqrt2 * exp(1/4 - g2^2/(4 lam^2 (1-lam)^2)) * (lam^lam (1-lam)^(1-lam))^(m(m-1)/2) * prod C(m-1, d_i),
  lam = mean(d)/(m-1),  g2 = sum (d_i - mean)^2/(m-1)^2.
Children: S subset of {2..m}, |S| = d_1; child = (d_j - [j in S]) on m-1 vertices. R(d) = sum_S F(child)/F(d).
Exact: R = 1 for true counts N. We measure R - 1 on near-regular sequences, by a DP over (|S|, sum_{j in S} d_j)."""
import numpy as np
from math import lgamma, log, exp, sqrt

def lC(a, b):
    return lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1) if 0 <= b <= a else -np.inf

def logF(d):
    m = len(d); s = sum(d)
    if s % 2 or min(d) < 0 or max(d) > m - 1: return -np.inf
    mean = s / m; lam = mean / (m - 1)
    if lam <= 0 or lam >= 1: return -np.inf
    g2 = sum((x - mean) ** 2 for x in d) / (m - 1) ** 2
    return (0.5 * log(2) + 0.25 - g2 ** 2 / (4 * lam ** 2 * (1 - lam) ** 2)
            + m * (m - 1) / 2 * (lam * log(lam) + (1 - lam) * log(1 - lam)) + sum(lC(m - 1, x) for x in d))

def R(d):
    m = len(d); k = d[0]; rest = d[1:]; mm = m - 1
    base = sum(lC(mm - 1, x) for x in rest)
    # DP over j: state (count c, sum of d_j over S = t) -> log-weight of prod C(mm-1, d_j - s_j)/C(mm-1, d_j)
    from collections import defaultdict
    dp = {(0, 0): 0.0}
    for x in rest:
        w1 = lC(mm - 1, x - 1) - lC(mm - 1, x)
        nd = defaultdict(lambda: -np.inf)
        for (c, t), v in dp.items():
            nd[(c, t)] = np.logaddexp(nd[(c, t)], v)
            if c < k and x >= 1:
                nd[(c + 1, t + x)] = np.logaddexp(nd[(c + 1, t + x)], v + w1)
        dp = dict(nd)
    s_rest = sum(rest); sq_rest = sum(x * x for x in rest)
    tot = -np.inf
    for (c, t), v in dp.items():
        if c != k: continue
        s2 = s_rest - k; mean = s2 / mm; lam = mean / (mm - 1)
        sq = sq_rest - 2 * t + k
        g2 = (sq - mm * mean ** 2) / (mm - 1) ** 2
        lf = (0.5 * log(2) + 0.25 - g2 ** 2 / (4 * lam ** 2 * (1 - lam) ** 2)
              + mm * (mm - 1) / 2 * (lam * log(lam) + (1 - lam) * log(1 - lam)) + base + v)
        tot = np.logaddexp(tot, lf)
    return exp(tot - logF(d))

if __name__ == "__main__":
    rng = np.random.default_rng(0)
    print(" m   lam   mean|R-1|   max|R-1|   m*mean|R-1|  sqrt(m)*mean|R-1|")
    for m in (20, 40, 80, 160, 320):
        dev = []
        for _ in range(20):
            base = (m - 1) // 2
            d = [base + int(x) for x in rng.integers(-int(sqrt(m)) // 2, int(sqrt(m)) // 2 + 1, size=m)]
            if sum(d) % 2: d[1] += 1 if d[1] < m - 1 else -1
            dev.append(abs(R(d) - 1))
        dev = np.array(dev)
        print(f"{m:4d}  0.5  {dev.mean():.2e}   {dev.max():.2e}   {m*dev.mean():.3f}        {sqrt(m)*dev.mean():.3f}")
