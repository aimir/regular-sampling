"""§73 probe 2: signed consistency defect R - 1 of the McKay–Wormald formula vs the spread of the node's
degree sequence (in units of sqrt(m)) and the density lam."""
import sys
import numpy as np
from math import sqrt
sys.path.insert(0, ".")
from experiments.sar_consistency_probe import R

if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for lam in (0.5, 0.25):
        for m in (30, 60):
            for sp in (0.5, 1.0, 2.0, 3.0):
                vals = []
                for _ in range(8):
                    base = int(lam * (m - 1)); w = max(1, int(sp * sqrt(m)))
                    d = [min(m - 1, max(0, base + int(x))) for x in rng.integers(-w, w + 1, size=m)]
                    if sum(d) % 2: d[1] += 1 if d[1] < m - 1 else -1
                    vals.append(R(d) - 1)
                vals = np.array(vals)
                print(f"lam={lam} m={m} spread={sp}*sqrt(m): R-1 in [{vals.min():+.2e}, {vals.max():+.2e}]")
