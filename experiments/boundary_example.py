"""§87: degree bounds alone do not give tameness. The sequence with m/2 vertices of degree 3m/4 - 1 and m/2
of degree m/4 lies on a face of the degree-sequence polytope (the high half is forced to be a clique and the
low half independent), so the beta-model MLE does not exist (beta* diverges; the optimizer hits its bounds),
although N(d) is large."""
import sys
import numpy as np
sys.path.insert(0, ".")
from experiments.beta_martingale import beta_star
from experiments.multiset_count import count_seq

if __name__ == "__main__":
    for m in (12, 16, 20, 40):
        lo, hi = m // 4, 3 * m // 4 - 1
        d = tuple([hi] * (m // 2) + [lo] * (m // 2)); b = beta_star(d)
        N = count_seq(d) if m <= 16 else None
        print(f"m={m}: degrees {lo} and {hi} (all in [m/4, 3m/4)); fitted beta spread {b.max()-b.min():.1f} "
              f"(diverging: optimizer bound 40)" + (f"; N(d) = {N}" if N else ""))
