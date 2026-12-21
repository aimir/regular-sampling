"""Lemma PB (§75): for S a sum of independent Bernoulli(p_i) with variance V = sum p_i(1-p_i) > 0,
max_k P(S = k) <= sqrt(pi)/(2 sqrt(2 V)) ~= 0.6267/sqrt(V). Numerical check on random instances."""
import numpy as np

def pmf(p):
    f = np.array([1.0])
    for q in p:
        f = np.convolve(f, [1 - q, q])
    return f

if __name__ == "__main__":
    rng = np.random.default_rng(0); worst = 0
    for _ in range(3000):
        k = rng.integers(1, 60); p = rng.random(k) ** rng.uniform(0.2, 5)
        V = float((p * (1 - p)).sum())
        if V < 1e-9: continue
        worst = max(worst, pmf(p).max() * np.sqrt(V) / (np.sqrt(np.pi) / (2 * np.sqrt(2))))
    print(f"Lemma PB: max over 3000 instances of p_max / (0.6267/sqrt(V)) = {worst:.4f} (<= 1)")
