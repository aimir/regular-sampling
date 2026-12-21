"""§94: (a) the exact switching identity behind Lemma SWAP,
     N(x) * E_x[x_b - codeg(a,b) - 1{ab}] = N(x') * E_{x'}[x'_a - codeg(a,b) - 1{ab}],  x' = x + e_a - e_b,
checked by exhaustive enumeration; (b) Lemma TILT: the likelihood ratio LR(S) = P(row = S | d)/q_beta(S) of the
true next-row law against the beta*(d)-conditional-Bernoulli law has max/min bounded uniformly in m."""
import itertools, sys
import numpy as np
sys.path.insert(0, ".")
from regsamp.enumerate import realizations, edges_of
from experiments.multiset_count import count_seq
from experiments.beta_martingale import beta_star

def side(x, a, b, use_b):
    n = len(x); tot = 0; N = 0
    for g in realizations(tuple(x)):
        E = set(edges_of(n, int(g))); N += 1
        adj = lambda u, v: (min(u, v), max(u, v)) in E
        cod = sum(1 for v in range(n) if v not in (a, b) and adj(a, v) and adj(b, v))
        tot += (x[b] if use_b else x[a]) - cod - (1 if adj(a, b) else 0)
    return N, tot

def lr_ratio(d):
    """max/min over children S of N(c_S)/q(S), q = beta*(d)-conditional Bernoulli (unnormalised is enough)."""
    b = beta_star(d); k = d[0]; rest = list(d[1:]); vals = []
    for S in itertools.combinations(range(len(rest)), k):
        c = rest[:]
        for j in S: c[j] -= 1
        N = count_seq(tuple(c))
        if N == 0: continue
        vals.append(np.log(N) - b[1:][list(S)].sum())
    vals = np.array(vals)
    return np.exp(vals.max() - vals.min())

if __name__ == "__main__":
    rng = np.random.default_rng(15); checked = 0
    for m in (6, 7, 8):
        for _ in range(4):
            x = [int(v) for v in rng.integers(1, m - 1, size=m)]
            if sum(x) % 2: x[0] += 1 if x[0] < m - 1 else -1
            for a, b in [(0, 1), (2, 3)]:
                if x[b] == 0 or x[a] == m - 1: continue
                xp = x[:]; xp[a] += 1; xp[b] -= 1
                N, L = side(x, a, b, True); Np, R = side(xp, a, b, False)
                assert L == R, (x, a, b, L, R); checked += 1
    print(f"(a) switching identity N(x)E_x[...] = N(x')E_x'[...] holds exactly in {checked} cases (m = 6..8)")
    for lam in (0.5, 0.35):
        for m in (9, 11, 13):
            worst = 0
            for _ in range(2):
                d = [int(lam * (m - 1)) + int(v) for v in rng.integers(-1, 2, size=m)]
                if sum(d) % 2: d[1] += 1
                worst = max(worst, lr_ratio(tuple(d)))
            print(f"(b) lam={lam} m={m}: max over children LR / min LR = {worst:.3f}")
