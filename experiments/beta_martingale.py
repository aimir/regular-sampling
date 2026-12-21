"""§76: (a) Lemma ENT-SA': for every beta, sum_{|S|=d1} M_beta(child_S) = M_beta(d) * P_beta(row-1 sum = d1),
hence sum_S M*(child_S) <= M*(d) * min(1, 0.627/sqrt(V_1(beta*(d)))).
(b) Lemma BMART probe: under the r-weights (S ~ beta*(d)-Bernoulli conditioned on |S| = d1), the child's
fitted beta*(c) is a near-martingale: E[beta*(c) - beta*(d)|] = O(1/m^2), sd O(1/m)."""
import sys, itertools
import numpy as np
sys.path.insert(0, ".")
from experiments.entropy_bound_sa import logMstar, logM
from scipy.optimize import minimize

def beta_star(d):
    m = len(d); iu = np.triu_indices(m, 1)
    def f(b):
        s = b[iu[0]] + b[iu[1]]
        val = np.logaddexp(0, s).sum() - b @ np.asarray(d, float)
        p = 1 / (1 + np.exp(-s)); g = -np.asarray(d, float)
        np.add.at(g, iu[0], p); np.add.at(g, iu[1], p)
        return val, g
    r = minimize(f, np.zeros(m), jac=True, method="L-BFGS-B", options={"maxiter": 5000, "ftol": 1e-15, "gtol": 1e-12})
    return r.x

def node_children(d):
    k, rest = d[0], d[1:]
    for S in itertools.combinations(range(len(rest)), k):
        c = list(rest)
        for j in S: c[j] -= 1
        yield S, tuple(c)

if __name__ == "__main__":
    rng = np.random.default_rng(2)
    # (a) identity for a fixed beta, and the PB consequence for M*
    worst_id, worst_pb = 0, 0
    for m in (6, 7, 8):
        for _ in range(6):
            d = tuple(int(x) for x in rng.integers(1, m - 1, size=m))
            if sum(d) % 2: continue
            b = rng.normal(0, 0.7, m)
            lhs = np.logaddexp.reduce([logM(b[1:], c) for _, c in node_children(d)])
            p1 = 1 / (1 + np.exp(-(b[0] + b[1:])))
            f = np.array([1.0])
            for q in p1: f = np.convolve(f, [1 - q, q])
            rhs = logM(b, d) + np.log(f[d[0]])
            worst_id = max(worst_id, abs(lhs - rhs))
            bs = beta_star(d); p1 = 1 / (1 + np.exp(-(bs[0] + bs[1:]))); V1 = (p1 * (1 - p1)).sum()
            tot = np.logaddexp.reduce([logMstar(c) for _, c in node_children(d)])
            worst_pb = max(worst_pb, np.exp(tot - logMstar(d)) / min(1, 0.6267 / np.sqrt(V1)))
    print(f"(a) identity sum_S M_beta(child) = M_beta(d) P_beta(row sum = d1): max |log diff| = {worst_id:.2e}")
    print(f"    sum_S M*(child)/M*(d) / min(1, 0.627/sqrt(V1)) max = {worst_pb:.4f} (<= 1)")
    # (b) martingale drift of beta*
    print("(b)  m   max_j |E eta_j|   m^2*max|E eta|   max_j sd(eta_j)   m*max sd")
    for m in (8, 10, 12, 14):
        drifts, sds = [], []
        for _ in range(3):
            lam = 0.5; d = [int(lam * (m - 1)) + int(x) for x in rng.integers(-1, 2, size=m)]
            if sum(d) % 2: d[1] += 1
            d = tuple(d); bs = beta_star(d)
            p1 = 1 / (1 + np.exp(-(bs[0] + bs[1:])))
            Ss, etas, ws = [], [], []
            for S, c in node_children(d):
                w = np.prod([p1[j] if j in S else 1 - p1[j] for j in range(m - 1)])
                etas.append(beta_star(c) - bs[1:]); ws.append(w)
            ws = np.array(ws) / sum(ws); etas = np.array(etas)
            mean = ws @ etas; sd = np.sqrt(ws @ (etas - mean) ** 2)
            drifts.append(np.abs(mean).max()); sds.append(sd.max())
        print(f"   {m:3d}   {max(drifts):.2e}        {m*m*max(drifts):.3f}           {max(sds):.2e}        {m*max(sds):.3f}")
