"""STATUS: INCONCLUSIVE (solver failures; see notes §40).  Equal weights on 2-D strata (j doubles, t triples) as an LP (notes/exact_sampling.md §40).

Aggregate model: |S_{j,t}| ~ mu^j/j! tau^t/t! (mu=(d-1)^2/4, tau=(d-1)^3/(12n)), initial mass m = |S|/sum.
Per-state forward shares from (j,t), by removal pattern (D-types):
   main ~ 4j -> (j-1,t);  T ~ 12t -> (j,t-1);  jump ~ 4j*8(j-1)/(nd) -> (j-2,t)
Outcome split of main: prob pc = 8j/n^2 lands at (j-2,t+1) (new edge on a double), carrying weight c_{j-1,t}.
Variables c_s >= 0 (common weight of D-typed anchors into s), z_s >= 0 (rejected mass at s).
Conservation at s:  m_s + inflow(s) = outflow(s) + z_s, with inflow/outflow linear in c.
Maximise mass absorbed at (0,0).  Report the loss 1 - absorbed/total."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from scipy.special import gammaln

def solve(n, d, jw=7):
    mu = (d - 1) ** 2 / 4; tau = (d - 1) ** 3 / (12 * n)
    J = int(mu + jw * np.sqrt(mu) + 3)
    tss = d ** 4 / (6 * n * n)
    T = int(tau + tss + 7 * np.sqrt(tau + tss + 1) + 3)
    idx = lambda j, t: j * (T + 1) + t
    N = (J + 1) * (T + 1)
    logS = np.array([[j * np.log(mu) - gammaln(j + 1) + t * np.log(tau) - gammaln(t + 1)
                      for t in range(T + 1)] for j in range(J + 1)])
    S = np.exp(logS - logS.max()); m = S / S.sum()
    def rel(src, w):
        # flow coefficient in variables gamma_w = c_w * |S_{main source of w}|, main source of (jw,tw) = (jw+1,tw)
        (js, ts), (jw, tw) = src, w
        if jw + 1 > J:
            return 0.0
        return float(np.exp(logS[js, ts] - logS[jw + 1, tw]))
    # flows: list of (src, tgt, weight_index, coef): flow = coef * c[weight_index]
    flows = []
    for j in range(J + 1):
        for t in range(T + 1):
            fm, fT = 4.0 * j, 12.0 * t
            fJ = 4.0 * j * 8 * max(j - 1, 0) / (n * d)
            pc = min(8.0 * j / n ** 2, 0.5)
            s = idx(j, t)
            if j >= 1:
                flows.append((s, idx(j - 1, t), idx(j - 1, t), rel((j, t), (j - 1, t)) * fm * (1 - pc)))
                if j >= 2 and t + 1 <= T:
                    flows.append((s, idx(j - 2, t + 1), idx(j - 1, t), rel((j, t), (j - 1, t)) * fm * pc))
            if t >= 1:
                flows.append((s, idx(j, t - 1), idx(j, t - 1), rel((j, t), (j, t - 1)) * fT))
            if j >= 2 and fJ > 0:
                flows.append((s, idx(j - 2, t), idx(j - 2, t), rel((j, t), (j - 2, t)) * fJ))
    # rescale for LP tolerances: mass to max 1, flow coefficients to max 1 (c is rescaled accordingly)
    mm = m / m.max()
    # variables: c (N), z (N)
    Aeq = lil_matrix((N, 2 * N)); beq = mm.ravel().copy()
    for (src, tgt, w, coef) in flows:
        Aeq[src, w] += coef            # outflow from src
        Aeq[tgt, w] -= coef            # inflow to tgt
    for s in range(N):
        Aeq[s, N + s] = 1.0            # z_s
    s0 = idx(0, 0)
    Aeq[s0, N + s0] = 0.0              # (0,0) absorbs: no outflow, no z; its equation is dropped below
    keep = [s for s in range(N) if s != s0]
    Aeq = Aeq.tocsr()[keep]; beq = beq[keep]
    cost = np.zeros(2 * N)
    for (src, tgt, w, coef) in flows:  # maximise inflow into (0,0)
        if tgt == s0:
            cost[w] -= coef
    res = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
    if res.status != 0:
        return None, res.message
    absorbed = mm.ravel()[s0] - res.fun
    return 1 - absorbed / mm.sum(), (J + 1, T + 1)

if __name__ == "__main__":
    for n, d in [(300, 30), (600, 40), (300, 40), (200, 40)]:
        loss, info = solve(n, d)
        print(f"n={n} d={d}: grid {info}; LP equal-weight loss (rejected mass fraction) = "
              f"{loss if loss is None else f'{loss:.2e}'}")
