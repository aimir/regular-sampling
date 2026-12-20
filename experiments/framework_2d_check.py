"""Exact check of Lemma S3* (notes/exact_sampling.md §13) on random abstract phases with several
strata per level. Class A (type A) maps stratum (k+1, a) to (k, a mod r_k); class B (type B) is
lateral, (k, a) -> (k, a+1 mod r_k). With one source stratum per (target, class), GW's equalising
conditions hold for any rho, so visits are constant on strata. Checks: uniform visits; success
>= S3* bound.
Usage: python experiments/framework_2d_check.py TRIALS
"""
import sys

import numpy as np


def run(rng):
    m = int(rng.integers(2, 4))
    rr = int(rng.integers(1, 4))
    r = [rr] * (m + 1)   # same number of strata per level: unique class-A source per target
    strata = [(k, a) for k in range(m + 1) for a in range(r[k])]
    states, sid = {}, []
    for s in strata:
        states[s] = list(range(len(sid), len(sid) + int(rng.integers(2, 5))))
        sid += [s] * len(states[s])
    N = len(sid)
    tA = lambda s: (s[0] - 1, s[1] % r[s[0] - 1])
    tB = lambda s: (s[0], (s[1] + 1) % r[s[0]])
    sw = {k: [] for k in range(N)}            # list of (target, class)
    for p in range(N):
        k, a = sid[p]
        if k == 0:
            continue
        for _ in range(int(rng.integers(1, 5))):
            sw[p].append((int(rng.choice(states[tA(sid[p])])), "A"))
        if r[k] > 1 or True:
            for _ in range(int(rng.integers(0, 4))):
                sw[p].append((int(rng.choice(states[tB(sid[p])])), "B"))
    # ensure every state that has a source gets >= 1 arrival of that class
    for s in strata:
        k, a = s
        srcA = [t for t in strata if t[0] == k + 1 and tA(t) == s]
        srcB = [t for t in strata if t[0] == k and k > 0 and tB(t) == s]
        for p in states[s]:
            for cl, srcs in (("A", srcA), ("B", srcB)):
                if srcs and not any(q == p and c == cl for src in srcs for x in states[src] for q, c in sw[x]):
                    x = int(rng.choice(states[srcs[0]]))
                    sw[x].append((p, cl))
    f = {(p, cl): sum(1 for _, c in sw[p] if c == cl) for p in range(N) for cl in "AB"}
    b = {(p, cl): 0 for p in range(N) for cl in "AB"}
    for p in range(N):
        for q, c in sw[p]:
            b[(q, c)] += 1
    UB = {(s, cl): max(f[(p, cl)] for p in states[s]) for s in strata for cl in "AB"}
    LB = {(s, cl): min(b[(p, cl)] for p in states[s]) for s in strata for cl in "AB"}
    rho = {}
    for s in strata:
        x, y = rng.random(), rng.random()
        tot = x + y + rng.random() * 0.3
        rho[(s, "A")] = x / tot if UB[(s, "A")] else 0.0
        rho[(s, "B")] = y / tot if UB[(s, "B")] else 0.0
    Q = np.zeros((N, N))
    for p in range(N):
        s = sid[p]
        for q, c in sw[p]:
            if b[(q, c)] and LB[(sid[q], c)]:
                Q[p, q] += rho[(s, c)] / UB[(s, c)] * LB[(sid[q], c)] / b[(q, c)]
    Phi = N
    sigma = np.linalg.solve((np.eye(N) - Q).T, np.full(N, 1.0 / Phi))
    spread = max(np.ptp(sigma[states[s]]) / np.mean(sigma[states[s]]) for s in strata)
    success = sum(sigma[p] for s in strata if s[0] == 0 for p in states[s])
    mean = lambda vals: float(np.mean(vals))
    best = 0.0
    for J in range(m + 1):
        bound = sum(len(states[s]) for s in strata if s[0] == J) / Phi
        for k in range(J):
            lev = [s for s in strata if s[0] == k]
            up = [s for s in strata if s[0] == k + 1]
            a = min(rho[(s, "A")] * mean([f[(p, "A")] for p in states[s]]) / UB[(s, "A")] if UB[(s, "A")] else 0 for s in up)
            g = min((LB[(s, "A")] / mean([b[(p, "A")] for p in states[s]])) if mean([b[(p, "A")] for p in states[s]]) else 0.0 for s in lev)
            if k > 0:
                cB1 = min((LB[(s, "B")] / mean([b[(p, "B")] for p in states[s]])) if mean([b[(p, "B")] for p in states[s]]) else 0 for s in lev)
                cB2 = min((rho[(s, "B")] * mean([f[(p, "B")] for p in states[s]]) / UB[(s, "B")]) if UB[(s, "B")] else 0 for s in lev)
                c = cB1 * cB2
            else:
                c = 0.0
            bound *= g * a / (1 - c)
        best = max(best, bound)
    return spread, success, best


def main():
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = np.random.default_rng(13)
    worst, viol, ratio = 0.0, 0, np.inf
    for _ in range(T):
        spread, success, best = run(rng)
        worst = max(worst, spread)
        viol += best > success + 1e-12
        if best > 0:
            ratio = min(ratio, success / best)
    print(f"instances {T}: max relative spread of visits within strata {worst:.2e}; S3* violations {viol}; min success/bound {ratio:.4f}")


if __name__ == "__main__":
    main()
