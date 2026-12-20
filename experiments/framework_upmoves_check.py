"""Exact check of Lemma S4 (survival bound crediting up-moves; notes §13) on random abstract
1-D phases with type-I switchings of classes A (down), B (lateral) and C (up). rho_I = 1 - eps.
Compares exact success with the S4 bound (theta recursion) and with the S3-style bound that
ignores up-move credit.
Usage: python experiments/framework_upmoves_check.py TRIALS
"""
import sys

import numpy as np


def run(rng):
    m = int(rng.integers(2, 6))
    S = []
    cur = 0
    for i in range(m + 1):
        k = int(rng.integers(2, 6))
        S.append(list(range(cur, cur + k)))
        cur += k
    N = cur
    st = {p: i for i in range(m + 1) for p in S[i]}
    sw = {p: [] for p in range(N)}
    for i in range(1, m + 1):
        for p in S[i]:
            for _ in range(int(rng.integers(1, 6))):
                u = rng.random()
                if u < 0.55:
                    sw[p].append((int(rng.choice(S[i - 1])), "A"))
                elif u < 0.8 or i == m:
                    sw[p].append((int(rng.choice(S[i])), "B"))
                else:
                    sw[p].append((int(rng.choice(S[i + 1])), "C"))
    # every state reachable by each class that has a source stratum
    for i in range(m + 1):
        for p in S[i]:
            for cl, src in (("A", i + 1), ("B", i), ("C", i - 1)):
                if 1 <= src <= m and (cl != "C" or src >= 1) and not (cl == "B" and i == 0):
                    if not any(q == p and c == cl for x in S[src] for q, c in sw[x]):
                        sw[int(rng.choice(S[src]))].append((p, cl))
    f = {(p, c): sum(1 for _, cc in sw[p] if cc == c) for p in range(N) for c in "ABC"}
    b = {(p, c): 0 for p in range(N) for c in "ABC"}
    for p in range(N):
        for q, c in sw[p]:
            b[(q, c)] += 1
    UB = {i: max(len(sw[p]) for p in S[i]) + int(rng.integers(0, 2)) for i in range(1, m + 1)}
    LB = {(i, c): min(b[(p, c)] for p in S[i]) for i in range(m + 1) for c in "ABC"}
    rho = 1 - 0.1 * rng.random()
    Q = np.zeros((N, N))
    for p in range(N):
        i = st[p]
        if i == 0:
            continue
        for q, c in sw[p]:
            if b[(q, c)] and LB[(st[q], c)]:
                Q[p, q] += rho / UB[i] * LB[(st[q], c)] / b[(q, c)]
    sigma = np.linalg.solve((np.eye(N) - Q).T, np.full(N, 1.0 / N))
    spread = max(np.ptp(sigma[S[i]]) / np.mean(sigma[S[i]]) for i in range(m + 1))
    success = sigma[S[0]].sum()
    mean = lambda xs: float(np.mean(xs))
    fb = lambda i, c: mean([f[(p, c)] for p in S[i]])
    bb = lambda i, c: mean([b[(p, c)] for p in S[i]])
    def bound(with_up, Jfix=None):
        best = 0.0
        for J in (range(m + 1) if Jfix is None else [Jfix]):
            th_prev, prod, okk = None, len(S[J]) / N, True
            for j in range(J):
                alpha = rho * (LB[(j, "A")] / bb(j, "A")) * (fb(j + 1, "A") / UB[j + 1]) if bb(j, "A") else 0.0
                beta = rho * LB[(j, "B")] / UB[j] if j >= 1 else 0.0
                gamma = (rho * (LB[(j, "C")] / bb(j, "C")) * (fb(j - 1, "C") / UB[j - 1])
                         if (with_up and j >= 2 and bb(j, "C")) else 0.0)
                den = 1 - beta - (gamma * th_prev if th_prev is not None else 0.0)
                if den <= 0:
                    okk = False; break
                th = alpha / den
                prod *= th
                th_prev = th
            if okk:
                best = max(best, prod)
        return best
    return spread, success, bound(True), bound(False), bound(True, m), bound(False, m)


def main():
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = np.random.default_rng(21)
    worst, viol, gain, gainm = 0.0, 0, [], []
    for _ in range(T):
        spread, succ, b4, b3, b4m, b3m = run(rng)
        worst = max(worst, spread)
        viol += b4 > succ + 1e-12
        if b3 > 0:
            gain.append(b4 / b3)
        if b3m > 0:
            gainm.append(b4m / b3m)
        viol += b4m > succ + 1e-12
    print(f"instances {T}: max spread {worst:.2e}; S4 violations {viol}; best-J S4/S3 ratio median {np.median(gain):.3f} max {max(gain):.3f}; J=m S4/S3 ratio median {np.median(gainm):.3f} max {max(gainm):.3f}")


if __name__ == "__main__":
    main()
