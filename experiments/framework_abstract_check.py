"""Exact check of the Gao–Wormald switching framework with cycling and boosters on random abstract
instances (notes/exact_sampling.md §9.5). Type I switchings out of S_i are class A (to S_{i-1}) or
class B (to S_i); type II switchings go S_i -> S_{i+1} (class B). rho is set as in Gao–Wormald
Lemma 7 (rho_I = 1 - eps, x from (recx) backwards, rho_II from (recrho)). The absorbing chain is
solved exactly. Checks: (1) expected visits are constant on each stratum; (2) the exit law on S_0
is uniform; (3) Lemma S3's lower bound on the success probability holds.
Usage: python experiments/framework_abstract_check.py TRIALS
"""
import sys

import numpy as np


def instance(rng, m, sizes, fI_max, fII_max, pB):
    S = [list(range(sum(sizes[:i]), sum(sizes[:i + 1]))) for i in range(m + 1)]
    stratum = {k: i for i in range(m + 1) for k in S[i]}
    N = sum(sizes)
    typeI = {k: [] for k in range(N)}
    typeII = {k: [] for k in range(N)}
    for i in range(1, m + 1):
        for k in S[i]:
            for _ in range(rng.integers(1, fI_max + 1)):
                if rng.random() < pB:
                    typeI[k].append((int(rng.choice(S[i])), "B"))
                else:
                    typeI[k].append((int(rng.choice(S[i - 1])), "A"))
    for i in range(1, m):
        for k in S[i]:
            for _ in range(rng.integers(0, fII_max + 1)):
                typeII[k].append((int(rng.choice(S[i + 1])), "B"))
    # guarantee b_A > 0 on S_0..S_{m-1} and b_B > 0 on S_1..S_m (so LB > 0, cycling exercised)
    for i in range(0, m):
        for k in S[i]:
            if not any(t == k and c == "A" for src in S[i + 1] for t, c in typeI[src]):
                typeI[int(rng.choice(S[i + 1]))].append((k, "A"))
    for i in range(1, m + 1):
        for k in S[i]:
            if not any(t == k for src in S[i] for t, c in typeI[src] if c == "B") and \
                    not any(t == k for src in S[i - 1] for t, _ in typeII[src]):
                typeI[int(rng.choice(S[i]))].append((k, "B"))
    return S, stratum, typeI, typeII, N


@np.errstate(divide="ignore", invalid="ignore")
def run(rng):
    m = int(rng.integers(2, 5))
    sizes = [int(rng.integers(2, 6)) for _ in range(m + 1)]
    S, st, tI, tII, N = instance(rng, m, sizes, 6, 3, 0.35)
    fI = {k: len(tI[k]) for k in range(N)}
    fII = {k: len(tII[k]) for k in range(N)}
    bA, bB = np.zeros(N), np.zeros(N)
    for k in range(N):
        for t, c in tI[k]:
            (bA if c == "A" else bB)[t] += 1
        for t, _ in tII[k]:
            bB[t] += 1
    UBI = {i: max(fI[k] for k in S[i]) + int(rng.integers(0, 2)) for i in range(1, m + 1)}
    UBII = {i: (max(fII[k] for k in S[i]) if i < m and i > 0 else 0) for i in range(m + 1)}
    LBA = {i: min(bA[k] for k in S[i]) for i in range(m)}
    LBB = {i: min(bB[k] for k in S[i]) for i in range(1, m + 1)}
    # Lemma 7 procedure with constant eps; increase eps until rho_I + rho_II <= 1
    for eps in np.linspace(0.0, 0.95, 96):
        rhoI = {i: (1 - eps if i >= 1 else 0.0) for i in range(m + 1)}
        x = {m: 1.0 / (1 - rhoI[m] * LBB[m] / UBI[m])}
        for j in range(m - 1, 0, -1):
            x[j] = (1 + x[j + 1] * rhoI[j + 1] * LBA[j] / UBI[j + 1]) / (1 - rhoI[j] * LBB[j] / UBI[j])
        x[0] = 1 + x[1] * rhoI[1] * LBA[0] / UBI[1]
        rhoII = {j: (rhoI[j + 1] * x[j + 1] / x[j] * UBII[j] / UBI[j + 1] if (UBII[j] and j >= 1) else 0.0)
                 for j in range(m)}
        rhoII[m] = 0.0
        if all(rhoI[i] + rhoII[i] <= 1 + 1e-12 for i in range(m + 1)):
            break
    else:
        return None
    Q = np.zeros((N, N))
    for k in range(N):
        i = st[k]
        if i == 0:
            continue
        for t, c in tI[k]:
            acc = (LBA[st[t]] / bA[t]) if c == "A" else (LBB[st[t]] / bB[t])
            Q[k, t] += rhoI[i] / UBI[i] * acc
        if UBII[i]:
            for t, _ in tII[k]:
                Q[k, t] += rhoII[i] / UBII[i] * LBB[st[t]] / bB[t]
    Phi = N - 0
    pi0 = np.full(N, 1.0 / Phi)
    sigma = np.linalg.solve((np.eye(N) - Q).T, pi0)
    spread = max(np.ptp([sigma[k] for k in S[i]]) / np.mean([sigma[k] for k in S[i]]) for i in range(m + 1))
    success = sum(sigma[k] for k in S[0])
    # Lemma S3 bound
    fIA = {i: np.mean([sum(1 for _, c in tI[k] if c == "A") for k in S[i]]) for i in range(1, m + 1)}
    bAbar = {i: np.mean([bA[k] for k in S[i]]) for i in range(m)}
    best = 0.0
    for J in range(m + 1):
        prod = len(S[J]) / Phi
        for j in range(J):
            beta = rhoI[j] * LBB[j] / UBI[j] if j >= 1 else 0.0
            prod *= rhoI[j + 1] * (LBA[j] / bAbar[j]) * (fIA[j + 1] / UBI[j + 1]) / (1 - beta)
        best = max(best, prod)
    return spread, success, best, eps


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = np.random.default_rng(7)
    worst_spread, viol, done = 0.0, 0, 0
    min_ratio = np.inf
    for _ in range(trials):
        r = run(rng)
        if r is None:
            continue
        spread, success, best, eps = r
        done += 1
        worst_spread = max(worst_spread, spread)
        if best > success + 1e-12:
            viol += 1
        min_ratio = min(min_ratio, success / best if best > 0 else np.inf)
    print(f"instances {done}: max relative spread of visits within strata {worst_spread:.2e}; "
          f"Lemma S3 violations {viol}; min success/bound {min_ratio:.4f}")


if __name__ == "__main__":
    main()
