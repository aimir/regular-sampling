"""Uniformity tests against exact enumeration (tiny n).

Three kinds of check:

* `labelled_test`: chi-square of sample frequencies over ALL labelled realizations.  Most
  sensitive; needs roughly >= 5 samples per state.
* `statistic_test`: chi-square for an isomorphism-invariant statistic (triangles, 4-cycles,
  number of components, ...) against its exact distribution under the uniform law.  Works
  with far fewer samples.
* `one_step_test`: compares the empirical one-step transition law of a sampler's code with a
  row of the exact transition matrix, which validates implementations, not mixing.

`exact_distance_curve` gives the exact total-variation distance to uniform after t steps of
a chain with an explicit transition matrix: a deterministic benchmark for step budgets.
"""
from __future__ import annotations

from dataclasses import dataclass

import numpy as np
import scipy.stats as st

from .samplers import from_bitmask, to_bitmask


@dataclass
class TestResult:
    name: str
    statistic: float
    dof: int
    pvalue: float
    tv_estimate: float
    detail: dict

    def __str__(self):
        return (f"{self.name}: chi2={self.statistic:.1f} dof={self.dof} p={self.pvalue:.3g} "
                f"TV~{self.tv_estimate:.4f}")


def _chi2(obs: np.ndarray, exp_prob: np.ndarray, min_expected: float = 5.0):
    """Chi-square goodness of fit, pooling bins with small expected counts."""
    N = obs.sum()
    exp = exp_prob * N
    order = np.argsort(exp)
    o_s, e_s = obs[order].astype(float), exp[order]
    # pool from the smallest bins upward until each pooled bin has expected >= min_expected
    pooled_o, pooled_e = [], []
    acc_o = acc_e = 0.0
    for o, e in zip(o_s, e_s):
        acc_o += o
        acc_e += e
        if acc_e >= min_expected:
            pooled_o.append(acc_o)
            pooled_e.append(acc_e)
            acc_o = acc_e = 0.0
    if acc_e > 0:
        if pooled_e:
            pooled_o[-1] += acc_o
            pooled_e[-1] += acc_e
        else:
            pooled_o.append(acc_o)
            pooled_e.append(acc_e)
    pooled_o, pooled_e = np.array(pooled_o), np.array(pooled_e)
    if len(pooled_e) < 2:
        return 0.0, 0, 1.0
    stat = float(((pooled_o - pooled_e) ** 2 / pooled_e).sum())
    dof = len(pooled_e) - 1
    return stat, dof, float(st.chi2.sf(stat, dof))


def labelled_test(sample_codes: np.ndarray, states: list[int], name="labelled") -> TestResult:
    index = {s: k for k, s in enumerate(states)}
    obs = np.zeros(len(states), dtype=np.int64)
    for c in sample_codes.tolist():
        if c not in index:
            raise ValueError(f"sample {c} is not a realization of the degree sequence")
        obs[index[c]] += 1
    p = np.full(len(states), 1.0 / len(states))
    stat, dof, pv = _chi2(obs, p)
    tv = 0.5 * np.abs(obs / obs.sum() - p).sum()
    return TestResult(name, stat, dof, pv, tv, {"N_states": len(states), "samples": int(obs.sum())})


# ---------------------------------------------------------------- statistics


def triangles(adj: np.ndarray) -> np.ndarray:
    A = adj.astype(np.int64)
    return np.einsum("kij,kjl,kli->k", A, A, A) // 6


def four_cycles(adj: np.ndarray) -> np.ndarray:
    A = adj.astype(np.int64)
    A2 = A @ A
    deg = A.sum(axis=2)
    # number of 4-cycles = (tr A^4 - 2 sum deg^2 + sum deg) / 8
    trA4 = np.einsum("kij,kji->k", A2, A2)
    return (trA4 - 2 * (deg ** 2).sum(axis=1) + deg.sum(axis=1)) // 8


def components(adj: np.ndarray) -> np.ndarray:
    K, n, _ = adj.shape
    out = np.empty(K, dtype=np.int64)
    for k in range(K):
        seen = np.zeros(n, dtype=bool)
        c = 0
        for s in range(n):
            if seen[s]:
                continue
            c += 1
            stack = [s]
            seen[s] = True
            while stack:
                v = stack.pop()
                for w in np.flatnonzero(adj[k, v] & ~seen):
                    seen[w] = True
                    stack.append(w)
        out[k] = c
    return out


STATISTICS = {"triangles": triangles, "four_cycles": four_cycles, "components": components}


def statistic_test(sample_adj: np.ndarray, states: list[int], n: int, stat: str) -> TestResult:
    f = STATISTICS[stat]
    ref = f(from_bitmask(n, states))
    vals, ref_counts = np.unique(ref, return_counts=True)
    p = ref_counts / ref_counts.sum()
    s = f(sample_adj)
    obs = np.array([(s == v).sum() for v in vals])
    if (~np.isin(s, vals)).any():
        raise ValueError(f"{stat}: sample value outside the support of the uniform law")
    stat_, dof, pv = _chi2(obs, p)
    tv = 0.5 * np.abs(obs / obs.sum() - p).sum()
    return TestResult(stat, stat_, dof, pv, tv,
                      {"values": vals.tolist(), "expected": p.tolist(),
                       "observed": (obs / obs.sum()).tolist()})


def full_report(sample_adj: np.ndarray, states: list[int], n: int, labelled_min_ratio=5.0):
    res = []
    if len(sample_adj) >= labelled_min_ratio * len(states):
        res.append(labelled_test(to_bitmask(sample_adj), states))
    else:
        # still check every sample is a valid realization
        idx = set(states)
        bad = [c for c in to_bitmask(sample_adj).tolist() if c not in idx]
        if bad:
            raise ValueError(f"{len(bad)} samples are not valid realizations")
    for s in STATISTICS:
        res.append(statistic_test(sample_adj, states, n, s))
    return res


# ---------------------------------------------------------------- chain-level checks


def one_step_test(step_fn, start_code: int, P_row: dict[int, float], n: int, reps: int,
                  rng) -> TestResult:
    """Run one step of `step_fn(A0, K, rng) -> adj` from a fixed state `reps` times and
    compare with the exact transition probabilities P_row (dict code -> prob)."""
    A0 = from_bitmask(n, [start_code])[0]
    codes = to_bitmask(step_fn(A0, reps, rng))
    keys = list(P_row)
    pos = {c: k for k, c in enumerate(keys)}
    obs = np.zeros(len(keys), dtype=np.int64)
    for c in codes.tolist():
        if c not in pos:
            raise ValueError(f"step produced {c}, which has probability 0 under the exact chain")
        obs[pos[c]] += 1
    p = np.array([P_row[c] for c in keys])
    stat, dof, pv = _chi2(obs, p)
    tv = 0.5 * np.abs(obs / obs.sum() - p).sum()
    return TestResult("one-step", stat, dof, pv, tv, {"support": len(keys)})


def exact_distance_curve(P, start: int, steps: list[int]) -> dict[int, float]:
    """Exact TV distance to uniform of P^t(start, .) for t in `steps` (P sparse, symmetric)."""
    N = P.shape[0]
    x = np.zeros(N)
    x[start] = 1.0
    out = {}
    t = 0
    PT = P.T.tocsr()
    for target in sorted(steps):
        while t < target:
            x = PT @ x
            t += 1
        out[target] = 0.5 * float(np.abs(x - 1.0 / N).sum())
    return out
