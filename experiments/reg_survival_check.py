"""Check Lemma S1 / S3 (notes §9.3) on tiny exact instances: exact phase success probability vs
the lower bound max_J (|S_J|/|Phi|) * prod_{j<J} (fbar_A(j+1)/UB(j+1)) * (LB_A(j)/bbar_A(j)) / (1-beta_j).
Usage: python experiments/reg_survival_check.py n d
"""
import sys
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.reg_framework import Space, d_switchings, loop_switchings, run_phase  # noqa: E402

n, d = map(int, sys.argv[1:3])
S = Space(n, d)
st = [S.stats(k) for k in range(len(S.P))]
for name, strat, fn in [
    ("phase 1", lambda k: st[k][0] if st[k][1] == 0 and st[k][3] == 0 else None, loop_switchings),
    ("phase 3", lambda k: st[k][2] if st[k][0] == 0 and st[k][1] == 0 and st[k][3] == 0 else None, d_switchings),
]:
    states = [k for k in range(len(S.P)) if strat(k) is not None]
    Phi = len(states)
    start = {k: 1.0 / Phi for k in states}
    exit_mass, UB, LB, *_ = run_phase(S, start, strat, fn)
    success = sum(exit_mass.values())
    by = defaultdict(list)
    for k in states:
        by[strat(k)].append(k)
    fA = Counter(); fB = Counter(); bA = Counter(); bB = Counter()
    for k in states:
        if strat(k) > 0:
            for t, cl in fn(S, k):
                (fA if cl == "A" else fB)[k] += 1
                (bA if cl == "A" else bB)[t] += 1
    m = max(by)
    best = 0.0
    for J in range(m + 1):
        prod = len(by[J]) / Phi
        ok = True
        for j in range(J):
            if UB.get(j + 1, 0) == 0 or not by.get(j):
                ok = False; break
            fbar = np.mean([fA[k] for k in by[j + 1]])
            bbar = np.mean([bA[k] for k in by[j]])
            beta = LB[(j, "B")] / UB[j + 1] if UB.get(j, 0) else 0.0
            prod *= (fbar / UB[j + 1]) * (LB[(j, "A")] / bbar if bbar else 0) / (1 - beta)
        if ok:
            best = max(best, prod)
    print(f"n={n} d={d} {name}: exact success {success:.6f}  Lemma-S bound {best:.6f}  holds={best <= success + 1e-12}")
