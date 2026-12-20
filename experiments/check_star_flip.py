"""Sanity check for Lemma SF / Theorem SR-perp (notes section 8.13). For g = (x_za - x_zb) * phi(k),
a, b in the same degree class C (z not in C... any class), theta = {a,b}, t = |T_theta|:
  (i)  sum_{u != z} |E_u g|^2            <= |E_a g|^2 + |E_b g|^2 + E[g^2/(t-1)]  <= 2|g|^2 + E[g^2/(t-1)]
  (ii) sum_{w != z,a,b} |R_{zw} g|^2     >= E[g^2 t/2]
Random phi; reports the worst slack of each over all sequences (n <= NMAX, <= MAX states).
Usage: python experiments/check_star_flip.py NMIN NMAX MAX
"""
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from regsamp.chains import BlockOp, StateSpace, group_labels  # noqa: E402
from regsamp.enumerate import graphical_sequences, pair_list, pidx, realizations  # noqa: E402

rng = np.random.default_rng(1)


def mask(n, pairs):
    m = 0
    for a, b in pairs:
        m |= 1 << pidx(n, a, b)
    return m


def main():
    nmin, nmax, maxs = map(int, sys.argv[1:4])
    worst = {"i": (9, None), "ii": (9, None)}
    for n in range(nmin, nmax + 1):
        for seq in graphical_sequences(n):
            reals = realizations(seq)
            N = len(reals)
            if N < 2 or N > maxs:
                continue
            S_ = StateSpace(reals)
            P = pair_list(n)
            x = lambda u, v: np.array([s >> pidx(n, u, v) & 1 for s in reals], float)
            nbz = lambda z: [frozenset(w for w in range(n) if w != z and s >> pidx(n, z, w) & 1)
                             for s in reals]
            Eop = {}

            def E_off(th):
                if th not in Eop:
                    Eop[th] = BlockOp(group_labels(S_, mask(n, [p for p in P if not set(p) & set(th)])))
                return Eop[th]

            def E_row(u):
                return BlockOp(group_labels(S_, mask(n, [p for p in P if u in p])))

            for z in range(n):
                classes = sorted({seq[v] for v in range(n) if v != z})
                C = {c: [v for v in range(n) if v != z and seq[v] == c] for c in classes}
                kv = [tuple(len(nz & set(C[c])) for c in classes) for nz in nbz(z)]
                keys = {k: i for i, k in enumerate(sorted(set(kv)))}
                for c in classes:
                    for a, b in combinations(C[c], 2):
                        phi = rng.standard_normal(len(keys))
                        g = (x(z, a) - x(z, b)) * np.array([phi[keys[k]] for k in kv])
                        if np.allclose(g, 0):
                            continue
                        T = sum(((x(v, a) + x(v, b)) == 1).astype(float)
                                for v in range(n) if v not in (a, b))
                        g2 = g * g
                        tm = np.where(T > 1, T - 1, 1.0)
                        lhs = sum(np.mean(E_row(u).apply(g) ** 2) for u in range(n) if u != z)
                        rhs = 2 * np.mean(g2) + np.mean(g2 / tm)
                        s1 = (rhs - lhs) / np.mean(g2)
                        star = sum(np.mean((g - E_off(tuple(sorted((z, w)))).apply(g)) ** 2)
                                   for w in range(n) if w not in (z, a, b))
                        s2 = (star - np.mean(g2 * T / 2)) / np.mean(g2)
                        for key, v in (("i", s1), ("ii", s2)):
                            if v < worst[key][0]:
                                worst[key] = (round(float(v), 6), ("".join(map(str, seq)), z, a, b))
        print(f"n<={n}: {worst}", flush=True)


if __name__ == "__main__":
    main()
