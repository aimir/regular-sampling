"""Lemma B-SPLIT (notes/pc_c3_proof.md III.2): the completed inverse count B (Lemma B-range'') splits as
    B = Phi0(sigma) + 2*Q4(y) + R(y),
where
  Phi0 depends only on the stratum coordinates (n, d, j, t, w, q, Tri),
  Q4  := sum_{u != w} c~_uw (c~_uw - 1) >= 0, with c~ := M^2 (multiplicity-weighted codegree),
  R   := -11 X + 8 (S1 - 6(d-1) Tri) - 4 (S2 - 6 Tri), where
         X  := 36 sum t_x^2 + 144 sum w_x^2 + 24 sum k_x t_x + 48 sum k_x w_x + 144 sum t_x w_x,
         S1 := sum_{u,v,x} M_uv (d - M_uv) M_ux M_xv,   S2 := sum_{u,w,x} M_uw M_ux^2 M_xw,
and the deterministic bounds
  0 <= Q4 <= (m d - 1) F,
  |R| <= Rbar := 11 Xmax + 48 m^3 d^2 (j + t + w) + 24 m^4 d (j + t + w),
  Xmax := 2t (36 d/3 + 24 d/2 + 144 d/4) + 2w (144 d/4 + 48 d/2 + 144 d/3).
Here k_x, t_x, w_x are the numbers of doubles, triples and quadruples at x, q := sum_x C(k_x, 2), Tri := number of
triangles of the underlying simple graph, F := sum_v (d^2 - sigma_v) = n d^2 - n d - 4j - 12t - 24w, and m is the
maximum multiplicity.  Checked exactly against Lemma B-range'' (itself checked against brute force) on random
loopless multigraphs from the configuration model with multiplicities up to 4."""
import sys
import random
from math import comb
import numpy as np
sys.path.insert(0, ".")
from experiments.b_range_general import B_general


def stats(M):
    n = len(M)
    d = int(M[0].sum())
    iu = np.triu_indices(n, 1)
    mu = M[iu]
    e1 = int((mu == 1).sum()); j = int((mu == 2).sum()); t = int((mu == 3).sum()); w = int((mu == 4).sum())
    k = (M == 2).sum(axis=1); tx = (M == 3).sum(axis=1); wx = (M == 4).sum(axis=1)
    q = int(sum(comb(int(a), 2) for a in k))
    A = (M > 0).astype(np.int64)
    Tri = int(np.trace(A @ A @ A)) // 6
    return n, d, e1, j, t, w, k, tx, wx, q, Tri


def phi0(n, d, e1, j, t, w, q, Tri):
    F = n * d * d - n * d - 4 * j - 12 * t - 24 * w
    Sz = 4 * j + 12 * t + 24 * w
    Sk2 = 2 * q + 2 * j
    T2 = -9 * (n * (d * d - d) ** 2 - 2 * (d * d - d) * Sz + 4 * Sk2)
    T3a = 16 * (e1 * (d - 1) ** 2 + 4 * j * (d - 2) ** 2 + 9 * t * (d - 3) ** 2 + 16 * w * (d - 4) ** 2)
    T5a = -2 * (n * d * d + 2 * d * Sz + 4 * Sk2) + 4 * (e1 + 16 * j + 81 * t + 256 * w)
    return F * F + T2 + T3a + 48 * (d - 1) * Tri + 2 * F + T5a - 24 * Tri, F


def split(M):
    M = M.astype(np.int64)
    n, d, e1, j, t, w, k, tx, wx, q, Tri = stats(M)
    P, F = phi0(n, d, e1, j, t, w, q, Tri)
    C = M @ M
    off = ~np.eye(n, dtype=bool)
    Q4 = int((C * (C - 1))[off].sum())
    X = int(36 * (tx ** 2).sum() + 144 * (wx ** 2).sum() + 24 * (k * tx).sum() + 48 * (k * wx).sum()
            + 144 * (tx * wx).sum())
    S1 = int((M * (d - M) * C).sum())
    S2 = int((M * ((M * M) @ M)).sum())
    R = -11 * X + 8 * (S1 - 6 * (d - 1) * Tri) - 4 * (S2 - 6 * Tri)
    m = int(M.max())
    Xmax = 2 * t * (36 * d / 3 + 24 * d / 2 + 144 * d / 4) + 2 * w * (144 * d / 4 + 48 * d / 2 + 144 * d / 3)
    Rbar = 11 * Xmax + 48 * m ** 3 * d * d * (j + t + w) + 24 * m ** 4 * d * (j + t + w)
    return dict(B=B_general(M), Phi0=P, Q4=Q4, R=R, F=F, m=m, d=d, Rbar=Rbar, X=X, Xmax=Xmax)


def random_multigraph(n, d, rng, maxmult=4):
    while True:
        pts = list(range(n * d))
        rng.shuffle(pts)
        M = np.zeros((n, n), dtype=np.int64)
        ok = True
        for a in range(0, n * d, 2):
            u, v = pts[a] // d, pts[a + 1] // d
            if u == v:
                ok = False
                break
            M[u, v] += 1
            M[v, u] += 1
        if ok and M.max() <= maxmult:
            return M


def planted(n, d, rng):
    """Random multigraph with planted doubles/triples/quadruples clustered at few vertices."""
    for _ in range(200):
        M = random_multigraph(n, d, rng)
        # cluster multi-edges: merge pairs u-v, u-x into larger multiplicities via simple swaps
        for _ in range(rng.randint(0, 3 * n)):
            u, v, x, y = rng.sample(range(n), 4)
            if M[u, v] >= 1 and M[x, y] >= 1 and M[u, v] < 4 and M[x, y] >= 1 and M[u, x] >= 1 and M[v, y] >= 1:
                # switch (u x)(v y) -> (u v)(x y): raises M[u,v], M[x,y]
                M[u, x] -= 1; M[x, u] -= 1; M[v, y] -= 1; M[y, v] -= 1
                M[u, v] += 1; M[v, u] += 1; M[x, y] += 1; M[y, x] += 1
                if M.max() > 4:
                    M[u, x] += 1; M[x, u] += 1; M[v, y] += 1; M[y, v] += 1
                    M[u, v] -= 1; M[v, u] -= 1; M[x, y] -= 1; M[y, x] -= 1
        return M


def run(seed=11, cases=((8, 4), (10, 5), (12, 6), (14, 6), (16, 8), (20, 7)), reps=6):
    rng = random.Random(seed)
    worst_ratio = 0.0
    worst_q4 = 0.0
    cnt = 0
    for n, d in cases:
        for r in range(reps):
            M = planted(n, d, rng) if r % 2 else random_multigraph(n, d, rng)
            s = split(M)
            assert s["B"] == s["Phi0"] + 2 * s["Q4"] + s["R"], (n, d, s)
            assert 0 <= s["Q4"] <= (s["m"] * s["d"] - 1) * s["F"]
            assert abs(s["R"]) <= s["Rbar"] + 1e-9 and s["X"] <= s["Xmax"] + 1e-9
            if s["Rbar"] > 0:
                worst_ratio = max(worst_ratio, abs(s["R"]) / s["Rbar"])
            worst_q4 = max(worst_q4, s["Q4"] / max(1, (s["m"] * s["d"] - 1) * s["F"]))
            cnt += 1
    return cnt, worst_ratio, worst_q4


if __name__ == "__main__":
    for seed, cases, reps in ((11, ((8, 4), (10, 5), (12, 6), (14, 6), (16, 8), (20, 7)), 6),
                              (5, ((7, 6), (8, 6), (9, 6), (8, 7)), 12)):
        cnt, wr, wq = run(seed, cases, reps)
        print(f"seed {seed}: B = Phi0 + 2 Q4 + R exactly on {cnt} multigraphs (multiplicities <= 4); "
              f"max |R|/Rbar = {wr:.3f}; max Q4/((md-1)F) = {wq:.3f}")
