"""Lemma F-jump (notes/exact_sampling.md §34): forward count of jump moves (|D| = 1) from x:
oriented pair of a double u1v1 (4 per double), then two further oriented pairs avoiding u1, v1, six distinct
vertices, exactly one of which is a half of a double (the other single).  For each double uv:
  C_J = 2 [ D_s A_s - sum_x aD_x aS_x ],
  D_s = 4(j - k_u - k_v + 1)  (oriented double-halves avoiding u, v),
  A_s = 2(nd/2 - 2j - s_u - s_v),
  aD_x = 4(k_x - Dbl_xu - Dbl_xv),  aS_x = 2(s_x - S_xu - S_xv)   (x not in {u, v}).
f_jump = 4 sum_doubles C_J."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.f_free_check import random_pairing

def f_jump_enum(mate, n, d):
    v = lambda p: p // d
    M = np.zeros((n, n), dtype=np.int64)
    for p in range(n * d):
        M[v(p), v(mate[p])] += 1
    allp = [(p, mate[p]) for p in range(n * d)]
    cnt = 0
    for p1 in range(n * d):
        a, b = v(p1), v(mate[p1])
        if M[a, b] != 2:
            continue
        for P in allp:
            for Q in allp:
                if len({a, b, v(P[0]), v(P[1]), v(Q[0]), v(Q[1])}) != 6:
                    continue
                mP, mQ = M[v(P[0]), v(P[1])], M[v(Q[0]), v(Q[1])]
                if int(mP == 2) + int(mQ == 2) == 1:   # int(): numpy bool + bool is OR
                    cnt += 1
    return cnt, M

def f_jump_formula(M, n, d):
    k = (M == 2).sum(axis=1); j = int(k.sum()) // 2
    S = (M == 1).astype(np.int64); Dm = (M == 2).astype(np.int64); s = S.sum(axis=1)
    tot = 0
    for u in range(n):
        for w in range(u + 1, n):
            if M[u, w] != 2:
                continue
            Ds = 4 * (j - k[u] - k[w] + 1)
            As = 2 * (n * d // 2 - 2 * j - s[u] - s[w])
            mask = np.ones(n, dtype=bool); mask[[u, w]] = False
            aD = 4 * (k - Dm[u] - Dm[w]); aS = 2 * (s - S[u] - S[w])
            CJ = 2 * (Ds * As - int((aD * aS)[mask].sum()))
            tot += 4 * CJ
    return tot

if __name__ == "__main__":
    rng = random.Random(31)
    for (n, d) in [(10, 3), (9, 4), (12, 4), (12, 5)]:
        for _ in range(3):
            mate, _ = random_pairing(n, d, rng)
            fe, M = f_jump_enum(mate, n, d)
            assert fe == f_jump_formula(M, n, d), (n, d, fe, f_jump_formula(M, n, d))
        print(f"n={n} d={d}: f_jump enumeration == formula (3 pairings)")
