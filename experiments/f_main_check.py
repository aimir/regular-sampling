"""D-typed forward count, D = empty (notes/exact_sampling.md §31, Lemma F-main):
choose an oriented pair of a double u1v1 (4 per double), then two oriented SINGLE pairs avoiding u1, v1,
six distinct vertices.  For each double,
 C = A_s^2 - 4[ sum_x s_x^2 - s_u^2 - s_v^2 - 2(sum_{x~u} s_x + sum_{x~v} s_x) + s_u + s_v + 2 c_s(u,v) ] + 2 A_s,
 A_s = 2(nd/2 - 2j - s_u - s_v), s_x = d - 2k_x, ~ = single-edge adjacency, c_s = single-edge codegree.
f_main = 4 * sum_doubles C."""
import sys, random
import numpy as np
sys.path.insert(0, ".")
from experiments.f_free_check import random_pairing

def f_main_enum(mate, n, d):
    v = lambda p: p // d
    M = np.zeros((n, n), dtype=np.int64)
    for p in range(n * d):
        M[v(p), v(mate[p])] += 1
    single = [(p, mate[p]) for p in range(n * d) if M[v(p), v(mate[p])] == 1]
    cnt = 0
    for p1 in range(n * d):
        a, b = v(p1), v(mate[p1])
        if M[a, b] != 2:
            continue
        for P in single:
            for Q in single:
                if len({a, b, v(P[0]), v(P[1]), v(Q[0]), v(Q[1])}) == 6:
                    cnt += 1
    return cnt, M

def f_main_formula(M, n, d):
    k = (M == 2).sum(axis=1); j = int(k.sum()) // 2
    S = (M == 1).astype(np.int64); s = S.sum(axis=1)
    tot = 0
    for u in range(n):
        for w in range(u + 1, n):
            if M[u, w] != 2:
                continue
            As = 2 * (n * d // 2 - 2 * j - s[u] - s[w])
            nb = int(S[u] @ s + S[w] @ s)
            cs = int(S[u] @ S[w])
            C = As * As - 4 * (int((s ** 2).sum()) - s[u] ** 2 - s[w] ** 2 - 2 * nb + s[u] + s[w] + 2 * cs) + 2 * As
            tot += 4 * C
    return tot

if __name__ == "__main__":
    rng = random.Random(12)
    for (n, d) in [(10, 3), (9, 4), (12, 4), (12, 5)]:
        for _ in range(3):
            mate, _ = random_pairing(n, d, rng)
            fe, M = f_main_enum(mate, n, d)
            assert fe == f_main_formula(M, n, d), (n, d, fe, f_main_formula(M, n, d))
        print(f"n={n} d={d}: f_main enumeration == formula (3 pairings)")
