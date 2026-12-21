"""Lemma F-free (notes/exact_sampling.md §27): forward count of the completed d-switching family from a
pairing x with no loops and multiplicities <= 2 (j doubles, q = sum C(k_v,2)):
  f(x) = 4j [A^2 - 4(n-2)d^2 + 16d(d-2) - 16d + 48 + 2nd + 8j] - 64(2j+2q) - 32 sum_{doubles uv} (M^2)_{uv},
  A = nd - 4d + 4.  Checked by direct enumeration on random pairings."""
import random
import numpy as np

def random_pairing(n, d, rng):
    while True:
        pts = list(range(n * d)); rng.shuffle(pts)
        mate = [0] * (n * d)
        for a, b in zip(pts[::2], pts[1::2]):
            mate[a], mate[b] = b, a
        M = np.zeros((n, n), dtype=np.int64)
        ok = True
        for p in range(n * d):
            q = mate[p]
            if p < q:
                if p // d == q // d:
                    ok = False; break
                M[p // d, q // d] += 1; M[q // d, p // d] += 1
        if ok and M.max() <= 2 and (M == 2).any():
            return mate, M

def f_enum(mate, n, d):
    v = lambda p: p // d
    M = np.zeros((n, n), dtype=np.int64)
    for p in range(n * d):
        M[v(p), v(mate[p])] += 1
    oriented = [(p, mate[p]) for p in range(n * d)]
    cnt = 0
    for (p1, p2) in oriented:
        a, b = v(p1), v(p2)
        if M[a, b] != 2:
            continue
        # (p1,p2) one oriented pair of the double u1=a, v1=b; the other pair (p3,p4) is determined
        for (p5, p6) in oriented:
            for (p7, p8) in oriented:
                vs = {a, b, v(p5), v(p6), v(p7), v(p8)}
                if len(vs) == 6:
                    cnt += 1
    return cnt, M

def f_formula(M, n, d):
    k = (M == 2).sum(axis=1)
    j = int(k.sum()) // 2
    q = int((k * (k - 1) // 2).sum())
    A = n * d - 4 * d + 4
    M2 = M @ M
    S = int(sum(M2[u, w] for u in range(n) for w in range(u + 1, n) if M[u, w] == 2))
    return 4 * j * (A * A - 4 * (n - 2) * d * d + 16 * d * (d - 2) - 16 * d + 48 + 2 * n * d + 8 * j) \
        - 64 * (2 * j + 2 * q) - 32 * S, j, q, S

if __name__ == "__main__":
    rng = random.Random(3)
    for (n, d) in [(10, 3), (9, 4), (12, 3), (12, 5)]:
        for _ in range(3):
            mate, _ = random_pairing(n, d, rng)
            fe, M = f_enum(mate, n, d)
            ff, j, q, S = f_formula(M, n, d)
            assert fe == ff, (n, d, fe, ff)
        print(f"n={n} d={d}: f enumeration == formula (3 pairings; last j={j}, q={q}, codeg-sum={S})")
