"""Lemma F-multi (notes/exact_sampling.md §52): forward count of 'remove 2 pairs of a multiplicity-m edge
plus two further oriented pairs (six distinct vertices)' is sum over such edges of 2 m (m-1) C(u,v),
C = A^2 - sum_{x not in {u,v}} a_x^2 + sum_{x<y not in {u,v}} (2 M_xy)^2, A = 2(nd/2 - (2d - M_uv)),
a_x = 2(d - M_xu - M_xv).  Checked for m = 4 (quadruples)."""
import random
import numpy as np

def random_pairing_mult(n, d, mult, rng, tries=200000):
    for _ in range(tries):
        pts = list(range(n * d)); rng.shuffle(pts)
        mate = [0] * (n * d)
        for a, b in zip(pts[::2], pts[1::2]):
            mate[a], mate[b] = b, a
        M = np.zeros((n, n), dtype=np.int64); ok = True
        for p in range(n * d):
            q = mate[p]
            if p < q:
                if p // d == q // d:
                    ok = False; break
                M[p // d, q // d] += 1; M[q // d, p // d] += 1
        if ok and M.max() == mult:
            return mate, M
    raise RuntimeError("no sample")

def f_enum(mate, n, d, mult):
    v = lambda p: p // d
    M = np.zeros((n, n), dtype=np.int64)
    for p in range(n * d):
        M[v(p), v(mate[p])] += 1
    allp = [(p, mate[p]) for p in range(n * d)]
    cnt = 0
    for p1 in range(n * d):
        u, w = v(p1), v(mate[p1])
        if M[u, w] != mult:
            continue
        for p3 in [p for p in range(n * d) if v(p) == u and v(mate[p]) == w and p != p1]:
            for P in allp:
                for Q in allp:
                    if len({u, w, v(P[0]), v(P[1]), v(Q[0]), v(Q[1])}) == 6:
                        cnt += 1
    return cnt, M

def f_formula(M, n, d, mult):
    tot = 0
    for u in range(n):
        for w in range(u + 1, n):
            if M[u, w] != mult:
                continue
            A = 2 * (n * d // 2 - (2 * d - M[u, w]))
            mask = np.ones(n, dtype=bool); mask[[u, w]] = False
            a = 2 * (d - M[:, u] - M[:, w])
            sb = sum((2 * M[x, y]) ** 2 for x in range(n) for y in range(x + 1, n) if mask[x] and mask[y])
            tot += 2 * mult * (mult - 1) * (A * A - int((a[mask] ** 2).sum()) + sb)
    return tot

if __name__ == "__main__":
    rng = random.Random(81)
    for (n, d) in [(7, 4), (8, 5)]:
        for _ in range(2):
            mate, _ = random_pairing_mult(n, d, 4, rng)
            fe, M = f_enum(mate, n, d, 4)
            assert fe == f_formula(M, n, d, 4), (n, d)
        print(f"n={n} d={d}: quadruple-part forward count enumeration == formula (2 pairings)")
