"""Lemma F-triple (notes/exact_sampling.md §39): completed triple switching (no loops present).
Move: an ordered choice of two distinct pairs (p1,p2), (p3,p4) of a triple u1v1, with p1, p3 at u1
(6 ordered pair-choices x 2 orientations = 12 per triple), then two oriented pairs P, Q avoiding u1, v1,
six distinct vertices.  Per triple: C = A^2 - sum_{x not in {u,v}} a_x^2 + sum_{x<y not in {u,v}} (2 M_xy)^2,
A = 2(nd/2 - (2d - M_uv)), a_x = 2(d - M_xu - M_xv).   f_triple = 12 sum_triples C."""
import random
import numpy as np

def random_pairing_triples(n, d, rng):
    while True:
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
        if ok and M.max() == 3:
            return mate, M

def f_triple_enum(mate, n, d):
    v = lambda p: p // d
    M = np.zeros((n, n), dtype=np.int64)
    for p in range(n * d):
        M[v(p), v(mate[p])] += 1
    allp = [(p, mate[p]) for p in range(n * d)]
    cnt = 0
    for p1 in range(n * d):
        u, w = v(p1), v(mate[p1])
        if M[u, w] != 3:
            continue
        others = [p for p in range(n * d) if v(p) == u and v(mate[p]) == w and p != p1]   # p3 choices (2)
        for p3 in others:
            for P in allp:
                for Q in allp:
                    if len({u, w, v(P[0]), v(P[1]), v(Q[0]), v(Q[1])}) == 6:
                        cnt += 1
    return cnt, M

def f_triple_formula(M, n, d):
    tot = 0
    for u in range(n):
        for w in range(u + 1, n):
            if M[u, w] != 3:
                continue
            A = 2 * (n * d // 2 - (2 * d - M[u, w]))
            mask = np.ones(n, dtype=bool); mask[[u, w]] = False
            a = 2 * (d - M[:, u] - M[:, w])
            sb = sum((2 * M[x, y]) ** 2 for x in range(n) for y in range(x + 1, n) if mask[x] and mask[y])
            tot += 12 * (A * A - int((a[mask] ** 2).sum()) + sb)
    return tot

if __name__ == "__main__":
    rng = random.Random(61)
    for (n, d) in [(8, 4), (9, 4), (10, 5)]:
        for _ in range(3):
            mate, _ = random_pairing_triples(n, d, rng)
            fe, M = f_triple_enum(mate, n, d)
            assert fe == f_triple_formula(M, n, d), (n, d, fe, f_triple_formula(M, n, d))
        print(f"n={n} d={d}: f_triple enumeration == formula (3 pairings with triples)")
