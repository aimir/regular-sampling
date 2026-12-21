"""Lemma F-loop (notes/exact_sampling.md §37): completed loop-switching forward count.
Move: an oriented pair (p1,p2) forming a loop at v1 (2 per loop pair), then two oriented NON-loop pairs
P=(p3,p4), Q=(p5,p6) with v1, v(p3), v(p4), v(p5), v(p6) distinct.  Per oriented loop at v:
  C = A^2 - sum_{x != v} a_x^2 + sum_{x<y, x,y != v} (2 M_xy)^2,
  A = 2(N1 - (d - 2 l_v)),  N1 = nd/2 - Ltot (non-loop pairs),  a_x = 2(d - 2 l_x - M_xv),
where l_x = number of loop pairs at x, M = non-loop multiplicity matrix.  f_loop = sum_v 2 l_v C(v)."""
import random
import numpy as np

def random_pairing_loops(n, d, rng, maxmult=3):
    while True:
        pts = list(range(n * d)); rng.shuffle(pts)
        mate = [0] * (n * d)
        for a, b in zip(pts[::2], pts[1::2]):
            mate[a], mate[b] = b, a
        M = np.zeros((n, n), dtype=np.int64); l = np.zeros(n, dtype=np.int64)
        for p in range(n * d):
            q = mate[p]
            if p < q:
                if p // d == q // d:
                    l[p // d] += 1
                else:
                    M[p // d, q // d] += 1; M[q // d, p // d] += 1
        if l.sum() > 0 and M.max() <= maxmult:
            return mate, M, l

def f_loop_enum(mate, n, d):
    v = lambda p: p // d
    nonloop = [(p, mate[p]) for p in range(n * d) if v(p) != v(mate[p])]
    cnt = 0
    for p1 in range(n * d):
        if v(mate[p1]) != v(p1) or mate[p1] == p1:
            continue
        a = v(p1)
        for P in nonloop:
            for Q in nonloop:
                if len({a, v(P[0]), v(P[1]), v(Q[0]), v(Q[1])}) == 5:
                    cnt += 1
    return cnt

def f_loop_formula(M, l, n, d):
    N1 = n * d // 2 - int(l.sum())
    tot = 0
    for vtx in range(n):
        if l[vtx] == 0:
            continue
        A = 2 * (N1 - (d - 2 * l[vtx]))
        mask = np.ones(n, dtype=bool); mask[vtx] = False
        a = 2 * (d - 2 * l - M[:, vtx])
        sb = 0
        for x in range(n):
            for y in range(x + 1, n):
                if mask[x] and mask[y]:
                    sb += (2 * M[x, y]) ** 2
        C = A * A - int((a[mask] ** 2).sum()) + sb
        tot += 2 * l[vtx] * C
    return tot

if __name__ == "__main__":
    rng = random.Random(41)
    for (n, d) in [(8, 3), (10, 3), (9, 4), (12, 5)]:
        for _ in range(3):
            mate, M, l = random_pairing_loops(n, d, rng)
            fe = f_loop_enum(mate, n, d); ff = f_loop_formula(M, l, n, d)
            assert fe == ff, (n, d, fe, ff)
        print(f"n={n} d={d}: f_loop enumeration == formula (3 pairings with loops)")
