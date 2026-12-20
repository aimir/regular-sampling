"""Phase 0 switchings of REG+ (notes/exact_sampling.md §9.6): removal of double loops (0a) and of
quadruple edges (0b). Forward switchings, reverse switchings, and the explicit UB/LB bounds.
A pairing is a tuple `mate`; point p lies in vertex p // d."""
from collections import Counter
from itertools import permutations


def vert(p, d):
    return p // d


def mult(P, d):
    c = Counter()
    for p, q in enumerate(P):
        if p < q:
            c[tuple(sorted((p // d, q // d)))] += 1
    return c


def defect_points(P, d, c):
    return {p for p, q in enumerate(P) if c[tuple(sorted((p // d, q // d)))] != 1 or p // d == q // d}


def single_pairs(P, d, c):
    """Ordered single non-loop pairs (a, b)."""
    return [(a, b) for a, b in enumerate(P) if a // d != b // d and c[tuple(sorted((a // d, b // d)))] == 1]


def apply(P, remove, add):
    m = list(P)
    for p, q in remove:
        m[p] = m[q] = -1
    for p, q in add:
        m[p], m[q] = q, p
    return tuple(m)


def adj(c, x, y):
    return c.get(tuple(sorted((x, y))), 0) > 0


# ---------------------------------------------------------------- phase 0a: double loops
def double_loop_labellings(P, d, c):
    out = []
    for v in {k[0] for k, m in c.items() if k[0] == k[1] and m == 2}:
        loops = [(p, P[p]) for p in range(v * d, v * d + d) if P[p] // d == v and p < P[p]]
        assert len(loops) == 2
        for L1, L2 in (loops, loops[::-1]):
            for o1 in (L1, L1[::-1]):
                for o2 in (L2, L2[::-1]):
                    out.append((v, o1[0], o1[1], o2[0], o2[1]))
    return out


def forward_0a(P, d):
    c = mult(P, d)
    sp = single_pairs(P, d, c)
    res = []
    for (v, p1, p2, p3, p4) in double_loop_labellings(P, d, c):
        for x in sp:
            for y in sp:
                for z in sp:
                    for w in sp:
                        prs = [x, y, z, w]
                        A = [vert(a, d) for a, _ in prs]
                        B = [vert(b, d) for _, b in prs]
                        if len({v, *A, *B}) != 9:
                            continue
                        if any(adj(c, v, a) for a in A) or adj(c, B[0], B[1]) or adj(c, B[2], B[3]):
                            continue
                        Q = apply(P, [(p1, p2), (p3, p4)] + prs,
                                  [(p1, x[0]), (p2, y[0]), (p3, z[0]), (p4, w[0]), (x[1], y[1]), (z[1], w[1])])
                        res.append(Q)
    return res


def reverse_0a_count(Q, d, n):
    """b(Q): reverse switchings producing a pairing with one more double loop (validity mirrored)."""
    c = mult(Q, d)
    sp = single_pairs(Q, d, c)
    loopv = {k[0] for k, m in c.items() if k[0] == k[1]}
    cnt = 0
    for v in range(n):
        if v in loopv:
            continue
        pts = range(v * d, v * d + d)
        for ps in permutations(pts, 4):
            A = [vert(Q[p], d) for p in ps]
            if any(not (vert(Q[p], d) != v and c[tuple(sorted((v, vert(Q[p], d))))] == 1) for p in ps):
                continue
            if len(set(A)) != 4:
                continue
            for (b1, b2) in sp:
                for (b3, b4) in sp:
                    B = [vert(b, d) for b in (b1, b2, b3, b4)]
                    if len({v, *A, *B}) != 9:
                        continue
                    # new edges a_j - b_j must not already exist
                    if any(adj(c, A[j], B[j]) for j in range(4)):
                        continue
                    cnt += 1
    return cnt


def UB_0a(i, n, d):
    return 8 * i * (n * d) ** 4


def LB_0a(n, d, pi_max, B_L):
    M1 = n * d
    M4 = n * d * (d - 1) * (d - 2) * (d - 3)
    X = 4 * pi_max * d ** 3 * M1 ** 2 + 2 * pi_max * M4 * M1 + 36 * d * M4 * M1 + 4 * d * d * M4 * M1 \
        + B_L * d ** 4 * M1 ** 2
    return M4 * M1 ** 2 - X


def reverse_0a_choices(Q, d, n):
    """Yield (P, forward-label) for each reverse-valid choice; P is the pre-image pairing."""
    c = mult(Q, d)
    sp = single_pairs(Q, d, c)
    loopv = {k[0] for k, m in c.items() if k[0] == k[1]}
    for v in range(n):
        if v in loopv:
            continue
        for ps in permutations(range(v * d, v * d + d), 4):
            A = [vert(Q[p], d) for p in ps]
            if any(not (A[j] != v and c[tuple(sorted((v, A[j])))] == 1) for j in range(4)) or len(set(A)) != 4:
                continue
            for (b1, b2) in sp:
                for (b3, b4) in sp:
                    B = [vert(b, d) for b in (b1, b2, b3, b4)]
                    if len({v, *A, *B}) != 9 or any(adj(c, A[j], B[j]) for j in range(4)):
                        continue
                    a = [Q[p] for p in ps]
                    P = apply(Q, [(ps[j], a[j]) for j in range(4)] + [(b1, b2), (b3, b4)],
                              [(ps[0], ps[1]), (ps[2], ps[3]), (a[0], b1), (a[1], b2), (a[2], b3), (a[3], b4)])
                    yield P, (v, ps, (a[0], b1), (a[1], b2), (a[2], b3), (a[3], b4))


# ---------------------------------------------------------------- phase 0b: quadruple edges
def forward_0b_try(P, d, lab, prs):
    """lab = (u, v, [(u_k, v_k)]*4) a labelled quadruple edge; prs = 4 ordered pairs (a_j, b_j).
    Returns the image or None if invalid."""
    c = mult(P, d)
    u, v, uv = lab
    if any(not (vert(a, d) != vert(b, d) and c[tuple(sorted((vert(a, d), vert(b, d))))] == 1) for a, b in prs):
        return None
    A = [vert(a, d) for a, _ in prs]
    B = [vert(b, d) for _, b in prs]
    if len({u, v, *A, *B}) != 10:
        return None
    if any(adj(c, u, x) for x in A) or any(adj(c, v, y) for y in B):
        return None
    return apply(P, list(uv) + list(prs), [(uv[j][0], prs[j][0]) for j in range(4)] + [(uv[j][1], prs[j][1]) for j in range(4)])


def reverse_0b_valid(Q, d, u, v, us, vs):
    """Reverse choice: ordered points us at u, vs at v. Valid iff it undoes a valid forward switching."""
    c = mult(Q, d)
    A = [vert(Q[p], d) for p in us]
    B = [vert(Q[p], d) for p in vs]
    if any(not (A[j] != u and c[tuple(sorted((u, A[j])))] == 1) for j in range(4)):
        return False
    if any(not (B[j] != v and c[tuple(sorted((v, B[j])))] == 1) for j in range(4)):
        return False
    if len({u, v, *A, *B}) != 10 or adj(c, u, v):
        return False
    return not any(adj(c, A[j], B[j]) for j in range(4))


def reverse_0b_count(Q, d, n):
    cnt = 0
    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            for us in permutations(range(u * d, u * d + d), 4):
                for vs in permutations(range(v * d, v * d + d), 4):
                    cnt += reverse_0b_valid(Q, d, u, v, us, vs)
    return cnt


def LB_0b(n, d, pi_max):
    M4 = n * d * (d - 1) * (d - 2) * (d - 3)
    return M4 * M4 - M4 * (8 * pi_max * d ** 3 + 5 * d ** 4 + 25 * d ** 5)
