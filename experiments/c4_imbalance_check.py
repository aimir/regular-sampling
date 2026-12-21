"""Sanity check of step 1 of the C4-imbalance heuristic (notes/exact_sampling.md §22).
Exact class-A inverse count b(G) for simple d-regular G via an O(n^4) formula (validated against brute
force), compared between strongly regular (codegree-uniform, few 4-cycles) and random regular graphs."""
import sys, random, itertools
import numpy as np
sys.path.insert(0, ".")

def b_fast(A):
    A = A.astype(np.int64); n = len(A); d = int(A[0].sum())
    A2 = A @ A
    total = 0
    for u in range(n):
        Cuw = A @ (A * A[u][None, :]).T          # Cuw[v', w] = |N(v') ∩ N(u) ∩ N(w)|
        cu = A2[u][:, None]                      # [v', 1]
        cw = A2                                  # [v', w]
        Avu = A[:, u][:, None]; Avw = A          # A[v', w]
        Auw = A[u][None, :]                      # [1, w]
        a = d - cu - (Avu + Avw) + Avw * Auw
        c = d - cw - (Avu + Avw) + Avu * Auw
        e = d - cu - cw + Cuw - (Avu + Avw) * (1 - Auw)
        g = a * c - e                            # g[v', w]
        G = g.sum(axis=0)                        # [w]
        Ag = A @ g                               # [v, w]
        for w in range(n):
            if w == u:
                continue
            vs = np.flatnonzero(A[u] & A[w])
            if len(vs):
                total += int((G[w] - Ag[vs, w] - g[vs, w]).sum())
    return total

def b_brute(A):
    n = len(A)
    T = [(u, v, w) for v in range(n) for u in range(n) for w in range(n)
         if u != w and A[u, v] and A[v, w]]
    cnt = 0
    for (u, v, w) in T:
        for (x, y, z) in T:
            if len({u, v, w, x, y, z}) == 6 and not A[u, x] and not A[v, y] and not A[w, z]:
                cnt += 1
    return cnt

def c4(A):
    A2 = A @ A; n = len(A)
    return int((np.sum(A2 * (A2)) - np.sum(np.diag(A2) ** 2) - np.sum(A2[np.triu_indices(n, 0)] * 0)
                - (np.sum(A2) - np.trace(A2))) // 8) if False else int((np.trace(np.linalg.matrix_power(A, 4)) - n * (2 * A[0].sum() ** 2 - A[0].sum())) // 8)

def latin_square_graph(m, k):
    """L_k(m): vertices (r, c); adjacent if same row, same column, or same symbol in k-2 cyclic Latin squares."""
    V = [(r, c) for r in range(m) for c in range(m)]
    n = m * m; A = np.zeros((n, n), dtype=np.int64)
    for i, (r1, c1) in enumerate(V):
        for j, (r2, c2) in enumerate(V):
            if i == j:
                continue
            rel = [r1 == r2, c1 == c2] + [((r1 + t * c1) % m) == ((r2 + t * c2) % m) for t in range(1, k - 1)]
            if any(rel[:k]):
                A[i, j] = 1
    return A

def random_regular(n, d, seed, sweeps=30):
    """Approximately uniform d-regular graph: circulant start + 30*n*d/2 double-edge swaps
    (switch chain).  Approximate uniformity is enough for this sanity check."""
    from regsamp.samplers import circulant_regular
    rng = random.Random(seed)
    A = circulant_regular(n, d).astype(np.int64)
    E = [tuple(e) for e in np.argwhere(np.triu(A))]
    for _ in range(sweeps * len(E)):
        i, j = rng.randrange(len(E)), rng.randrange(len(E))
        (a, b), (c, e) = E[i], E[j]
        if rng.random() < 0.5:
            c, e = e, c
        if len({a, b, c, e}) < 4 or A[a, c] or A[b, e]:
            continue
        A[a, b] = A[b, a] = A[c, e] = A[e, c] = 0
        A[a, c] = A[c, a] = A[b, e] = A[e, b] = 1
        E[i], E[j] = (a, c), (b, e)
    return A

if __name__ == "__main__":
    for seed in range(3):
        A = random_regular(12, 4, seed)
        assert b_fast(A) == b_brute(A)
    A = latin_square_graph(5, 3); assert b_fast(A) == b_brute(A)
    print("b_fast == brute force on 3 random 4-regular graphs (n=12) and L_3(5)")
    for m, k in [(11, 3), (13, 4), (17, 4)]:   # m prime so cyclic squares t=1..k-2 are orthogonal
        S = latin_square_graph(m, k); n = m * m; d = int(S[0].sum())
        assert all(S.sum(axis=1) == d)
        bS, cS = b_fast(S), c4(S)
        bR, cR = [], []
        for seed in range(3):
            R = random_regular(n, d, seed); bR.append(b_fast(R)); cR.append(c4(R))
        bR, cR = np.mean(bR), np.mean(cR)
        delta = (cS - cR) / cR
        print(f"L_{k}({m}): n={n} d={d}: #C4 SRG/random = {cS/cR:.4f} (delta={delta:+.4f}); "
              f"b SRG/random - 1 = {bS/bR-1:+.2e}; prediction 2d^2/n^2*delta = {2*d*d/n/n*delta:+.2e}")


def paley(q):
    sq = {(x * x) % q for x in range(1, q)}
    A = np.zeros((q, q), dtype=np.int64)
    for i in range(q):
        for j in range(q):
            if i != j and (i - j) % q in sq:
                A[i, j] = 1
    return A

def triangles(A):
    return int(np.trace(np.linalg.matrix_power(A, 3)) // 6)

if __name__ == "__main__":
    for q in [61, 89, 101]:
        S = paley(q); n = q; d = int(S[0].sum())
        bS, cS, tS = b_fast(S), c4(S), triangles(S)
        bR, cR, tR = [], [], []
        for seed in range(3):
            R = random_regular(n, d, seed); bR.append(b_fast(R)); cR.append(c4(R)); tR.append(triangles(R))
        bR, cR, tR = np.mean(bR), np.mean(cR), np.mean(tR)
        delta = (cS - cR) / cR
        print(f"Paley({q}): n={n} d={d}: #C4 ratio {cS/cR:.4f} (delta={delta:+.4f}), triangles ratio {tS/tR:.4f}; "
              f"b Paley/random - 1 = {bS/bR-1:+.2e}; naive prediction 2d^2/n^2*delta = {2*d*d/n/n*delta:+.2e}")
