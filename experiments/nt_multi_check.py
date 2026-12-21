"""§68(2) sanity check, Lemma NT' (multigraph targets), with g ≡ 1 per ordered adjacent vertex pair.
U = sum_{(u,v): M_uv>=1} P_u(v) P_v(u), with P_u(v) = (d-M_uv)^2 - (sigma_u - M_uv^2) = point-weighted
ordered 2-paths at u with distinct endpoints, both != v. N is the same sum restricted to six distinct
vertices. Claim: 0 <= U - N <= 4 d^2 sum_{(u,v): M_uv>=1} (M^2)_uv, with m = max multiplicity."""
import itertools, numpy as np

def loopless_multigraph(n, d, rng):
    while True:
        pts = np.repeat(np.arange(n), d); rng.shuffle(pts)
        a, b = pts[0::2], pts[1::2]
        if np.all(a != b):
            M = np.zeros((n, n), dtype=np.int64)
            for x, y in zip(a, b): M[x, y] += 1; M[y, x] += 1
            return M

def U_and_N(M):
    n = len(M); d = int(M[0].sum()); sig = (M ** 2).sum(1)
    U = N = 0
    for u in range(n):
        for v in range(n):
            if M[u, v] == 0: continue
            m = M[u, v]
            U += ((d - m) ** 2 - (sig[u] - m * m)) * ((d - m) ** 2 - (sig[v] - m * m))
            Lu = [x for x in range(n) if x not in (u, v) and M[u, x]]
            Lv = [x for x in range(n) if x not in (u, v) and M[v, x]]
            for u2, u3 in itertools.permutations(Lu, 2):
                for v2, v3 in itertools.permutations(Lv, 2):
                    if len({u2, u3, v2, v3}) == 4:
                        N += M[u, u2] * M[u, u3] * M[v, v2] * M[v, v3]
    return U, N

if __name__ == "__main__":
    rng = np.random.default_rng(0); worst = 0.0
    for t in range(60):
        n, d = [(8, 3), (9, 4), (10, 4), (10, 5), (12, 6)][t % 5]
        if n * d % 2: continue
        M = loopless_multigraph(n, d, rng); U, N = U_and_N(M)
        M2 = M @ M; bound = 4 * d * d * int(M2[M > 0].sum())   # tightened bound (§69), no m^2
        assert 0 <= U - N <= bound, (n, d, U, N, bound)
        worst = max(worst, (U - N) / bound if bound else 0)
    print(f"NT' overlap bound holds on 60 random multigraphs; max (U-N)/bound = {worst:.3f}")
