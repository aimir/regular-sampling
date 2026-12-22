"""Route 1''' audit, class 3 sanity check (iteration 121).

For a phase-M target y (no loops, multiplicities <= 2 here, j vertex-disjoint doubles so q = 0), count the inverse
main anchors with exactly one created coincidence at each end ("ee" subclass of N_{C2}) by direct enumeration:
  (u1, v1) with M(u1v1) = 0; ordered distinct points (p1, p3) at u1 and (p2, p4) at v1; partners at w1, w3, w2, w4;
  u1, v1, w1..w4 distinct; M(w1w2) = M(w3w4) = 0; exactly one of the spokes at u1 and exactly one at v1 lies in a
  multi-edge (multiplicity >= 2).
Prediction (leading order): N_ee = P(profile) - 4*sum_{u~v} a_u s_u a_v s_v - (w-corrections), so two targets with the
same (j, q) and degree profile but different placements of the doubles differ by about -4*Delta(sum_{u~v} a_u s_u a_v s_v),
i.e. about -4 d^2 Delta R2' when doubles sit on adjacent vertices. We compare 'spread' placements (doubles pairwise
non-adjacent) with 'adjacent' placements (doubles on vertices joined by single edges)."""
import sys, random, itertools
import networkx as nx
import numpy as np


def make_target(n, d, j, mode, rng):
    """Random d-regular simple graph, then create j vertex-disjoint doubles by switchings {ux, vy} -> {uv(double), xy}."""
    while True:
        G = nx.random_regular_graph(d, n, seed=rng.randrange(10**9))
        M = {}
        for u, v in G.edges():
            M[(min(u, v), max(u, v))] = 1
        used = set()
        doubles = []
        edges = list(M.keys())
        rng.shuffle(edges)
        ok = True
        for _ in range(j):
            placed = False
            cand = edges[:]
            rng.shuffle(cand)
            for (u, v) in cand:
                if M.get((u, v), 0) != 1 or u in used or v in used:
                    continue
                if mode == "spread" and any(G.has_edge(u, z) or G.has_edge(v, z) for z in used):
                    continue
                if mode == "adjacent" and doubles and not any(G.has_edge(u, z) or G.has_edge(v, z) for z in used):
                    continue
                # find x ~ u, y ~ v single edges with x, y distinct, not in used, x !~ y, to switch
                nu = [x for x in G.neighbors(u) if x != v and M.get((min(u, x), max(u, x)), 0) == 1 and x not in used]
                nv = [y for y in G.neighbors(v) if y != u and M.get((min(v, y), max(v, y)), 0) == 1 and y not in used]
                rng.shuffle(nu); rng.shuffle(nv)
                done = False
                for x in nu:
                    for y in nv:
                        if x == y or M.get((min(x, y), max(x, y)), 0) != 0 or x in (u, v) or y in (u, v):
                            continue
                        M[(min(u, x), max(u, x))] -= 1
                        if M[(min(u, x), max(u, x))] == 0: del M[(min(u, x), max(u, x))]
                        M[(min(v, y), max(v, y))] -= 1
                        if M[(min(v, y), max(v, y))] == 0: del M[(min(v, y), max(v, y))]
                        M[(u, v)] = 2
                        M[(min(x, y), max(x, y))] = 1
                        used |= {u, v}
                        doubles.append((u, v))
                        done = True
                        break
                    if done: break
                if done:
                    placed = True
                    break
            if not placed:
                ok = False
                break
        if ok:
            return M


def points(n, d, M):
    """Point lists: pts[v] = list of (partner_vertex, multiplicity_of_that_pair) for v's d points."""
    pts = {v: [] for v in range(n)}
    for (u, v), m in M.items():
        for _ in range(m):
            pts[u].append(v); pts[v].append(u)
    for v in pts:
        assert len(pts[v]) == d, (v, len(pts[v]))
    return pts


def count_ee(n, d, M):
    pts = points(n, d, M)
    mult = lambda a, b: M.get((min(a, b), max(a, b)), 0)
    tot = 0
    for u1 in range(n):
        Pu = pts[u1]
        for v1 in range(n):
            if v1 == u1 or mult(u1, v1) != 0:
                continue
            Pv = pts[v1]
            for i1, i3 in itertools.permutations(range(d), 2):
                w1, w3 = Pu[i1], Pu[i3]
                c_u = (mult(u1, w1) >= 2) + (mult(u1, w3) >= 2)
                if c_u != 1 or w1 == w3 or v1 in (w1, w3):
                    continue
                for i2, i4 in itertools.permutations(range(d), 2):
                    w2, w4 = Pv[i2], Pv[i4]
                    c_v = (mult(v1, w2) >= 2) + (mult(v1, w4) >= 2)
                    if c_v != 1 or w2 == w4 or u1 in (w2, w4):
                        continue
                    if len({u1, v1, w1, w2, w3, w4}) != 6:
                        continue
                    if mult(w1, w2) != 0 or mult(w3, w4) != 0:
                        continue
                    tot += 1
    return tot


def stats(n, d, M):
    pts = points(n, d, M)
    a = np.array([sum(1 for z in pts[v] if M.get((min(v, z), max(v, z)), 0) >= 2) for v in range(n)])
    s = d - a
    R = 0
    for (u, v), m in M.items():
        R += 2 * a[u] * s[u] * a[v] * s[v]      # ordered adjacent pairs
    R2p = sum(2 * a[u] * a[v] for (u, v), m in M.items())
    return R, R2p


if __name__ == "__main__":
    rng = random.Random(7)
    n, d, j = int(sys.argv[1]) if len(sys.argv) > 1 else 24, int(sys.argv[2]) if len(sys.argv) > 2 else 5, 4
    rows = []
    for mode in ["spread", "adjacent"]:
        for rep in range(4):
            M = make_target(n, d, j, mode, rng)
            N = count_ee(n, d, M)
            R, R2p = stats(n, d, M)
            rows.append((mode, N, R, R2p))
            print(f"{mode:8s} N_ee={N:8d}  sum_(u~v) a s a s = {R:6d}  R2' = {R2p:4d}", flush=True)
    sp = [r for r in rows if r[0] == "spread"]; ad = [r for r in rows if r[0] == "adjacent"]
    dN = np.mean([r[1] for r in ad]) - np.mean([r[1] for r in sp])
    dR = np.mean([r[2] for r in ad]) - np.mean([r[2] for r in sp])
    print(f"n={n}, d={d}, j={j}: mean N_ee(adjacent) - mean N_ee(spread) = {dN:.1f}; "
          f"predicted -4*Delta(sum a s a s) = {-4 * dR:.1f} (sum includes both orders; leading term only)")
