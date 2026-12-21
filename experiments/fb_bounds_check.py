"""§99 check of Lemmas FB-B and FB-F on random pairings (no loops, no multiplicity >= 3):
  b(P') >= M2^2 - sum [y]_2^2 - 3 M D^4 - 4 M D^3 - 24 j' D M2   (D = max degree here),
  f(P)  >= 4 j (M^2 - 12 D^2 M - 8 j M).
b and f are computed exactly from their definitions."""
import numpy as np
from collections import defaultdict

def random_pairing(y, rng):
    pts = np.repeat(np.arange(len(y)), y); rng.shuffle(pts)
    return pts[0::2], pts[1::2]

def mult(a, b, n):
    M = np.zeros((n, n), dtype=int)
    for x, z in zip(a, b):
        M[x, z] += 1
        if x != z: M[z, x] += 1
    return M

def b_count(Mm, y):
    """inverse switchings: u!=v nonadjacent; ordered distinct points at u to w1,w3 and at v to w2,w4 with all six
    distinct, uw1,uw3,vw2,vw4 single, w1w2 and w3w4 non-adjacent. Points to the same neighbour are distinct points,
    but single-edge condition forbids w1=w3 anyway."""
    n = len(y); tot = 0
    nbr = [[w for w in range(n) if Mm[u, w] == 1] for u in range(n)]
    for u in range(n):
        for v in range(n):
            if u == v or Mm[u, v]: continue
            for w1 in nbr[u]:
                for w3 in nbr[u]:
                    if w3 == w1 or v in (w1, w3): continue
                    for w2 in nbr[v]:
                        if w2 in (u, w1, w3) or Mm[w1, w2]: continue
                        for w4 in nbr[v]:
                            if w4 in (u, w1, w3, w2) or Mm[w3, w4]: continue
                            tot += 1
    return tot

def f_count(Mm, y, a, b):
    """d-switchings from P: double {u,v}, ordered pair of its two pairs (2), orientation (2) -> counted as 4 per double;
    then ordered oriented single pairs (x5,x6),(x7,x8), six distinct, new edges u-x5,u-x7,v-x6,v-x8 absent."""
    n = len(y); single = [(x, z) for x, z in zip(a, b) if Mm[x, z] == 1]
    ori = single + [(z, x) for x, z in single]
    tot = 0
    for u in range(n):
        for v in range(u + 1, n):
            if Mm[u, v] != 2: continue
            for side in [(u, v), (v, u)]:
                uu, vv = side
                c = 0
                for (x5, x6) in ori:
                    for (x7, x8) in ori:
                        if len({uu, vv, x5, x6, x7, x8}) != 6: continue
                        if Mm[uu, x5] or Mm[uu, x7] or Mm[vv, x6] or Mm[vv, x8]: continue
                        c += 1
                tot += 2 * c          # 2 choices of which pair is first
    return tot

if __name__ == "__main__":
    rng = np.random.default_rng(17); worst_b = worst_f = 1e9; done = 0
    for n, D in [(40, 4), (60, 5), (80, 6)]:
        while done < 6 * (1 + [40, 60, 80].index(n)):
            y = rng.integers(D - 1, D + 2, n)
            if y.sum() % 2: y[0] += 1
            a, b = random_pairing(y, rng); Mm = mult(a, b, n)
            if any(a == b) or Mm.max() >= 3: continue
            M = int(y.sum()); M2 = int((y * (y - 1)).sum()); Dm = int(y.max())
            j = int((np.triu(Mm, 1) == 2).sum())
            blow = M2 ** 2 - int(((y * (y - 1)) ** 2).sum()) - 3 * M * Dm ** 4 - 4 * M * Dm ** 3 - 24 * j * Dm * M2
            bb = b_count(Mm, y); worst_b = min(worst_b, bb - blow)
            if j > 0:
                flow = 4 * j * (M * M - 12 * Dm * Dm * M - 8 * j * M)
                ff = f_count(Mm, y, a, b); worst_f = min(worst_f, ff - flow)
            done += 1
    print(f"FB-B: min over samples of b - b_low = {worst_b} (>= 0); FB-F: min of f - f_low = {worst_f} (>= 0)")
