"""Fixed-beta factorisation of the exposure tree (exact_sampling.md §111).

For any beta on a residual vertex set R and residual degrees y:
  (a) N(y) = M_beta(y) * P_beta(deg = y),  M_beta(y) := prod_{j<k}(1 + e^{b_j+b_k}) * exp(-sum_j b_j y_j);
  (b) exposing v with neighbour set S (|S| = y_v):  M_beta^{R-v}(y - 1_S) = M_beta(y) * P_beta(row_v = S);
  (c) hence P_beta(deg = y) = sum_{|S| = y_v} P_beta(row_v = S) * P_beta^{R-v}(deg = y - 1_S).
Checked exactly (rational arithmetic, brute-force enumeration of all graphs) on small m with random beta."""
import itertools
import random
from fractions import Fraction


def graphs_with_degrees(m, y):
    pairs = list(itertools.combinations(range(m), 2))
    out = []
    for mask in range(1 << len(pairs)):
        deg = [0] * m
        for i, (a, b) in enumerate(pairs):
            if mask >> i & 1:
                deg[a] += 1; deg[b] += 1
        if deg == list(y):
            out.append(mask)
    return out


def check(m, rng):
    # rational "e^{beta}" values x_j > 0, so p_jk = x_j x_k / (1 + x_j x_k)
    x = [Fraction(rng.randint(1, 5), rng.randint(1, 5)) for _ in range(m)]
    pairs = list(itertools.combinations(range(m), 2))
    def M(xs, ys):
        val = Fraction(1)
        for a, b in itertools.combinations(range(len(xs)), 2):
            val *= 1 + xs[a] * xs[b]
        for a in range(len(xs)):
            val /= xs[a] ** ys[a]
        return val
    def Pdeg(xs, ys):
        tot = Fraction(0)
        mm = len(xs)
        prs = list(itertools.combinations(range(mm), 2))
        for mask in range(1 << len(prs)):
            deg = [0] * mm
            pr = Fraction(1)
            for i, (a, b) in enumerate(prs):
                p = xs[a] * xs[b] / (1 + xs[a] * xs[b])
                if mask >> i & 1:
                    deg[a] += 1; deg[b] += 1; pr *= p
                else:
                    pr *= 1 - p
            if deg == list(ys):
                tot += pr
        return tot
    # random graphical degree sequence: degrees of a random graph
    mask = rng.randrange(1 << len(pairs))
    y = [0] * m
    for i, (a, b) in enumerate(pairs):
        if mask >> i & 1:
            y[a] += 1; y[b] += 1
    N = len(graphs_with_degrees(m, y))
    assert N == M(x, y) * Pdeg(x, y)                                   # (a)
    v = 0
    rest = list(range(1, m))
    tot = Fraction(0)
    for S in itertools.combinations(rest, y[v]):
        prow = Fraction(1)
        for k in rest:
            p = x[v] * x[k] / (1 + x[v] * x[k])
            prow *= p if k in S else 1 - p
        yc = [y[k] - (k in S) for k in rest]
        xc = [x[k] for k in rest]
        assert M(xc, yc) == M(x, y) * prow                              # (b)
        if min(yc) >= 0:
            tot += prow * Pdeg(xc, yc)
    assert tot == Pdeg(x, y)                                            # (c)
    return N


def run(seed=1, sizes=(4, 5, 5, 6, 6)):
    rng = random.Random(seed)
    return [check(m, rng) for m in sizes]


if __name__ == "__main__":
    Ns = run()
    print(f"(a) N = M_beta * P_beta(deg), (b) M_child = M * P(row), (c) one-step recursion: exact on "
          f"{len(Ns)} cases (m = 4..6, random rational beta); counts N = {Ns}")
