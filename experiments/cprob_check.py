"""Lemma CPROB (§96): for a McKay–Wormald-type algorithm (uniform initial pairing, restart unless in the initial
set A, strata by number of double edges j, d-switchings chosen with f-rejection to f_bar(j) and b-rejection to
b_low(j-1)), every pairing P' of stratum j is visited with the SAME probability sigma_j, given by the explicit
recursion
   sigma_j = [stratum j allowed at start] / (M-1)!!  +  sigma_{j+1} * b_low(j) / f_bar(j+1),
so a simple graph is output with probability c = (prod_i d_i!) * sigma_0, computable from the algorithm's own
parameters. Checked by exact forward propagation of visit probabilities over all pairings, for a NON-regular
degree sequence."""
import sys
from fractions import Fraction
from collections import defaultdict
from math import prod, factorial

def pairings(points):
    if not points:
        yield (); return
    a = points[0]
    for i in range(1, len(points)):
        b = points[i]; rest = points[1:i] + points[i + 1:]
        for r in pairings(rest):
            yield ((a, b),) + r

def run(deg, jmax=2):
    vert = [v for v, k in enumerate(deg) for _ in range(k)]; M = len(vert)
    allP = [tuple(sorted(tuple(sorted(e)) for e in P)) for P in pairings(list(range(M)))]
    def mult(P):
        c = defaultdict(int)
        for a, b in P:
            u, v = vert[a], vert[b]
            if u == v: return None
            c[(min(u, v), max(u, v))] += 1
        return c
    states = {}
    for P in allP:
        c = mult(P)
        if c is None or max(c.values()) > 2: continue
        j = sum(1 for x in c.values() if x == 2)
        if j <= jmax: states[P] = j
    def switchings(P):
        """MW d-switchings from P (ordered/oriented choices), keeping only those landing in stratum j-1 of
        `states` (strict switchings). Returns list of target pairings."""
        c = mult(P); out = []
        pairs = list(P)
        for (u, v), x in c.items():
            if x != 2: continue
            dp = [(a, b) if vert[a] == u else (b, a) for a, b in pairs if {vert[a], vert[b]} == {u, v}]
            for (p1, p2) in dp:
                for (p3, p4) in dp:
                    if (p1, p2) == (p3, p4): continue
                    others = [(a, b) for a, b in pairs if (a, b) not in [(min(p1, p2), max(p1, p2)), (min(p3, p4), max(p3, p4))]]
                    ori = [(a, b) for a, b in others] + [(b, a) for a, b in others]
                    for (p5, p6) in ori:
                        for (p7, p8) in ori:
                            if {p5, p6} == {p7, p8}: continue
                            if len({u, v, vert[p5], vert[p6], vert[p7], vert[p8]}) != 6: continue
                            rem = [e for e in pairs if set(e) not in ({p1, p2}, {p3, p4}, {p5, p6}, {p7, p8})]
                            Q = tuple(sorted(rem + [tuple(sorted(e)) for e in [(p1, p5), (p3, p7), (p2, p6), (p4, p8)]]))
                            if Q in states and states[Q] == states[P] - 1:
                                out.append(Q)
        return out
    sw = {P: switchings(P) for P, j in states.items() if j >= 1}
    f = {P: len(t) for P, t in sw.items()}
    b = defaultdict(int)
    for P, ts in sw.items():
        for Q in ts: b[Q] += 1
    J = max(states.values())
    fbar = {j: max(f[P] for P in states if states[P] == j) for j in range(1, J + 1)}
    blow = {j: min(b[Q] for Q in states if states[Q] == j) for j in range(0, J)}
    # exact forward propagation
    T = Fraction(1, prod(range(M - 1, 0, -2)))
    mass = {P: T for P in states}
    for j in range(J, 0, -1):
        for P in [P for P in states if states[P] == j]:
            for Q in sw[P]:
                mass[Q] += mass[P] * Fraction(1, fbar[j]) * Fraction(blow[j - 1], b[Q])
    sigma = {J: T}
    for j in range(J - 1, -1, -1):
        sigma[j] = T + sigma[j + 1] * Fraction(blow[j], fbar[j + 1])
    ok = all(mass[P] == sigma[states[P]] for P in states)
    c = prod(factorial(k) for k in deg) * sigma[0]
    nsimple = sum(1 for P in states if states[P] == 0) // prod(factorial(k) for k in deg)
    return ok, J, len(states), c, nsimple

if __name__ == "__main__":
    for deg in [(3, 2, 2, 2, 2, 1), (3, 3, 2, 2, 2, 2)]:
        ok, J, ns, c, N = run(deg)
        print(f"deg={deg}: strata 0..{J}, {ns} pairings; every pairing's visit probability equals the recursion "
              f"value: {ok}; per-graph output prob c = {float(c):.6g}; N = {N}; success prob c*N = {float(c*N):.4f}")
        assert ok
