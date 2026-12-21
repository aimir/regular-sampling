"""§102 check of Lemma FB-L (loops phase): for pairings with only single loops (<= 1 loop pair per vertex) and
non-loop multiplicity <= 2, with l loops and j doubles,
  f(P)  >= 2 l (M^2 - M(3 Dl^2 + 8 Dl + 4 l + 8 j)),           f_bar = 2 l M^2,
  b(P') >= (M2 - l' Dl^2) M - 4 j M - 8 j Dl M - 6 Dl M2 - 2 l' M2 - 4 j M2 - 2 Dl^2 M2   (l' = loops of P'),
(§105: the term 8 j Dl M was 4 j Dl M in §102; the per-term check below shows that 4 j M + 4 j Dl M undercounts the
tuples whose v-w3 or v-w5 pair lies in a double, while 4 j M + 8 j Dl M does not),
  b(P') <= M2 M,
where Dl = max degree. f and b computed exactly from the definitions (forward: loop (p1,p2) at v, oriented single
non-loop pairs (p3,p4),(p5,p6), five distinct vertices, new edges v-w3, v-w5, w4-w6 absent; inverse: loop-free v,
ordered distinct points p1,p2 at v whose partners p3,p5 are at distinct w3,w5 with v-w3, v-w5 single, oriented single
non-loop pair (p4,p6) avoiding {v,w3,w5}, with w3w4 and w5w6 absent)."""
import numpy as np

def random_pairing(y, rng):
    pts = np.arange(int(y.sum())); rng.shuffle(pts)
    vert = np.repeat(np.arange(len(y)), y)
    partner = np.empty(len(pts), dtype=int)
    for a, b in zip(pts[0::2], pts[1::2]):
        partner[a], partner[b] = b, a
    return vert, partner

def stats(vert, partner, n):
    Mm = np.zeros((n, n), dtype=int)
    for a in range(len(partner)):
        b = partner[a]
        if a < b:
            u, v = vert[a], vert[b]
            Mm[u, v] += 1
            if u != v: Mm[v, u] += 1
    return Mm

def f_count(vert, partner, Mm):
    M = len(partner); tot = 0
    single = [(a, partner[a]) for a in range(M) if vert[a] != vert[partner[a]] and Mm[vert[a], vert[partner[a]]] == 1]
    for p1 in range(M):
        p2 = partner[p1]; v = vert[p1]
        if vert[p2] != v or p1 == p2: continue
        for (p3, p4) in single:
            w3, w4 = vert[p3], vert[p4]
            if v in (w3, w4) or Mm[v, w3]: continue
            for (p5, p6) in single:
                w5, w6 = vert[p5], vert[p6]
                if len({v, w3, w4, w5, w6}) != 5: continue
                if Mm[v, w5] or Mm[w4, w6]: continue
                tot += 1
    return tot

def double_term(vert, partner, Mm, y):
    """Exact number of tuples (loop-free v, ordered distinct p1, p2 at v, any oriented pair) with v-w3 or v-w5 a double."""
    M = len(partner); n = len(y); tot = 0
    for v in range(n):
        if Mm[v, v]: continue
        pts = [p for p in range(M) if vert[p] == v]
        for p1 in pts:
            for p2 in pts:
                if p1 != p2 and (Mm[v, vert[partner[p1]]] == 2 or Mm[v, vert[partner[p2]]] == 2):
                    tot += M
    return tot

def b_count(vert, partner, Mm, y):
    M = len(partner); n = len(y); tot = 0
    single = [(a, partner[a]) for a in range(M) if vert[a] != vert[partner[a]] and Mm[vert[a], vert[partner[a]]] == 1]
    for v in range(n):
        if Mm[v, v]: continue
        pts = [p for p in range(M) if vert[p] == v]
        for p1 in pts:
            for p2 in pts:
                if p1 == p2: continue
                p3, p5 = partner[p1], partner[p2]; w3, w5 = vert[p3], vert[p5]
                if w3 == w5 or Mm[v, w3] != 1 or Mm[v, w5] != 1: continue
                for (p4, p6) in single:
                    w4, w6 = vert[p4], vert[p6]
                    if len({v, w3, w5, w4, w6}) != 5: continue
                    if Mm[w3, w4] or Mm[w5, w6]: continue
                    tot += 1
    return tot

if __name__ == "__main__":
    rng = np.random.default_rng(19); wf = wb = wbu = 10 ** 18; done = 0; old_under = 0; new_slack = 10 ** 18
    for n, D in [(40, 4), (60, 5)]:
        k = 0
        while k < 8:
            y = rng.integers(D - 1, D + 2, n)
            if y.sum() % 2: y[0] += 1
            vert, partner = random_pairing(y, rng); Mm = stats(vert, partner, n)
            off = Mm.copy(); np.fill_diagonal(off, 0)
            if np.diag(Mm).max() > 1 or off.max() > 2: continue
            M = int(y.sum()); M2 = int((y * (y - 1)).sum()); Dl = int(y.max())
            l = int(np.diag(Mm).sum()); j = int((np.triu(off, 1) == 2).sum())
            if l >= 1:
                f = f_count(vert, partner, Mm)
                wf = min(wf, f - 2 * l * (M * M - M * (3 * Dl ** 2 + 8 * Dl + 4 * l + 8 * j)))
            b = b_count(vert, partner, Mm, y)
            blow = ((M2 - l * Dl ** 2) * M - 4 * j * M - 8 * j * Dl * M - 6 * Dl * M2 - 2 * l * M2
                    - 4 * j * M2 - 2 * Dl ** 2 * M2)
            wb = min(wb, b - blow); wbu = min(wbu, M2 * M - b)
            dt = double_term(vert, partner, Mm, y)
            if dt > 4 * j * M + 4 * j * Dl * M: old_under += 1
            new_slack = min(new_slack, 4 * j * M + 8 * j * Dl * M - dt)
            k += 1; done += 1
    print(f"FB-L: min(f - f_low) = {wf}, min(b - b_low) = {wb}, min(b_bar - b) = {wbu} (all >= 0)")
    print(f"double-at-v term: old per-term bound 4jM + 4jDlM exceeded in {old_under} of {done} pairings; "
          f"min slack of corrected 4jM + 8jDlM = {new_slack} (>= 0)")
