"""End-to-end toy of algorithm SAR-FULL (full_proof.md Part V) at small n, through the harness.

All four node types of V.2 are present and use the real component samplers:
- BASE (m <= BASE_M): U = N, completion sampled exactly from counts;
- FB-FALLBACK (a severe vertex: residual degree 0 at a non-terminal level): U = N, never computed by the sampler.
  The parent's step uses LEAF-COIN (b): one real FB run AND a coin of probability 1/(c_S q(S) U(v) Bt). On arrival,
  FB is repeated until it succeeds (LEAF-COIN (a));
- HAND-OFF (m = HO_M): U = 1/c, with c FB′'s CPROB per-completion probability; one real FB′ run, and failure rejects
  the attempt (Lemma HANDOFF);
- FORMULA (otherwise): U = K_m F(y), with F a positive closed-form estimate.
  - One SAR-BF step: proposal q (uniform over feasible children), base coins w(S)/Bt (or LEAF-COIN coins), and the
    factory event of probability rho_v = sum_S U(child_S)/U(v).

What is NOT the real thing (stated, not hidden):
- the Bernoulli factory is an ORACLE using the exact rho_v; in FULL it is Huber's linear factory (cited theorem [H]);
- K_m and Bt are calibrated by enumeration so that (E1) superadditivity and (E2)/(E4) envelopes hold at this size.
  In FULL they come from the explicit constants, which apply only at huge m.
Exactness of the output depends only on (E1)-(E4) holding, which is what Lemmas SAR, SAR-BF, LEAF-COIN and HANDOFF
prove. This toy checks that the pieces compose correctly in one sampler."""
import sys
import math
import random
from functools import lru_cache
sys.path.insert(0, ".")
from experiments.sar_sampler import count, children
from experiments.handoff_toy import fb_model, fb_run
from experiments import fbprime_toy
from experiments.huber_factory import linear_factory

BASE_M, HO_M = 3, 4


def kind(y):
    m = len(y)
    if m <= BASE_M:
        return "base"
    if min(y) == 0:
        return "fb"          # severe: ratio 0
    if m == HO_M:
        return "ho"
    return "formula"


def kids(y):
    return [(S, c) for S, c in children(y) if min(c, default=0) >= 0]


@lru_cache(maxsize=None)
def c_fb(y):
    return 1.0 if sum(y) == 0 else float(fb_model(y)["c"])


@lru_cache(maxsize=None)
def c_ho(y):
    return float(fbprime_toy.model(y)["c"])


def F(y):
    """Closed-form positive estimate (binomial heuristic): prod_j C(m-1, y_j) * (p^p (1-p)^(1-p))^(m(m-1)/2)."""
    m = len(y)
    p = sum(y) / (m * (m - 1))
    ent = 0.0 if p in (0.0, 1.0) else p * math.log(p) + (1 - p) * math.log(1 - p)
    return math.exp(sum(math.log(math.comb(m - 1, v)) for v in y) + ent * m * (m - 1) / 2)


def reachable(root):
    seen, stack = {root}, [root]
    while stack:
        y = stack.pop()
        if kind(y) != "formula":
            continue
        for _, c in kids(y):
            if c not in seen:
                seen.add(c)
                stack.append(c)
    return seen


class Toy:
    def __init__(self, root, factory="oracle", slack=None):
        """factory: "oracle" (exact rho_v) or "huber" ([H]'s linear factory driven by the base coin).
        slack(m): the superadditivity slack, (E1) with 1 + slack(m); FULL uses m^-2. A larger slack keeps the
        factory's cost 9.5 Bt/eps practical at this size. Exactness holds for any slack."""
        self.factory = factory
        self.slack = slack or (lambda m: m ** -2)
        self.root = tuple(root)
        self.nodes = reachable(self.root)
        self.K = {}
        for m in sorted({len(y) for y in self.nodes}):          # bottom-up calibration of K_m (E1)
            vs = [y for y in self.nodes if len(y) == m and kind(y) == "formula"]
            if vs:
                self.K[m] = max((1 + self.slack(m)) * sum(self.U(c) for _, c in kids(v)) / F(v) for v in vs)
        self.Bt = {}
        for v in self.nodes:                                     # envelopes (E2)/(E4)
            if kind(v) == "formula":
                L, Uv = len(kids(v)), self.U(v)
                self.Bt[v] = max(1.5, max((1 / (c_fb(c) * Uv / L)) if kind(c) == "fb" else self.U(c) / (Uv / L)
                                          for _, c in kids(v)))

    def U(self, y):
        k = kind(y)
        if k in ("base", "fb"):
            return float(count(y))            # analysis only for "fb": the sampler never computes it
        if k == "ho":
            return 1.0 / c_ho(y)
        return self.K[len(y)] * F(y)

    def rho(self, v):
        return sum(self.U(c) for _, c in kids(v)) / self.U(v)

    # ---- terminal samplers (local vertex labels 0..m-1) ----
    @staticmethod
    def base_complete(y, rng):
        edges, alive = [], list(range(len(y)))
        while y:
            r, acc = rng.random() * count(y), 0
            for S, c in children(y):
                acc += count(c)
                if r < acc:
                    break
            edges += [(alive[0], alive[1 + j]) for j in S]
            alive, y = alive[1:], c
        return edges

    @staticmethod
    def fb_complete(y, rng):
        if sum(y) == 0:
            return []
        while True:
            e = fb_run(y, rng)
            if e is not None:
                return e

    def attempt(self, rng):
        """One attempt of SAR-FULL; returns the edge set on [n] or None (rejection)."""
        y, alive, edges = self.root, list(range(len(self.root))), []
        while True:
            k = kind(y)
            if k == "base":
                loc = self.base_complete(y, rng)
                break
            if k == "fb":
                loc = self.fb_complete(y, rng)
                break
            if k == "ho":
                loc = fbprime_toy.run(y, rng)
                if loc is None:
                    return None
                break
            # formula node: factory event of probability rho_v, then the acceptance stage with base coins
            opts, Uv, Bt = kids(y), self.U(y), self.Bt[y]
            L = len(opts)

            def base_coin():
                """Heads with probability q(S) w(S)/Bt summed over S, i.e. rho_v/Bt; returns (heads, S, child)."""
                S, c = opts[rng.randrange(L)]
                if kind(c) == "fb":                       # LEAF-COIN (b): one FB run AND a coin
                    heads = fb_run(c, rng) is not None if sum(c) else True
                    heads = heads and rng.random() < 1 / (c_fb(c) * (Uv / L) * Bt)
                else:
                    heads = rng.random() < self.U(c) / ((Uv / L) * Bt)
                return heads, S, c

            if self.factory == "oracle":
                ok = rng.random() < self.rho(y)
            else:
                s = self.slack(len(y))
                ok = linear_factory(Bt, 0.99 * s / (1 + s), lambda: int(base_coin()[0]), rng)
            if not ok:
                return None
            while True:
                heads, S, c = base_coin()
                if heads:
                    break
            edges += [(alive[0], alive[1 + j]) for j in S]
            alive, y = alive[1:], c
        edges += [(alive[a], alive[b]) for a, b in loc]
        return edges

    def sample(self, rng):
        import numpy as np
        n = len(self.root)
        while True:
            e = self.attempt(rng)
            if e is not None:
                A = np.zeros((n, n), dtype=np.int64)
                for a, b in e:
                    A[a, b] = A[b, a] = 1
                return A

    def check_inequalities(self):
        """(E1) rho_v <= 1/(1 + m^-2) at every formula node; LEAF-COIN coins <= 1 by construction of Bt."""
        return max(self.rho(v) * (1 + self.slack(len(v))) for v in self.nodes if kind(v) == "formula")


if __name__ == "__main__":
    import numpy as np
    from regsamp.enumerate import realizations
    from regsamp.uniformity import full_report
    d0 = (2,) * 7
    toy = Toy(d0)
    kinds = {}
    for v in toy.nodes:
        kinds[kind(v)] = kinds.get(kind(v), 0) + 1
    print("node kinds reachable:", kinds, " K_m:", {m: round(x, 3) for m, x in toy.K.items()})
    print("max (1+m^-2) rho_v =", toy.check_inequalities(), " acceptance N/U(root) =",
          count(d0) / toy.U(d0))
    rng = random.Random(7)
    out = [toy.sample(rng) for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 6000)]
    for r in full_report(np.array(out), realizations(d0), len(d0)):
        print(r)
