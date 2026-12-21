"""Lemma SAR-BF (§82): one SAR step implemented with a proposal q and a linear Bernoulli factory.
At node d: proposal S ~ q (beta-model conditional Bernoulli, exactly samplable). Weights
w(S) = U(child_S)/(q(S) U(d)) <= Bt. Step: (1) an event of probability rho = sum_S U(child_S)/U(d) is
produced by a linear Bernoulli factory f(p) = Bt*p from coins of probability p = rho/Bt (coin: draw S ~ q
and U' ~ Unif, heads iff U' < w(S)/Bt); (2) if it occurs, the child is drawn by rejection (propose S ~ q,
accept with probability w(S)/Bt). In this small-n check the factory is an ORACLE (it uses rho computed by
enumeration); its correctness in general is Huber's theorem. Everything else is implemented as in the
algorithm, and the exact path probabilities of all realizations are compared with 1/U(root)."""
import itertools, sys
import numpy as np
sys.path.insert(0, ".")
from experiments.sar_sampler import count, children
from experiments.beta_martingale import beta_star

def proposal(d):
    """beta*(d)-model conditional Bernoulli law of vertex 1's neighbourhood, as a dict S -> q(S)."""
    m = len(d); k = d[0]
    if m == 1:
        return {(): 1.0}
    b = beta_star(d); p = 1 / (1 + np.exp(-(b[0] + b[1:])))
    w = {}
    for S in itertools.combinations(range(m - 1), k):
        w[S] = float(np.prod([p[j] if j in S else 1 - p[j] for j in range(m - 1)]))
    Z = sum(w.values())
    # mix with the uniform law on d1-subsets so that q(S) > 0 for every S (needed: q must cover every child
    # with U > 0; the beta-model alone can underflow at boundary degrees)
    eta = 0.05; nS = len(w)
    return {S: (1 - eta) * v / Z + eta / nS for S, v in w.items()}

def step_law(d, U, rng=None):
    """Exact law of one SAR-BF step: returns dict S -> probability of moving to child S. Also returns Bt."""
    q = proposal(d); kids = dict(children(d))
    w = {S: U(kids[S]) / (q[S] * U(d)) for S in q}
    Bt = max(w.values()) * 1.0001 + 1e-12
    rho = sum(q[S] * w[S] for S in q)            # = sum U(child)/U(d)
    assert rho <= 1 + 1e-12
    p_coin = rho / Bt                             # what the factory's input coin has
    # oracle factory: event with probability Bt * p_coin = rho; then rejection-sample the child
    acc = {S: q[S] * w[S] / Bt for S in q}; tot = sum(acc.values())
    return {S: rho * acc[S] / tot for S in q}, Bt

if __name__ == "__main__":
    from experiments.sar_sampler import slack_U
    U = slack_U()
    for d in [(2,) * 6, (3,) * 6, (2,) * 7]:
        # exact output probability of each realization by walking every root-to-leaf path
        probs = []
        def walk(node, pr):
            if not node:
                probs.append(pr); return
            law, _ = step_law(node, U)
            for S, c in children(node):
                if law.get(S, 0) > 0 and count(c) > 0:
                    walk(c, pr * law[S])
        walk(d, 1.0)
        assert len(probs) == count(d) and np.allclose(probs, 1 / U(d), rtol=1e-9)
        print(f"d={d}: SAR-BF (oracle factory) outputs each of {count(d)} graphs with prob exactly 1/U(root)")
