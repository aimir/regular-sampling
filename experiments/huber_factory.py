"""Huber's linear Bernoulli factory ([H] M. Huber, Nearly optimal Bernoulli factories for linear functions,
Combin. Probab. Comput. 25 (2016), arXiv:1308.1562, Section 2.2), implemented line by line:

  Linear Bernoulli Factory   Input: C, Bern(p), eps
   1) gamma <- 1/2, k <- 2.3 (gamma eps)^-1, i <- 1, eps <- min{eps, 0.644}
   2) Repeat
   3)   Repeat
   4)     Draw B <- Bern(p), G <- Geo((C - 1)/C)
   5)     i <- i - 1 + (1 - B) G
   6)   Until i = 0 or i >= k
   7)   If i >= k
   8)     Draw R <- Bern((1 + gamma eps)^-i)
   9)     C <- C (1 + gamma eps), eps <- (1 - gamma) eps, k <- k/(1 - gamma)
  10) Until i = 0 or R = 0
  11) Return 1(i = 0)

Geo(a) has P(G = g) = (1 - a)^(g-1) a for g = 1, 2, .... Requires C > 1 and Cp <= 1 - eps.
Correctness: [H] Lemmas 1-2 (a martingale on [0,1] stopped in {0,1}). E[#flips] <= 9.5 C/eps ([H] Theorem 1)."""


def geometric(a, rng):
    g = 1
    while rng.random() >= a:
        g += 1
    return g


def linear_factory(C, eps, coin, rng):
    """Returns 1 with probability exactly C * P(coin() = 1), given C > 1 and C * P(coin() = 1) <= 1 - eps."""
    assert C > 1 and 0 < eps < 1
    gamma = 0.5
    k = 2.3 / (gamma * eps)
    i = 1
    eps = min(eps, 0.644)
    while True:
        while True:
            B = coin()
            G = geometric((C - 1) / C, rng)
            i = i - 1 + (1 - B) * G
            if i == 0 or i >= k:
                break
        if i == 0:
            return 1
        R = rng.random() < (1 + gamma * eps) ** (-i)
        C, eps, k = C * (1 + gamma * eps), (1 - gamma) * eps, k / (1 - gamma)
        if not R:
            return 0
