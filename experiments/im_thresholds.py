"""Evaluate every explicit threshold of the Isaev-McKay constants work (notes/im_explicit.md, steps 1-6d).

All thresholds are of the form "least n such that an explicit inequality holds".  The constants are
astronomically large (K_r contains Bell(2r) (r l - 1)!! S^{r l / 2}), so everything is computed with
logarithms: a quantity X is carried as ln X, n is carried as L = ln n, and an inequality is decided by
comparing logarithms (using log-add-exp for sums).  Nothing is ever exponentiated beyond float range.

Output: for each threshold, an upper bound on ln(n_threshold).  The maximum over all of them is an upper
bound on ln(m_1) for the [IM]-dependent part of Theorem FULL.

This is bookkeeping for a proof, not numerical evidence: each line encodes one inequality from the notes,
with the label used there.
"""
import math
from functools import lru_cache

LN2 = math.log(2.0)
PI = math.pi


def lae(*xs):
    """log(sum(exp(x))) for logs x (None means log 0)."""
    xs = [x for x in xs if x is not None]
    if not xs:
        return None
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


@lru_cache(maxsize=None)
def bell(n):
    # Bell triangle
    row = [1]
    for _ in range(n):
        new = [row[-1]]
        for v in row:
            new.append(new[-1] + v)
        row = new
    return row[0]


def ln_dfact(k):
    """ln((k-1)!!) for k >= 1 (product of odd numbers below k when k even; general double factorial)."""
    j = k - 1
    if j <= 0:
        return 0.0
    if j % 2 == 1:  # j odd: j!! = j! / (2^{(j-1)/2} ((j-1)/2)!)
        h = (j - 1) // 2
        return math.lgamma(j + 1) - h * LN2 - math.lgamma(h + 1)
    h = j // 2  # j even: j!! = 2^h h!
    return h * LN2 + math.lgamma(h + 1)


def ln_K(r, lhat, lS):
    """ln K_r(lhat, S) = ln[Bell(2r) lhat^r (r lhat - 1)!! max(1,S)^{r lhat/2}] (Lemma EC); lS = ln S."""
    return (math.log(bell(2 * r)) + r * math.log(lhat) + ln_dfact(r * lhat)
            + 0.5 * r * lhat * max(0.0, lS))


def least_L(cond, L_max=1e18):
    """Smallest L on a fine geometric grid (then bisected) such that cond(L') holds for all grid L' >= L.

    cond(L) must hold for all sufficiently large L.  We scan L = 1.001^k from 1 to L_max, keep the last
    failure, and bisect between it and the next grid point.
    """
    grid = []
    x = 1.0
    while x < L_max:
        grid.append(x)
        x *= 1.001
    last_fail = None
    for i, L in enumerate(grid):
        if not cond(L):
            last_fail = i
    if last_fail is None:
        return grid[0]
    if last_fail == len(grid) - 1:
        return math.inf
    lo, hi = grid[last_fail], grid[last_fail + 1]
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if cond(mid):
            hi = mid
        else:
            lo = mid
    return hi


class Consts:
    """All constants of steps 1-6d for given (p, sigma, eps, B, C)."""

    def __init__(self, p, sig, eps, B, C):
        assert 0 < eps <= sig / 16 + 1e-15
        self.p, self.sig, self.eps, self.B, self.C = p, sig, eps, B, C
        e = math.exp
        self.s = math.floor(4 * (p + 1) / sig)            # Lemma AD; r_1 = s
        self.l1 = math.floor(11 * (p + 1) / sig ** 2)     # Lemma TS
        self.l0 = 2 * math.ceil((1 + p) / sig) + 2        # l_0^+ (step 6d, Correction 1)
        self.r0 = self.l0 - 2                             # r_0^+
        # step 1-2
        self.m02 = math.ceil((8 / (B * (1 - e(-C)))) ** (1 / (1 + sig)))
        self.lS = math.log(24) + 30 * C                   # ln S (COV)
        self.lSstar = math.log(1508) + 66 * C             # ln S_* (Lemma CD', covers tilde-Y)
        # matrix constants (step 6d table), all as natural logs where large
        self.lb = math.log(6) + 21 * C                    # b
        self.lbp = math.log(12) + 33 * C                  # b'
        self.lto = math.log(13) + 33 * C                  # t_o
        self.ltd = math.log(2) + 3 * C                    # t_d
        self.ltmin = -math.log(2) - 3 * C
        self.lu = math.log(17) + 33 * C                   # u
        self.lumin = -math.log(2) - 3 * C
        self.lnT = math.log(83) + 36 * C                  # n_T
        self.lrr0 = -6 * C - math.log(36)                 # ln(rho0/rho)
        self.lrr0GP = self.lrr0 - LN2                     # rho0^GP = rho0/2 (Correction 8)
        self.leta = self.lrr0GP - math.log(3) - self.lu    # eta = rho0^GP/(3 u rho)
        self.lM = math.log(24 * PI) + 33 * C              # ln ||M||_inf
        # M_property (M = 2 pi T^{-1}), as logs
        self.lkd, self.lKd, self.lko = math.log(PI) - 3 * C, math.log(4 * PI) + 3 * C, math.log(34 * PI) + 33 * C
        self.lkpd, self.lKpd, self.lkpo = -3 * C - math.log(4 * PI), 3 * C - math.log(PI), math.log(13 / (2 * PI)) + 33 * C
        # CUT3
        self.lc2 = -6 * C - math.log(4 * PI ** 2)
        self.lc3 = lae(math.log(0.5) + math.log(math.log(2) + 6 * C), math.log(3) + 12 * C)  # ln c3
        self.letabar = math.log(4.3e9) + 138 * C
        self.letacheck = self.leta + math.log(45) + 33 * C
        # tau_J, a_RD (step 6d)
        self.ltauJ = math.log(663) + 66 * C              # tau_J = 3 u t_o (step 6f, Correction 6)
        self.laRD = math.log(1500) + 3 * C + self.lu + 2 * self.ltauJ   # a_RD (step 6f, Correction 7)
        # c_eta, c_I
        self.lceta = 2 * (self.leta - LN2) - 6 * C - math.log(8 * PI ** 2)   # c_{eta/2}: CUT1 is applied with eta/2
        self.lcI = -6 * C - math.log(4 * PI ** 2) + 2 * (self.lrr0 - self.lu)

    # ---- cumulant-sum constants (logs) ----
    def ln_KJ(self, sig):
        Ct = max(0.5, 8 * math.exp(6 * self.C)) * max(self.B ** -0.5, 1 / self.B, 1.0)
        return lae(*[ln_K(r, self.l0, self.lS) + r * math.log(Ct) - math.lgamma(r + 1)
                     for r in range(1, self.r0 + 1)])

    def ln_bfun(self, sig):
        """ln b(eta) = ln[(2/c2)(6 etabar/B + K_J + 1)] (CUT3)."""
        return math.log(2) - self.lc2 + lae(math.log(6) + self.letabar - math.log(self.B),
                                            self.ln_KJ(sig), 0.0)

    def ln_Cflat(self):
        """ln C^flat = ln max(1, B^{-1/2} + a_RD/2, cc B^{-1/2}), cc = 50e^{3C} + 8e^{6C} (step 6f)."""
        C, B = self.C, self.B
        lcc = math.log(50 * math.exp(3 * C) + 8 * math.exp(6 * C))
        return max(0.0, lae(-0.5 * math.log(B), self.laRD - LN2), lcc - 0.5 * math.log(B))

    def ln_KCDp(self):
        """ln K_CD'' (step 6f, Correction 5): |theta_CD| <= K_CD'' m."""
        C = self.C
        laRD = self.laRD
        lcc = math.log(50 * math.exp(3 * C) + 8 * math.exp(6 * C))
        lCflat = self.ln_Cflat()
        lmu0 = math.log(1540) + 66 * C
        lnup = lae(math.log(4) + laRD, LN2 + laRD + lcc, math.log(8 * (self.l0 + 1)) + self.lu + lcc)
        lbrack_r = lae(lnup + math.log(PI) + self.lbp, 2 * laRD)
        terms = []
        for r in range(1, self.s + 1):
            inner = lae(math.log(r * self.l0 / 2) + lmu0, math.log(r) + lbrack_r)
            terms.append(ln_K(r, self.l0, self.lSstar) + r * lCflat + inner - math.lgamma(r + 1))
        return lae(*terms)


def cond_list(k, sig, box):
    """Inequalities of steps 3-5 at exponent parameter sig.  box in {'inbox', 'shift'}.

    Returns list of (label, cond(L)) with cond deciding the inequality at n = e^L.
    """
    p, eps, B, C = k.p, k.eps, k.B, k.C
    s, l1, l0, r0 = math.floor(4 * (p + 1) / sig), math.floor(11 * (p + 1) / sig ** 2), \
        2 * math.ceil((1 + p) / sig) + 2, 2 * math.ceil((1 + p) / sig)
    out = []
    t2 = 1.0 if box == 'inbox' else 4.0 / 3.0
    t1 = 1.0 if box == 'inbox' else 1.0 / 3.0
    cc = 8 * math.exp(6 * C) if box == 'inbox' else 50 * math.exp(3 * C) + 8 * math.exp(6 * C)
    lcc = math.log(cc)
    lS = k.lS if box == 'inbox' else k.lSstar
    lbt = k.lb + math.log(t2)
    # linear coefficient bound: |delta|_inf <= 2 in the box; for shifted boxes Lemma FC reads a_lin as
    # abar*B^{1/2} with abar = 2B^{-1/2} + a_RD, i.e. a_lin = 2 + a_RD*B^{1/2}
    lalin = LN2 if box == 'inbox' else lae(LN2, k.laRD + 0.5 * math.log(B))
    # E of Lemma AD (+ E_gamma for shifted boxes), with coefficient constant cc
    lE = lae(LN2 + lalin + lbt - 0.5 * math.log(B),
             math.log(3584 / 8) + lcc + 3 * lbt - 0.5 * math.log(B),
             lcc + math.log(B) + 3 * (math.log(8) + lbt - 0.5 * math.log(B)),
             (math.log(96) + 2 * lbt + k.laRD) if box == 'shift' else None)
    out.append(('AD(i)', lambda L: (sig / 2 - eps) * L >= math.log(16) + lbt - 0.5 * math.log(B)))
    out.append(('AD(ii)', lambda L: (sig / 2 - 4 * eps) * L >= math.log(100)))
    out.append(('AD(iii)', lambda L: eps * L >= math.log(150) + s * LN2 + lE))
    out.append(('AD(iv)', lambda L: ((s + 1) * sig / 4 - (p + 1)) * L >= math.log(4) + (s + 1) * math.log(100)))
    # TS: R_max, Delta_{l1}
    L0 = lbt
    # shifted boxes add the alpha term a_RD L0 n^{1-sig/2+eps} and the gamma term 8 a_RD L0^2 n^{1-sig/2+2eps}
    lextra = (lae(k.laRD + L0, math.log(8) + k.laRD + 2 * L0) + 0.5 * max(0.0, math.log(B))
              if box == 'shift' else None)
    def lRmax(L):
        return lae(lalin + L0, math.log(8) + lcc + 3 * L0, lextra) - 0.5 * math.log(B) + (1 - sig / 2 + 3 * eps) * L
    def lDelta(L, m):
        return (lcc + (m + 1) * (LN2 + L0) + 0.5 * (1 - m) * math.log(B)
                + (1 + sig * (1 - m) / 2 + (m + 1) * eps) * L)
    lpre = math.log(s) + math.log(bell(s)) + math.lgamma(s + 1) + math.log(4 * s)
    out.append(('TS(4)', lambda L: lpre + lDelta(L, l1) + (s - 1) * max(lRmax(L), 0.0) <= -p * L))
    def ts5(L):
        if L < math.log(s * l1 + (s * l1) ** 2):
            return False
        lpout = math.log(2) + L - 0.5 * t1 ** 2 * math.exp(min(2 * eps * L, 700))
        if lpout > math.log(0.75):
            return False
        lG = (math.log(4 * l1) + lalin + 2 * L + lcc + l1 * (LN2 + k.lb)
              + (max(0.0, k.laRD + 2 * LN2) if box == 'shift' else 0.0))  # gamma/alpha coefficient sums
        lD = (math.log(30) + s * lG + 0.5 * s * l1 * (L - math.log(B)) + 0.5 * (LN2 + L)
              - 0.25 * t1 ** 2 * math.exp(min(2 * eps * L, 700)))
        return lpre + lD + s * lae(LN2 + max(lRmax(L), 0.0), 0.0) <= -p * L
    out.append(('TS(5)', ts5))
    lCsh = lcc + max(0.0, -math.log(B))
    if box == 'shift':  # other factors bounded by C^flat n^{-1-sigma/2} (step 6f)
        lCsh = max(lCsh, k.ln_Cflat())
    lT5 = lae(*[math.log(4 * r) - math.lgamma(r + 1) + ln_K(r, l1, lS) + r * lCsh for r in range(1, s + 1)]) \
        + (l0 / 2 + 1) * max(0.0, -math.log(B)) + math.log(4)
    out.append(('GB-T5', lambda L: sig * L >= lT5))
    if r0 < s and box == 'inbox':  # Lemma FC keeps all r <= r_1 cumulants: no dropping for shifted boxes
        lT6 = lae(*[ln_K(r, l0, lS) + r * lCsh - math.lgamma(r + 1) for r in range(r0 + 1, s + 1)]) + math.log(4)
        out.append(('GB-T6', lambda L: sig * L >= lT6))
    out.append(('Lambda n>=1', lambda L: sig * L >= -math.log(B)))
    return out


def cut_list(k, sig):
    """CUT1-CUT3 and GP (step 4, with step 6d's constants) at exponent parameter sig."""
    eps, B, C = k.eps, k.B, k.C
    lKJ = k.ln_KJ(sig)
    lb = k.ln_bfun(sig)
    out = []
    def c1(L):
        lhs = k.lceta - LN2 + eps * L
        rhs = lae(math.log(0.5 * L + 2 + 3 * C), lKJ - sig * L, math.log(3) - L)
        return lhs >= rhs
    out.append(('CUT1', c1))
    def c2(L):  # CUT2' (step 6d, Correction 4): cut-off g = n^{1-eps/2}/2 instead of Lambda^{-1} log^2 n
        lhs = -6 * C + math.log(B) + (sig - eps / 2) * L - math.log(23)
        rhs = lae(math.log(0.5 * (math.log(PI) + 6 * C + L)), lKJ - sig * L, math.log(math.log(4) + 2) - L)
        return lhs >= rhs
    out.append(('CUT2', c2))
    out.append(('CUT3a', lambda L: 2 * eps * L >= math.log(4) - k.lc2 - 2 * k.leta
                + lae(math.log(math.log(2 * PI) + L), LN2 + k.lc3)))
    out.append(('CUT3b', lambda L: k.letabar + 4 * k.letacheck - math.log(B) + (-sig + 4 * eps) * L <= 0))
    out.append(('GP1', lambda L: (sig + 2 * eps) * L >= math.log(9) + 2 * k.lu + lb - 2 * k.lrr0GP))
    out.append(('GP2', lambda L: eps * L >= math.log(9) + 2 * k.lu + lb))
    return out


def eps_box_conds(k, sig, branch):
    """eps_box <= n^{-p}/2: each of the (up to) four terms <= n^{-p}/8 (T14)."""
    p, eps, C = k.p, k.eps, k.C
    out = []
    # eps_C1 = e^{-c_eta n^{1+eps}/2}; need 2 eps_C1 <= n^{-p}/8
    out.append(('box-C1', lambda L: k.lceta - LN2 + (1 + eps) * L >= math.log(math.log(16) + p * L)))
    out.append(('box-C2', lambda L: -6 * C + math.log(k.B) + (1 + sig - eps / 2) * L - math.log(26)
                >= math.log(math.log(16) + p * L)))
    out.append(('box-C3', lambda L: k.lc2 + 2 * k.leta - math.log(4) + 2 * eps * L
                >= math.log(math.log(128) + (1 + p) * L)))
    if branch == 'sparse':
        out.append(('box-MM', lambda L: k.lcI - LN2 + 2 * eps * L >= math.log(math.log(512) + (1 + p) * L + k.lM)))
    out.append(('n^p>=34', lambda L: p * L >= math.log(34)))
    return out


def sparse_extra(k):
    """Step 5 (IB, Appendix B) and the case split, sparse branch."""
    sig, eps, B, C = k.sig, k.eps, k.B, k.C
    out = []
    out.append(('n_SP', lambda L: eps * L >= math.log(10 * B) + 3 * C))
    lKCD = k.ln_KCDp()
    out.append(('IB', lambda L: k.lcI - LN2 + 2 * eps * L >= lae(lKCD, math.log(max(1e-300, 0.5 * (L - math.log(8 * PI)))))))
    out.append(('IB-S1', lambda L: (sig + eps) * L >= math.log(4 * 36) + 2 * k.lu + 6 * C))
    out.append(('IB-z', lambda L: -0.5 * math.log(B) + (-sig / 2 + eps) * L
                + lae(math.log(4 / 3) + k.lto, k.lu) <= math.log(PI / 2)))
    # Appendix B constants (logs)
    lkd, lKd, lko, lkpd, lKpd, lkpo = k.lkd, k.lKd, k.lko, k.lkpd, k.lKpd, k.lkpo
    lK, lKp = lae(lKd, lko), lae(lKpd, lkpo)
    lca = lae(math.log(2 / 3) + lKp, 0.0)                       # (2K'_d + 2k'_o)/3 + 1
    lcs = LN2 - lkd + math.log(2 / 3) + lae(0.0, lko)           # (2/k_d)(2 + 2k_o)/3
    lcw = LN2 + lKp + lko + lae(0.0, LN2 + lK - lkd)            # 2K'k_o(1 + 2K/k_d)
    lzeta_star = min(lkd - LN2 - lko, -math.log(12) - lko - lca,
                     lkd - math.log(18) - lKd - lko - lae(lca, LN2 + lKp), -LN2 - lcw,  # Z2: c_a + 2K' (Correction 9)
                     -math.log(12) - lKd - max(lKp + lcw, lkpo + lae(lcw, LN2)),  # Z4 (both forms)
                     -math.log(12) - lko - lcs)  # Z6 strengthened (Correction 10)
    lrho_star = min(-math.log(4) - lKp, math.log(3 / 20) - lKp, -math.log(16) - lKp - lae(0.0, lKp), lkd - LN2)
    lzmt = min(k.lumin - k.lu - LN2, lkd - LN2 - lko)
    zeta_star, rho_star = lzeta_star, lrho_star
    out.append(('MM-zeta', lambda L: math.log(9) + (-sig - eps) * L <= zeta_star))
    out.append(('MM-rho', lambda L: -0.5 * math.log(B) + (-sig / 2 + eps) * L <= rho_star))
    out.append(('MM-|J|', lambda L: (sig + eps) * L >= LN2 + math.log(1.03) - 2 * k.lrr0GP))
    out.append(('MM-wrap', lambda L: math.log(9 * 12 * PI) + k.lu + lca + (-sig - eps) * L <= -6 * C - math.log(7200)))
    out.append(('IB-m<=zeta n', lambda L: math.log(1.03) - 2 * k.lrr0GP + (-sig - eps) * L <= lzmt))
    out.append(('MM-sum', lambda L: k.lcI - LN2 + 2 * eps * L >= math.log(LN2 + L + k.lM)))
    return out


def eim_thresholds(p, sig, eps, B, C, verbose=False):
    k = Consts(p, sig, eps, B, C)
    res = {}
    res['T1'] = max(math.log(24), math.log(k.m02), math.log(4) + 24 * C, k.lnT, math.log(168) + 36 * C)
    # sparse branch: steps 3-5 at sigma
    for lab, c in cond_list(k, sig, 'inbox'):
        res['sparse/inbox/' + lab] = least_L(c)
    for lab, c in cond_list(k, sig, 'shift'):
        res['sparse/shift/' + lab] = least_L(c)
    for lab, c in cut_list(k, sig):
        res['sparse/' + lab] = least_L(c)
    for lab, c in sparse_extra(k):
        res['sparse/' + lab] = least_L(c)
    for lab, c in eps_box_conds(k, sig, 'sparse'):
        res['sparse/' + lab] = least_L(c)
    # dense branch: GB at sigma (inbox) is already included; steps 3-4 at sigma' = 1 - eps
    sp = 1 - eps
    kp = Consts(p, sp, eps, B, C)
    for lab, c in cond_list(kp, sp, 'inbox'):
        res['dense/inbox/' + lab] = least_L(c)
    for lab, c in cut_list(kp, sp):
        res['dense/' + lab] = least_L(c)
    lb = kp.ln_bfun(sp)
    res['dense/BL'] = least_L(lambda L: eps * L > lb - 2 * kp.leta)
    for lab, c in eps_box_conds(kp, sp, 'dense'):
        res['dense/' + lab] = least_L(c)
    return res


def eep_thresholds(sig, eps, B, C):
    """Theorem EEP (p = 1, EIM at B/2) and its own conditions."""
    res = {('EIM@B/2/' + a): v for a, v in eim_thresholds(1, sig, eps, B / 2, C).items()}
    k1 = Consts(1, sig, eps, B, C)
    lcD = lae(*[(r + 1) * LN2 + ln_K(r, k1.l0, k1.lS) + r * (math.log(8) + 6 * C) - math.lgamma(r + 1)
                for r in range(2, k1.r0 + 1)])
    lcxi = lae(LN2 + lcD, math.log(9))
    res['EEP-Lambda'] = max(math.log(4), (math.log(16) - math.log(B)) / (1 + sig))
    res['EEP-Ln>=1'] = (LN2 - math.log(B)) / sig
    res['EEP-xi'] = (LN2 + lcxi - math.log(B)) / sig
    return res, lcD, lcxi


def hfun(x):
    return x * math.log(x) - x + 1


def full_cutoffs(lK3, B, sig, epsF, K, lnEEP_part):
    """FULL's own constants (V.1) and cutoffs (V.1(7), IV.6, FB-SUCC'(b) at hand-off), as explicit inequalities.

    All D-conditions are imposed at formula levels, where D_m >= 6 B m^sig; each returns ln m threshold.
    lK3 = ln K_3 (K_3 itself is astronomically large and is carried by its log).
    """
    out = {}
    eps, cK = epsF, 2 + 4 * K
    epsp, Kp = eps / 4, 4 * K
    C1 = math.log(Kp / epsp) + math.log(1 / epsp) + 2
    # II.4: eta_T = 2^-14 e^{-10C1-10}, delta_T = 2^-14 e^{-12C1-10} give zeta <= 7*2^-14 e^{-10C1-10} < 2^-10 e^{-10C1-10}
    letaT = -14 * LN2 - 10 * C1 - 10
    ldeltaT = -14 * LN2 - 12 * C1 - 10
    letaZ, ldeltaZ = letaT - LN2, ldeltaT - LN2
    lc3 = math.log(6400) + 20
    leta1s = min(-math.log(128) - lc3, letaZ - math.log(8) - lc3)
    leta1 = min(letaT - math.log(4), letaZ - math.log(8), math.log(eps / (16 * (1 + 2 * K))), -math.log(64), leta1s)
    h1 = 0.5 * min(hfun(17 * eps / 16 + 1 / 8), hfun(7 * (K - 1 / 16) / 8))
    h2 = min(hfun(17 * eps / 16), hfun(K - 1 / 16))
    h1p = 0.5 * min(hfun(3 * eps / 2 + eps / 16 + 1 / 8), hfun(7 * (2 * K / 3 - eps / 16) / 8))
    lc1 = leta1 + math.log(h1 / 4)
    lc0 = math.log(h1p / 2) + min(math.log(eps / (4 * cK)), leta1 - LN2)
    lc2 = min(lc0, lc1) - LN2
    lnc = math.log(math.log(8) + 3)
    lCs2 = max(lnc - lc2, math.log(320) + lnc - leta1 - 2 * letaZ)   # ln C_*^2
    lCst = 0.5 * lCs2
    K1, kap = 4 * (2 * K + 1) / eps, eps / (32 * K)
    a1 = 28 * K1 ** 2 + K1 ** 2 / kap + 7 * K1 ** 4 / kap ** 2 + 48 * K1 ** 3 / kap
    lCD = math.log(4 * K) + lCst
    lCFB = lae(math.log(0.33), math.log(1.05 * K1), math.log(0.19 * K1 ** 4) + 2 * lCD,
               math.log(4 * K1 ** 2 * a1) + 2 * lCD)
    lCFBp = math.log(4 * K) + lCFB
    lL = max(math.log(3) + lnc - 2 * leta1, math.log(4) + lnc - math.log(h2))
    out['consts'] = dict(C1=C1, C=2 * C1 + 2, ln_eta1=leta1, h1=h1, h2=h2, h1p=h1p, ln_c0=lc0, ln_c1=lc1,
                         ln_Cstar=lCst, ln_CFB=lCFB, ln_L=lL)
    lD = lambda L: math.log(6 * B) + sig * L        # ln D at formula levels
    thr = {}
    # V.1(7)
    for name, lval in [('12cK/eps', math.log(12 * cK / eps)), ('8/etaZ', math.log(8) - letaZ),
                       ('320C\'FB/(eta1 etaZ^2)', math.log(320) + lCFBp - leta1 - 2 * letaZ),
                       ('2560(ln8+3)/(dZ etaZ^2)', math.log(2560) + lnc - ldeltaZ - 2 * letaZ),
                       ('D>=2/eta1', LN2 - leta1)]:
        thr['V1(7) D>=' + name] = least_L(lambda L, lv=lval: lD(L) >= lv)
    thr['V1(7) m>=2560C\'FB/(dZ etaZ^2)'] = math.log(2560) + lCFBp - ldeltaZ - 2 * letaZ
    def lsq(L):  # ln(4 sqrt(L_param * m) + 1)
        return lae(math.log(4) + 0.5 * (lL + L), 0.0)

    def lpos(x):
        return math.log(max(x, 1e-300))

    # ORDER (IV.6 step 4): h1 D/2 >= ln(12e/h1) + 2 ln m + ln C_s - ln(eta1 D/2),
    # with ln C_s <= ln 2 + K3 + ln(4 sqrt(L m) + 1), D_s <= L m, 1/lambda <= m
    def order(L):
        rest = math.log(12 * math.e / h1) + LN2 + 2 * L + lsq(L) - (leta1 + lD(L) - LN2)
        return math.log(h1 / 2) + lD(L) >= lae(lpos(rest), lK3)
    thr['IV.6 ORDER (D0)'] = least_L(order)

    def qcond(L):  # Corollary (Q): the same form with h1' and k' >= min(eps D/(4 cK), eta1 D/2)
        lk = min(math.log(eps / (4 * cK)), leta1 - LN2) + lD(L)
        rest = math.log(12 * math.e / h1p) + LN2 + 2 * L + lsq(L) - lk
        return math.log(h1p / 2) + lD(L) >= lae(lpos(rest), lK3)
    thr['IV.6 (Q) (D0)'] = least_L(qcond)
    leta = letaZ - LN2
    def joint(L):  # JOINT-lambda's last step (full_proof.md V.5'), eta = eta_Z/2
        rest = LN2 + 1 + lsq(L) + max(math.log(8) - ldeltaZ, LN2 + L - leta1 - lD(L))
        return 2 * leta - math.log(80) + lD(L) >= lae(lpos(rest), lK3)
    thr['JOINT-lambda (D0)'] = least_L(joint)
    # FB-SUCC'(b) at hand-off: D <= 6 B m^sig
    def handoff(L):
        m = math.exp(min(L, 700))
        if L > 700:
            return True  # all terms are negative powers of m times polylog; checked below 700 where they bind
        D = 6 * B * m ** sig
        if m * D < 100:
            return False
        X = K1 ** 4 * D ** 3 / m
        Jm, L0m = K1 ** 2 * D ** 2 + L + 2, 2.04 * K1 * D + L + 2
        ld = 12 * K1 ** 2 * D / m + 8 * Jm / (m * D) + K1 ** 2 / (kap * m) + 7 * K1 ** 4 * D / (kap ** 2 * m) \
            + 24 * Jm * K1 / (kap * m * D)
        lL_ = (3 * K1 ** 2 * D ** 2 + 8 * K1 * D + 4 * L0m + 8 * Jm) / (m * D) + L0m * K1 ** 2 / (kap * m) \
            + (4 + 8 * K1 * D) * Jm / (kap * m * D ** 2) + 6 * K1 / m + (2 * L0m + 4 * Jm) / (m * D) + 2 * K1 ** 2 * D / m
        Phi = 2 * (L0m * lL_ + Jm * ld)
        epsFBp = 9 * (0.53 * K1 ** 3 * D + 4 * K1 ** 4 * D ** 2) / m ** 2
        return epsFBp <= 1 / 40 and ld <= 0.5 and lL_ <= 0.5 and 0.46 * X + Phi <= 0.31
    thr['FB-SUCC\'(b) hand-off m_HO'] = least_L(handoff, L_max=300)
    # FB-SUCC'(a) at FB-fallback children: D'' in [eps D'/4, 4K D'], D'' < C_D sqrt(m), C_D = 4K C_*.
    lCD_ = math.log(4 * K) + lCst
    thr['FB-SUCC\'(a) a1 C_D/sqrt(m) <= 1/2'] = 2 * (math.log(2 * a1) + lCD_)
    thr['FB-SUCC\'(a) K1^2 D\'\'^2 >= log m + 2'] = least_L(
        lambda L: 2 * (math.log(K1) + math.log(eps / 4) + lD(L)) >= math.log(L + 2))
    # eps^FB <= 1/40 with D'' <= C_D sqrt(m): 9(1.02K1 + 4K1^4 C_D^2)/m <= 1/40
    thr['FB-SUCC\'(a) eps^FB <= 1/40'] = math.log(360) + lae(math.log(1.02 * K1), math.log(4 * K1 ** 4) + 2 * lCD_)
    out['thresholds'] = thr
    return out


def main():
    import sys
    # FULL's parameters: p = 3, sigma = 1/8, eps = sigma/16; band (eps_F, K) = (1/8, 2) gives C = 2 C_1 + 2.
    epsF, Kb = 1 / 8, 2
    C1 = math.log(4 * Kb / (epsF / 4)) + math.log(1 / (epsF / 4)) + 2
    C = 2 * C1 + 2
    B = 1.0
    p, sig = 3, 1 / 8
    eps = sig / 16
    if len(sys.argv) > 1:
        C = float(sys.argv[1])
    print(f"Parameters: p={p}, sigma={sig}, eps={eps}, B={B}, C={C:.4f} (C_1={C1:.4f})")
    res = eim_thresholds(p, sig, eps, B / 4, C)
    print("\n[EIM at p=3, B/4]  ln(threshold) for each inequality:")
    for a, v in sorted(res.items(), key=lambda kv: -kv[1]):
        print(f"  {a:28s} ln n >= {v:.6g}")
    lnEIM = max(res.values())
    eep, lcD, lcxi = eep_thresholds(sig, eps, B / 2, C)
    lnEEP = max(eep.values())
    print(f"\n[EEP at B/2] ln c_Delta = {lcD:.6g}, ln c_xi = {lcxi:.6g}, ln c' = {math.log(4) + lcxi:.6g}")
    print(f"  ln n_EEP <= {lnEEP:.6g} (max over {len(eep)} conditions)")
    # step 6c
    lcp = math.log(4) + lcxi
    lc2 = math.log(400) + 10 * C + 20
    lc1 = LN2 + lae(math.log(40) + LN2 + lcp + 9 * C, math.log(8) + lc2)
    lK3 = math.log(2.1) + lae(lc1, lc2) + 2 * C
    lnSW = max(lnEEP, math.log(100), (math.log(4.2) + lae(math.log(80) + lcp + 9 * C, math.log(8) + lc2)
                                      - math.log(B)) / sig)
    print(f"\n[step 6c] ln c2 = {lc2:.6g}, ln c1 = {lc1:.6g}, ln K3 = {lK3:.6g}")
    print(f"  ln B* = ln 2 + K3 = ln 2 + e^{lK3:.6g}")
    print(f"  ln m_SW <= {lnSW:.6g}")
    fc = full_cutoffs(lK3, B, sig, epsF, Kb, lnEEP)
    print("\n[FULL's own constants, V.1]  " + ", ".join(f"{k}={v:.4g}" for k, v in fc['consts'].items()))
    print("[FULL's cutoffs: V.1(7), IV.6, FB-SUCC'(b)]  ln(threshold):")
    for a, v in sorted(fc['thresholds'].items(), key=lambda kv: -kv[1]):
        print(f"  {a:34s} ln m >= {v:.6g}")
    lnm1 = max(lnEIM, lnSW, math.log(4) + 2 * C, max(fc['thresholds'].values()))
    print(f"\n[FULL's m_1, all explicit conditions]  ln m_1 <= {lnm1:.6g}   (log10 m_1 <= {lnm1 / math.log(10):.6g})")
    print("  c_p = 17 (Theorem EIM, with l0+ = 2ceil((1+p)/sigma)+2 = "
          f"{2 * math.ceil((1 + p) / sig) + 2}, r0+ = {2 * math.ceil((1 + p) / sig)})")


if __name__ == '__main__':
    main()
