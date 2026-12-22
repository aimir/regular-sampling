import sys
from itertools import combinations
from math import comb
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from regsamp.chains import (StateSpace, graph_pair_blocks, graph_switch_matrix,  # noqa: E402
                            graph_switch_neighbours, heat_bath_matrix)
from regsamp.enumerate import (binary_matrices, edges_of, graphical_sequences,  # noqa: E402
                               realizations, regular_graphs)
from regsamp.samplers import (circulant_regular, configuration_rejection, curveball_chain,  # noqa: E402
                              from_bitmask, havel_hakimi, switch_chain, switch_jump_chain,
                              to_bitmask)
from regsamp.spectral import spectral_gap  # noqa: E402
from regsamp.uniformity import (exact_distance_curve, four_cycles, full_report,  # noqa: E402
                                one_step_test, triangles)

ALPHA = 1e-4  # significance level for randomized tests (seeds are fixed anyway)


# ---------------------------------------------------------------- enumeration


@pytest.mark.parametrize("n,d,count", [
    (4, 3, 1), (5, 2, 12), (6, 2, 70), (7, 2, 465), (8, 2, 3507),
    (6, 3, 70), (8, 3, 19355), (7, 4, 465),
])
def test_labelled_regular_counts(n, d, count):
    # OEIS A001205 (2-regular), A002829 (3-regular); 4-regular on 7 = complement of 2-regular
    assert len(regular_graphs(n, d)) == count


def test_enumeration_against_brute_force():
    for n in (4, 5, 6):
        allg = range(1 << comb(n, 2))
        for seq in graphical_sequences(n):
            brute = sorted(g for g in allg if _deg(n, g) == seq)
            assert sorted(realizations(seq)) == brute


def _deg(n, g):
    deg = [0] * n
    for i, j in edges_of(n, g):
        deg[i] += 1
        deg[j] += 1
    return tuple(deg)


def test_binary_matrix_counts():
    # 3x3 with all margins 1: the 6 permutation matrices; margins 2: complements, also 6
    assert len(binary_matrices((1, 1, 1), (1, 1, 1))) == 6
    assert len(binary_matrices((2, 2, 2), (2, 2, 2))) == 6


# ---------------------------------------------------------------- chains


def test_switch_matrix_symmetric_stochastic_connected():
    n, d = 6, 3
    S = StateSpace(regular_graphs(n, d))
    P = graph_switch_matrix(n, S).toarray()
    assert np.allclose(P, P.T)
    assert np.allclose(P.sum(1), 1)
    assert (P >= -1e-15).all()
    assert spectral_gap(P) > 1e-6


def test_heat_bath_edge_indicator_eigenfunction():
    """Lemma 4 of notes/fqw_port.md: Q x_uv = (n-1) x_uv - d for d-regular graphs."""
    for n, d in ((6, 2), (6, 3), (7, 2), (8, 3)):
        S = StateSpace(regular_graphs(n, d))
        P_H = heat_bath_matrix(graph_pair_blocks(n, S), len(S))
        A = from_bitmask(n, S.states)
        f = A[:, 0, 1].astype(float) - d / (n - 1)
        Qf = comb(n, 2) * (f - P_H @ f)
        assert np.allclose(Qf, (n - 1) * f)
        assert np.isclose(spectral_gap(P_H) * comb(n, 2), n - 1)


# ---------------------------------------------------------------- statistics


def test_cycle_counts_against_brute_force():
    rng = np.random.default_rng(1)
    n = 7
    states = regular_graphs(n, 2) + regular_graphs(n, 4)
    adj = from_bitmask(n, rng.choice(states, 200))
    for A in adj:
        t = sum(A[i, j] and A[j, k] and A[i, k] for i, j, k in combinations(range(n), 3))
        c4 = 0
        for q in combinations(range(n), 4):
            for a, b, c, dd in ((q[0], q[1], q[2], q[3]), (q[0], q[1], q[3], q[2]),
                                (q[0], q[2], q[1], q[3])):
                c4 += A[a, b] and A[b, c] and A[c, dd] and A[dd, a]
        assert triangles(A[None])[0] == t
        assert four_cycles(A[None])[0] == c4


# ---------------------------------------------------------------- samplers


def _exact_row(n, code, kind):
    S = StateSpace(realizations(tuple(int(x) for x in from_bitmask(n, [code])[0].sum(1))))
    if kind == "switch":
        m = bin(code).count("1")
        nb = graph_switch_neighbours(n, code)
        p = 1.0 / (2 * comb(m, 2))
        row = {t: p for t in nb}
        row[code] = 1 - p * len(nb)
        return row
    B = graph_pair_blocks(n, S)
    P = heat_bath_matrix(B, len(S)).toarray()
    k = S.index[code]
    return {S.states[j]: P[k, j] for j in np.flatnonzero(P[k] > 0)}


@pytest.mark.parametrize("kind", ["switch", "curveball"])
def test_one_step_laws_match_exact_matrices(kind):
    rng = np.random.default_rng(2)
    n = 6
    for seq in ((3,) * 6, (2,) * 6, (4, 3, 3, 2, 2, 2)):
        start = int(to_bitmask(havel_hakimi(seq)[None])[0])
        row = _exact_row(n, start, kind)
        step = ((lambda A0, K, r: switch_chain(A0, 1, K, r)) if kind == "switch"
                else (lambda A0, K, r: curveball_chain(A0, 1, K, r)))
        res = one_step_test(step, start, row, n, 40000, rng)
        assert res.pvalue > ALPHA, res


def test_fixed_steps_switch_chain_is_uniform_jump_chain_is_not():
    """The 6-vertex, 2-regular example: two triangles should have probability 1/7."""
    rng = np.random.default_rng(3)
    n, d, K = 6, 2, 40000
    states = regular_graphs(n, d)
    A0 = circulant_regular(n, d)
    good = switch_chain(A0, 200, K, rng)
    bad = switch_jump_chain(A0, 60, K, rng)
    p_good = (triangles(good) == 2).mean()
    p_bad = (triangles(bad) == 2).mean()
    assert abs(p_good - 1 / 7) < 0.01
    assert abs(p_bad - 1 / 5) < 0.01
    assert all(r.pvalue > ALPHA for r in full_report(good, states, n))
    assert any(r.pvalue < 1e-10 for r in full_report(bad, states, n))


def test_curveball_and_exact_samplers_are_uniform():
    rng = np.random.default_rng(4)
    n, d, K = 7, 2, 20000
    states = regular_graphs(n, d)
    A0 = circulant_regular(n, d) if n * d % 2 == 0 else havel_hakimi((d,) * n)
    for name, adj in (("curveball", curveball_chain(A0, 150, K, rng)),
                      ("config", configuration_rejection(n, d, K, rng))):
        for r in full_report(adj, states, n):
            assert r.pvalue > ALPHA, (name, r)


def test_exact_distance_curve_decreases_to_zero():
    n, d = 6, 3
    S = StateSpace(regular_graphs(n, d))
    P = graph_switch_matrix(n, S)
    curve = exact_distance_curve(P, 0, [0, 10, 100, 1000, 5000])
    vals = [curve[t] for t in sorted(curve)]
    assert all(a >= b - 1e-12 for a, b in zip(vals, vals[1:]))
    assert vals[0] > 0.9 and vals[-1] < 1e-3


def test_three_vertex_model_is_an_fqw_model():
    """Proposition T in notes/fqw_port.md: identical K3 spectra, so FQW Thm 5.1 applies."""
    from itertools import combinations_with_replacement

    import scipy.linalg as la

    from regsamp.three_vertex import fqw_equivalent, three_vertex_blocks, three_vertex_states

    def spec(p, q, D, tri):
        S = three_vertex_states(p, q, D, tri)
        K = sum(B.dense() for B in three_vertex_blocks(S)) / 3 if S else np.zeros((0, 0))
        return np.sort(la.eigvalsh(K)) if S else np.array([])

    seen_e = set()
    for tot in range(5):
        for p in range(tot + 1):
            q = tot - p
            for D in combinations_with_replacement(range(p + q + 3), 3):
                g = spec(p, q, D, True)
                if len(g) == 0:
                    continue
                b = spec(*fqw_equivalent(p, q, D), False)
                assert np.allclose(g, b, atol=1e-12)
                if len(g) > 1:
                    assert 1 - g[-2] >= 1 / 3 - 1e-12
                seen_e.add((sum(D) - p - 2 * q) // 2)
    assert seen_e == {0, 1, 2, 3}


def test_cut_reduction_theorem_C():
    """Theorem C: Q - 4(I - M) is positive semidefinite; gap(M) >= 1/8 on these cases."""
    import scipy.linalg as la

    from regsamp.chains import cut_blocks

    for seq in ((2, 2, 1, 1), (3, 3, 2, 2, 2), (2,) * 6, (4, 3, 3, 2, 2, 2), (3, 3, 3, 2, 2, 1)):
        n = len(seq)
        S = StateSpace(realizations(seq))
        N = len(S)
        I = np.eye(N)
        M = sum(B.dense() for B in cut_blocks(n, S)) / 2 ** (n - 1)
        Q = sum(I - B.dense() for B in graph_pair_blocks(n, S).values())
        assert la.eigvalsh(Q - 4 * (I - M)).min() > -1e-10
        assert 1 - np.sort(la.eigvalsh(M))[-2] >= 1 / 8 - 1e-12


def test_level1_scalar_and_local_bound():
    """Lemmas S1-S2: dim V1 = n(n-3)/2 and the local bound L1 <= exact level-1 gap."""
    import importlib.util

    import scipy.linalg as la

    from regsamp.chains import cut_blocks, cut_chain_apply
    from regsamp.enumerate import pair_list

    spec = importlib.util.spec_from_file_location(
        "level1_bound", Path(__file__).resolve().parents[1] / "experiments" / "level1_bound.py")
    lb = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lb)
    n, d = 6, 2
    S = StateSpace(regular_graphs(n, d))
    A = from_bitmask(n, S.states)
    X = np.stack([A[:, i, j] for i, j in pair_list(n)], axis=1).astype(float)
    X -= X.mean(0)
    U, s, _ = la.svd(X, full_matrices=False)
    U = U[:, s > 1e-8 * s.max()]
    assert U.shape[1] == n * (n - 3) // 2
    blocks = cut_blocks(n, S)
    MU = np.stack([cut_chain_apply(blocks, U[:, k]) for k in range(U.shape[1])], axis=1)
    C = U.T @ MU
    assert np.allclose(C, C[0, 0] * np.eye(len(C)), atol=1e-10)   # scalar (Schur)
    p = d / (n - 1)
    acc = 0.0
    for m in range(1 << n):
        L = [i for i in range(n) if m >> i & 1]
        R = [i for i in range(n) if not m >> i & 1]
        if (0 in L) == (1 in L):
            continue
        if 0 not in L:
            L, R = R, L
        acc += max(lb.side_term(A, 0, 1, L, R), lb.side_term(A, 1, 0, R, L))
    L1 = acc / 2 ** n / (p * (1 - p))
    assert 0.2 < L1 <= 1 - C[0, 0] + 1e-12


def test_lemma_I_leave_one_out():
    """Lemma I (notes section 8): (n-2) Q >= lambda_{n-1} (n I - S) on mean-zero functions,
    and s(d) = 4 exactly for the rigid sequence (2,2,1,1,0)."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list

    def star(n, v):
        return sum(1 << i for i, (a, b) in enumerate(pair_list(n)) if v in (a, b))

    for seq in ((2, 2, 1, 1, 0), (2, 2, 2, 2, 2), (3, 3, 2, 2, 2), (3, 3, 2, 2, 1, 1), (2,) * 6):
        n = len(seq)
        S = StateSpace(realizations(seq))
        N = len(S)
        I = np.eye(N)
        P0 = I - np.ones((N, N)) / N
        Q = sum(I - B.dense() for B in graph_pair_blocks(n, S).values())
        Ssum = sum(BlockOp(group_labels(S, star(n, v))).dense() for v in range(n))
        D = P0 @ ((n - 2) * Q - 2.0 * (n * I - Ssum)) @ P0       # lambda_{n-1} = 2 for n-1 <= 5
        assert la.eigvalsh((D + D.T) / 2).min() > -1e-9
        if seq == (2, 2, 1, 1, 0):
            assert np.isclose(la.eigvalsh(P0 @ Ssum @ P0).max(), 4.0)


def test_hypothesis_R_prime_small_cases_and_equality():
    """S <= 2I + Q on mean-zero functions (notes section 8.5); equality at a 2-state sequence."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list

    def star(n, v):
        return sum(1 << i for i, (a, b) in enumerate(pair_list(n)) if v in (a, b))

    for seq in ((2, 2, 1, 1, 0), (2, 2, 2, 2, 2), (3, 3, 2, 2, 2), (2,) * 6, (4, 3, 3, 2, 2, 2)):
        n = len(seq)
        S = StateSpace(realizations(seq))
        N = len(S)
        I = np.eye(N)
        U = la.null_space(np.ones((1, N)))
        Q = sum(I - B.dense() for B in graph_pair_blocks(n, S).values())
        Sm = sum(BlockOp(group_labels(S, star(n, v))).dense() for v in range(n))
        D = U.T @ (2 * I + Q - Sm) @ U
        ev = la.eigvalsh((D + D.T) / 2)
        assert ev.min() > -1e-9
        if seq == (2, 2, 1, 1, 0):
            assert abs(ev.min()) < 1e-9          # equality


def test_garland_vertex_form_and_split_identity():
    """Notes section 8.8: X_w >= 0 on small cases, and the exact m/h split identity."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list, pidx

    def mask(n, pairs):
        m = 0
        for a, b in pairs:
            m |= 1 << pidx(n, a, b)
        return m

    rng = np.random.default_rng(5)
    for seq in ((2, 2, 1, 1, 0), (3, 3, 2, 2, 2), (2,) * 6):
        n = len(seq)
        S_ = StateSpace(realizations(seq))
        N = len(S_)
        P = pair_list(n)
        E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
        star = lambda v: [p for p in P if v in p]
        off = lambda th: [p for p in P if not set(p) & set(th)]
        I = np.eye(N)
        U = la.null_space(np.ones((1, N)))
        Ev = {v: E(mask(n, star(v))) for v in range(n)}
        Eth = {th: E(mask(n, off(th))) for th in combinations(range(n), 2)}
        S = sum(Ev.values())
        Q = sum(I - M for M in Eth.values())
        for w in range(n):
            Euw = {u: E(mask(n, star(u) + star(w))) for u in range(n) if u != w}
            Et = {th: E(mask(n, off(th) + [(w, th[0]), (w, th[1])]))
                  for th in combinations(range(n), 2) if w not in th}
            Xw = (Ev[w] + sum(I - Eth[th] for th in Eth if w in th)
                  + sum(Et[th] - Eth[th] for th in Et)
                  - sum(Ev[u] + Ev[w] - Euw[u] for u in Euw))
            assert la.eigvalsh(U.T @ ((Xw + Xw.T) / 2) @ U).min() > -1e-9
            Qw = sum(I - Et[th] for th in Et)
            f = rng.standard_normal(N)
            f -= f.mean()
            m = Ev[w] @ f
            h = f - m
            H = h @ (Q - Qw) @ h + sum(np.sum(((I - Ev[u]) @ (Euw[u] @ h)) ** 2) for u in Euw)
            rhs = 2 * m @ m + m @ (Q - S) @ m + H + 2 * ((Q - S) @ m) @ h
            assert np.isclose(f @ Xw @ f, rhs)


def test_single_row_regular_theorem():
    """Theorem SR-reg (notes section 8.9) on 2-regular graphs with 6 vertices."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list, pidx

    def mask(n, pairs):
        m = 0
        for a, b in pairs:
            m |= 1 << pidx(n, a, b)
        return m

    n, d, z = 6, 2, 0
    S_ = StateSpace(regular_graphs(n, d))
    N = len(S_)
    P = pair_list(n)
    E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
    star = lambda v: [p for p in P if v in p]
    off = lambda th: [p for p in P if not set(p) & set(th)]
    I = np.eye(N)
    w, V = la.eigh(E(mask(n, star(z))) - np.ones((N, N)) / N)
    B = V[:, w > 0.5]
    R = {th: I - E(mask(n, off(th))) for th in combinations(range(n), 2)}
    off_star = B.T @ sum(R[th] for th in R if z not in th) @ B
    m = n - 1
    assert np.allclose(sorted(set(np.round(la.eigvalsh(off_star), 8))),
                       [l * (m + 1 - l) / 2 for l in range(1, min(d, m - d) + 1)])
    rows = B.T @ sum(E(mask(n, star(u))) for u in range(n) if u != z) @ B
    assert la.eigvalsh(rows).max() <= 3 + 1e-9
    Q = sum(R.values())
    assert la.eigvalsh(B.T @ (I + Q) @ B - rows).min() >= -1e-9


def test_single_row_lemma_D_general_sequences():
    """Lemma D (notes section 8.10): for every vertex z, every theta = {a,b} not containing z and
    every g in L^2_0(N(z)),  sum_{u != z} |E_u g|^2 <= m|g|^2 - (m-3)|R_theta g|^2,  m = n-1.
    Checked on non-regular sequences."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list, pidx, realizations

    def mask(n, pairs):
        m = 0
        for a, b in pairs:
            m |= 1 << pidx(n, a, b)
        return m

    for seq in [(3, 2, 2, 2, 1, 0), (2, 2, 2, 1, 1, 0), (3, 3, 2, 2, 1, 1)]:
        n = len(seq)
        S_ = StateSpace(realizations(seq))
        N = len(S_)
        P = pair_list(n)
        E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
        star = lambda v: [p for p in P if v in p]
        off = lambda th: [p for p in P if not set(p) & set(th)]
        I = np.eye(N)
        Ev = [E(mask(n, star(v))) for v in range(n)]
        m = n - 1
        for z in range(n):
            w, V = la.eigh(Ev[z] - np.ones((N, N)) / N)
            B = V[:, w > 0.5]
            if B.shape[1] == 0:
                continue
            rows = B.T @ sum(Ev[u] for u in range(n) if u != z) @ B
            for th in combinations([v for v in range(n) if v != z], 2):
                Rt = B.T @ (I - E(mask(n, off(th)))) @ B
                gap = m * np.eye(B.shape[1]) - (m - 3) * Rt - rows
                assert la.eigvalsh(gap).min() >= -1e-9


def test_single_row_degree_class_decomposition():
    """Theorem SR-class (notes section 8.12) on non-regular sequences: H0 (class-count functions)
    and its complement are invariant under A = sum_{u != z} E_u and Q; A <= 3 on the complement;
    single-row R' holds on both."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list, pidx, realizations

    def mask(n, pairs):
        m = 0
        for a, b in pairs:
            m |= 1 << pidx(n, a, b)
        return m

    def lab(keys):
        d = {}
        return np.array([d.setdefault(k, len(d)) for k in keys])

    def basis(X):
        w, V = la.eigh(X)
        return V[:, w > 0.5]

    for seq in [(3, 2, 2, 2, 1, 0), (2, 2, 1, 1), (3, 3, 2, 2, 1, 1), (3, 2, 1, 1, 1, 0)]:
        n = len(seq)
        reals = realizations(seq)
        S_ = StateSpace(reals)
        N = len(S_)
        P = pair_list(n)
        I, J = np.eye(N), np.ones((N, N)) / N
        off = lambda th: [p for p in P if not set(p) & set(th)]
        Q = sum(I - BlockOp(group_labels(S_, mask(n, off(th)))).dense()
                for th in combinations(range(n), 2))
        nb = [[frozenset(w for w in range(n) if w != v and s >> pidx(n, v, w) & 1)
               for v in range(n)] for s in reals]
        Ev = [BlockOp(lab([nb[k][v] for k in range(N)])).dense() for v in range(n)]
        for z in range(n):
            C = [[v for v in range(n) if v != z and seq[v] == c]
                 for c in sorted({seq[v] for v in range(n) if v != z})]
            Ek = BlockOp(lab([tuple(len(nb[k][z] & set(c)) for c in C) for k in range(N)])).dense()
            B0, Bp = basis(Ek - J), basis(Ev[z] - Ek)
            A = sum(Ev[u] for u in range(n) if u != z)
            for X in (A, Q):
                if B0.shape[1] and Bp.shape[1]:
                    assert np.abs(B0.T @ X @ Bp).max() < 1e-9
            for B in (B0, Bp):
                if B.shape[1]:
                    assert la.eigvalsh(B.T @ (I + Q - A) @ B).min() >= -1e-9
            if Bp.shape[1]:
                assert la.eigvalsh(Bp.T @ A @ Bp).max() <= 3 + 1e-9


def test_star_flip_and_sharp_lemma_D():
    """Lemma SF and the sharp Lemma D (notes section 8.13) on the tight cases and a generic one."""
    import subprocess
    import sys
    from pathlib import Path

    root = Path(__file__).resolve().parents[1]
    out = subprocess.run([sys.executable, str(root / "experiments/check_star_flip.py"), "4", "6", "60"],
                         capture_output=True, text=True, check=True).stdout.strip().splitlines()[-1]
    worst = eval(out.split(": ", 1)[1].replace("np.float64", ""))
    assert worst["i"][0] >= -1e-9 and worst["ii"][0] >= -1e-9


def test_overlap_bound_K2():
    """Lemma K2 (notes section 8.17): kappa_uw(f) <= 2<E_u f, E_w f> - |E_u E_w f|^2, for all f."""
    import scipy.linalg as la

    from regsamp.chains import BlockOp, group_labels
    from regsamp.enumerate import pair_list, pidx, realizations

    def mask(n, pairs):
        m = 0
        for a, b in pairs:
            m |= 1 << pidx(n, a, b)
        return m

    for seq in [(3, 2, 2, 2, 1, 0), (2, 2, 1, 1), (3, 3, 2, 2, 1, 1)]:
        n = len(seq)
        S_ = StateSpace(realizations(seq))
        P = pair_list(n)
        E = lambda keep: BlockOp(group_labels(S_, keep)).dense()
        star = lambda v: [p for p in P if v in p]
        Ev = [E(mask(n, star(v))) for v in range(n)]
        for u, w in combinations(range(n), 2):
            kap = Ev[u] + Ev[w] - E(mask(n, star(u) + star(w)))
            M = Ev[u] @ Ev[w] + Ev[w] @ Ev[u] - Ev[w] @ Ev[u] @ Ev[w]
            assert la.eigvalsh((M + M.T) / 2 - kap).min() >= -1e-9


def test_reg_framework_exact_uniformity():
    """REG switching framework (phases 1 and 3, exact UB/LB) has an exactly uniform output law
    (notes/exact_sampling.md section 9.4)."""
    from collections import Counter

    from regsamp.reg_framework import reg_exact_law

    for n in (5, 6):
        S, _, out3, _ = reg_exact_law(n, 2)
        simple = [k for k in range(len(S.P)) if S.is_simple(k)]
        p = np.array([out3.get(k, 0.0) for k in simple])
        assert p.min() > 0 and (p.max() - p.min()) / p.mean() < 1e-9
        graphs = Counter()
        for k in simple:
            graphs[S.graph_of(k)] += out3.get(k, 0.0)
        g = np.array(list(graphs.values()))
        assert (g.max() - g.min()) / g.mean() < 1e-9


def test_switching_framework_cycling_and_lemma_S3():
    """Abstract instances with class-B cycling and type-II boosters: visits uniform within strata,
    Lemma S3 bound holds (notes/exact_sampling.md section 9.5)."""
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[1] / "experiments" / "framework_abstract_check.py"
    spec = importlib.util.spec_from_file_location("fac", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    rng = np.random.default_rng(11)
    done = 0
    for _ in range(60):
        r = mod.run(rng)
        if r is None:
            continue
        spread, success, best, _ = r
        assert spread < 1e-9 and best <= success + 1e-12
        done += 1
    assert done >= 30


def test_lemma_S3_star_two_dimensional_strata():
    """Lemma S3* on random abstract phases with several strata per level (notes section 13)."""
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[1] / "experiments" / "framework_2d_check.py"
    spec = importlib.util.spec_from_file_location("f2d", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    rng = np.random.default_rng(17)
    for _ in range(60):
        spread, success, best = mod.run(rng)
        assert spread < 1e-9 and best <= success + 1e-12


def test_lemma_S4_upmoves():
    """Lemma S4 on random abstract phases with up-moves (notes section 13)."""
    import importlib.util
    from pathlib import Path

    path = Path(__file__).resolve().parents[1] / "experiments" / "framework_upmoves_check.py"
    spec = importlib.util.spec_from_file_location("fum", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    rng = np.random.default_rng(23)
    for _ in range(60):
        spread, succ, b4, b3, b4m, b3m = mod.run(rng)
        assert spread < 1e-9 and b4 <= succ + 1e-12 and b4m <= succ + 1e-12


def _load_experiment(name):
    import importlib.util

    path = Path(__file__).resolve().parents[1] / "experiments" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_lemma_WA_weighted_acceptance_abstract():
    """Lemma WA (notes/exact_sampling.md §18): exact constancy on strata with multi-source targets."""
    import random

    mod = _load_experiment("weighted_acceptance_check")
    rng = random.Random(11)
    for _ in range(40):
        inst = mod.instance(rng)
        visit, h = mod.run(*inst)
        strat = inst[1]
        assert all(visit[x] == h[strat[x]] for x in visit)


def test_lemma_WA_real_switching_chain():
    """Lemma WA on class-A d-switchings, n = 6, d = 2: exactly uniform output."""
    mod = _load_experiment("weighted_acceptance_real")
    ns, nst, ms, worst, raw, spread, tot = mod.run(6, 2)
    assert ms > 0 and worst < 1e-12 and spread < 1e-12 and tot > 0.4


def test_lemma_WA_cyclic_fixed_point_and_finite_iterates():
    """Lemma WA-cyc (notes/exact_sampling.md §19): lateral/up moves; limit and finite iterates."""
    import random

    mod = _load_experiment("weighted_acceptance_cyclic")
    rng = random.Random(3)
    for t in (None, 1, 3):
        for _ in range(15):
            e, s, it, tot = mod.solve(*mod.abstract_instance(rng), stop_after=t)
            assert e < 1e-10 and s < 1e-10


def test_lemma_WA_pointwise_singleton_strata():
    """Lemma WA-pt (notes/exact_sampling.md §20): every state its own stratum (closed-form potential)."""
    import random

    mod = _load_experiment("weighted_acceptance_cyclic")
    rng = random.Random(8)
    for t in (None, 2):
        for _ in range(15):
            states, strat, m, moves, outs = mod.abstract_instance(rng)
            single = {x: x for x in states}
            m1 = {x: m[strat[x]] for x in states}
            e, s, it, tot = mod.solve(states, single, m1, moves, outs, stop_after=t)
            assert e < 1e-10 and s < 1e-10


def test_lemma_FB_flow_bound():
    """Lemma FB (notes/exact_sampling.md §21): success of any exact scheme <= |Omega_0| min V_max."""
    mod = _load_experiment("flow_bound_check")
    wa = _load_experiment("weighted_acceptance_real")
    bound, ratio, reach = mod.vmax(6, 2)
    assert wa.run(6, 2)[-1] <= bound + 1e-12 and 0 < ratio <= 1


def test_classA_count_fast_formula():
    """O(n^4) formula for the class-A inverse count on simple graphs equals brute force (§22)."""
    mod = _load_experiment("c4_imbalance_check")
    A = mod.random_regular(12, 4, 1)
    assert mod.b_fast(A) == mod.b_brute(A)
    L = mod.latin_square_graph(5, 3)
    assert mod.b_fast(L) == mod.b_brute(L)


def test_lemma_B_free_complete_family_count():
    """Lemma B-free (notes/exact_sampling.md §23): closed formula for disjoint 2-path pairs."""
    mod = _load_experiment("complete_family_check")
    c4m = _load_experiment("c4_imbalance_check")
    for seed in range(2):
        A = c4m.random_regular(12, 4, seed)
        assert mod.B_formula(A) == mod.B_brute(A)


def test_completed_family_exact_uniformity():
    """Route 1'' (notes/exact_sampling.md §24): completed family with jump-2 moves, exact at n = 6, d = 2."""
    mod = _load_experiment("complete_family_exact")
    e, spread, tot, nj, nm = mod.run(6, 2, "completed")
    assert nj > 0 and e < 1e-9 and spread < 1e-9 and tot > 0.5


def test_lemma_B_range():
    """Lemma B-range (notes/exact_sampling.md §25) on Latin-square vs random regular graphs."""
    mod = _load_experiment("complete_family_check")
    c4m = _load_experiment("c4_imbalance_check")
    A, R = c4m.latin_square_graph(7, 3), c4m.random_regular(49, 18, 0)
    Bs = [mod.B_formula(A), mod.B_formula(R)]
    assert max(Bs) / min(Bs) - 1 <= mod.B_range_bound(49, 18)


def test_lemma_B_range_prime_multigraph_formula():
    """Lemma B-range' (notes/exact_sampling.md §26): point-level anchor count with doubles."""
    import random

    mod = _load_experiment("b_range_multigraph")
    s0 = _load_experiment("stage0_q_check")
    rng = random.Random(5)
    for _ in range(3):
        M = mod.mult_matrix(s0.random_multigraph(10, 3, rng), 10)
        assert mod.B_formula(M) == mod.B_brute(M)


def test_lemma_F_free_forward_count():
    """Lemma F-free (notes/exact_sampling.md §27): completed-family forward count formula."""
    import random

    mod = _load_experiment("f_free_check")
    rng = random.Random(9)
    for (n, d) in [(10, 3), (8, 4)]:
        mate, _ = mod.random_pairing(n, d, rng)
        fe, M = mod.f_enum(mate, n, d)
        assert fe == mod.f_formula(M, n, d)[0]


def test_lemma_EW_flow_level_model():
    """Lemma EW-flow (notes/exact_sampling.md §28): nonnegative zero-loss equal-weight flows."""
    mod = _load_experiment("equal_weight_lp")
    xs, M0, tot, H = mod.solve(10000, 100)
    assert xs[1:-1].min() >= -1e-15 and abs(M0 - tot) < 1e-9


def test_lemma_EW_flow_prime_with_up_and_lateral_moves():
    """Lemma EW-flow' (notes/exact_sampling.md §29): banded cut system has a nonnegative solution."""
    mod = _load_experiment("equal_weight_updown")
    gmin, res, M0, tot, H = mod.solve(10000, 100)
    assert gmin >= 0 and res < 1e-12 and abs(M0 - tot) < 1e-9


def test_lemma_F_main_forward_count():
    """Lemma F-main (notes/exact_sampling.md §32): D-typed (main) forward count formula."""
    import random

    mod = _load_experiment("f_main_check")
    s0 = _load_experiment("f_free_check")
    rng = random.Random(4)
    mate, _ = s0.random_pairing(10, 3, rng)
    fe, M = mod.f_main_enum(mate, 10, 3)
    assert fe == mod.f_main_formula(M, 10, 3)


def test_lemma_NC_single_edge_count_formula():
    """Lemma NC (notes/exact_sampling.md §33): non-regular disjoint 2-path pair formula."""
    import random

    mod = _load_experiment("nc_check")
    bm = _load_experiment("b_range_multigraph")
    s0 = _load_experiment("stage0_q_check")
    rng = random.Random(6)
    M = bm.mult_matrix(s0.random_multigraph(12, 4, rng), 12)
    S = (M == 1).astype(np.int64)
    assert mod.B_s_formula(S) == mod.B_s_brute(S)


def test_lemma_F_jump_forward_count():
    """Lemma F-jump (notes/exact_sampling.md §34): jump-type forward count formula."""
    import random

    mod = _load_experiment("f_jump_check")
    s0 = _load_experiment("f_free_check")
    rng = random.Random(8)
    for (n, d) in [(10, 3), (8, 4)]:
        mate, _ = s0.random_pairing(n, d, rng)
        fe, M = mod.f_jump_enum(mate, n, d)
        assert fe == mod.f_jump_formula(M, n, d)


def test_lemma_BR_per_state_balance():
    """Lemma BR (notes/exact_sampling.md §36): virtual sizes turn (PS) into the EW-flow system."""
    import random

    mod = _load_experiment("br_check")
    rng = random.Random(2)
    for _ in range(20):
        r = mod.run(rng.randint(20, 60), rng.uniform(0.001, 0.05), rng)
        assert r is not None and r < 1e-12


def test_lemma_F_loop_forward_count():
    """Lemma F-loop (notes/exact_sampling.md §37): completed loop-switching forward count."""
    import random

    mod = _load_experiment("f_loop_check")
    rng = random.Random(3)
    mate, M, l = mod.random_pairing_loops(8, 3, rng)
    assert mod.f_loop_enum(mate, 8, 3) == mod.f_loop_formula(M, l, 8, 3)


def test_lemma_B_loop_inverse_count():
    """Lemma B-loop (notes/exact_sampling.md §38): loop-phase inverse anchor count."""
    import random

    mod = _load_experiment("b_loop_check")
    fl = _load_experiment("f_loop_check")
    rng = random.Random(7)
    mate, M, l = fl.random_pairing_loops(9, 4, rng)
    assert mod.B_loop_formula(M, l, 9, 4) == mod.B_loop_brute(M, l, 9, 4)


def test_lemma_F_triple_forward_count():
    """Lemma F-triple (notes/exact_sampling.md §39): completed triple-switching forward count."""
    import random

    mod = _load_experiment("f_triple_check")
    rng = random.Random(5)
    mate, _ = mod.random_pairing_triples(8, 4, rng)
    fe, M = mod.f_triple_enum(mate, 8, 4)
    assert fe == mod.f_triple_formula(M, 8, 4)


def test_lemma_NT_triple_source_anchor_count():
    """Lemma NT (notes/exact_sampling.md §45): triple-source anchor count formula."""
    mod = _load_experiment("nt_check")
    c4m = _load_experiment("c4_imbalance_check")
    A = c4m.random_regular(12, 4, 2)
    assert mod.nt_formula(A) == mod.nt_brute(A)


def test_route1pp_pipeline_exact_uniformity():
    """Route 1'' pipeline (loops then multi-edges, completed families, weighted acceptance) from ALL
    pairings: exactly uniform over simple pairings at n = 6, d = 2 (notes/exact_sampling.md §49)."""
    mod = _load_experiment("pipeline_exact")
    e, spread, tot, nl, ns = mod.run(6, 2)
    assert nl > 0 and e < 1e-9 and spread < 1e-9 and tot > 0.8


def test_design_g_wa_max_exact_any_rates_any_lower_bound():
    """Design G / Lemma WA-max (notes/exact_sampling.md §110, pc_c3_proof.md Part II): random rates (with and
    without slack) and different valid lower bounds ell, including the non-monotone split-merge bound, give an
    exactly uniform output with cross-stratum flows (strata (L, j, #components)) at n = 6, d = 2."""
    mod = _load_experiment("design_g_exact")
    ns, nst, res = mod.run(6, 2, seeds=(1, 2), modes=("class", "split", "all"), sweeps_list=(1, 2))
    assert nst >= 8 and len(res) == 12
    for seed, mode, sw, e, spread, tot in res:
        assert e < 1e-9 and spread < 1e-9 and tot > 0.3


def test_lemma_B_split():
    """Lemma B-SPLIT (pc_c3_proof.md III.2): B = Phi0(stratum) + 2 Q4 + R exactly, 0 <= Q4 <= (md-1)F, |R| <= Rbar."""
    mod = _load_experiment("b_split_check")
    cnt, wr, wq = mod.run(seed=3, cases=((8, 4), (10, 5), (12, 6), (8, 6)), reps=4)
    assert cnt == 16 and wr <= 1.0 and wq <= 1.0


def test_lemma_beta_fact():
    """Lemma BETA-FACT (exact_sampling.md §111): N = M_beta P_beta(deg), M_child = M P(row), one-step recursion."""
    mod = _load_experiment("beta_onestep_check")
    Ns = mod.run(seed=2, sizes=(4, 5, 5))
    assert len(Ns) == 3 and all(N >= 1 for N in Ns)


def test_product_form_averaging_identity_and_defect():
    """FULL-C (exact_sampling.md §113): E_s[P(PB_j^{child} = y_j - s)] = P(PB_j = y_j) for s ~ Ber(p_vj), and the
    product-form one-step defect is close to 1 on small regular and random sequences (exact enumeration)."""
    import numpy as np, random
    mod = _load_experiment("product_form_defect")
    y = [3, 3, 2, 2, 2, 2, 1, 1]
    b, p = mod.beta_star(y)
    for j in range(1, len(y)):
        probs = np.delete(p[j], [j, 0])
        lhs = p[0, j] * mod.pb_point(probs, y[j] - 1) + (1 - p[0, j]) * mod.pb_point(probs, y[j])
        assert abs(lhs - mod.pb_point(np.delete(p[j], j), y[j])) < 1e-12
    D_reg = mod.defect([3] * 8, 0)
    assert 1.0 < D_reg < 1.05
    rng = random.Random(4)
    y = mod.random_graph_degrees(9, 0.4, rng)
    if mod.reduce_seq(y) is not None and len(mod.reduce_seq(y)) == 9:
        assert 0.8 < mod.defect(y, 0) < 1.2


def test_lemma_COMB_success_bound():
    """Lemma COMB (notes/exact_sampling.md §50): exact success >= P(A)(1-eps)^T on n = 6, d = 2."""
    mod = _load_experiment("comb_check")
    succ, bound, e, J = mod.run(6)
    assert succ >= bound - 1e-12 and bound > 0.4


def test_lemma_B_range_general_multiplicity():
    """Lemma B-range'' (notes/exact_sampling.md §51): anchor count for any multiplicities."""
    import random

    mod = _load_experiment("b_range_general")
    ft = _load_experiment("f_triple_check")
    bm = _load_experiment("b_range_multigraph")
    rng = random.Random(4)
    mate, _ = ft.random_pairing_triples(8, 4, rng)
    M = np.zeros((8, 8), dtype=np.int64)
    for p in range(32):
        M[p // 4, mate[p] // 4] += 1
    assert mod.B_general(M) == bm.B_brute(M)


def test_lemma_NLJ_loop_jump_anchor_count():
    """Lemma N-LJ (notes/exact_sampling.md §53): loop-jump anchor count formula."""
    import random

    mod = _load_experiment("nlj_check")
    fl = _load_experiment("f_loop_check")
    rng = random.Random(10)
    mate, M, l = fl.random_pairing_loops(9, 4, rng)
    assert mod.nlj_formula(M, l, 4) == mod.nlj_brute(M)


def test_nt_multigraph_overlap_bound():
    mod = _load_experiment("nt_multi_check")
    rng = np.random.default_rng(1)
    for n, d in [(8, 3), (10, 4)]:
        M = mod.loopless_multigraph(n, d, rng)
        U, N = mod.U_and_N(M)
        M2 = M @ M
        assert 0 <= U - N <= 4 * d * d * int(M2[M > 0].sum())


def test_b_range_formula_with_quintuple():
    import random
    mod = _load_experiment("b_range_m5_check")
    M = mod.random_pairing_mult(8, 5, 5, random.Random(2), tries=2000000)[1]
    assert M.max() == 5 and mod.B_general(M) == mod.B_brute(M)


def test_nt_overlap_exact_formula():
    mod = _load_experiment("nt_overlap_exact")
    rng = np.random.default_rng(11)
    M = mod.loopless_multigraph(9, 4, rng)
    for u in range(9):
        for v in range(9):
            if M[u, v]:
                assert mod.O_brute(M, u, v) == mod.O_formula(M, u, v)


def test_sar_exact_uniformity_small():
    """Lemma SAR: with a superadditive bound, every realization has output probability exactly 1/U(root),
    and a Monte Carlo run passes the harness uniformity report."""
    mod = _load_experiment("sar_sampler")
    U = mod.slack_U()
    for n, d in [(6, 2), (6, 3), (7, 2)]:
        states = realizations((d,) * n)
        root = (d,) * n
        assert mod.count(root) == len(states)
        probs = []
        for s in states:
            A = np.zeros((n, n), dtype=np.int64)
            for (a, b) in edges_of(n, int(s)):
                A[a, b] = A[b, a] = 1
            probs.append(mod.path_probability(A, U))
        assert np.allclose(probs, 1.0 / U(root), rtol=1e-12, atol=0)
    rng = np.random.default_rng(3)
    n, d = 6, 2
    states = realizations((d,) * n)
    out = []
    while len(out) < 3000:
        A = mod.sar_sample((d,) * n, U, rng)
        if A is not None:
            out.append(A)
    for r in full_report(np.array(out), states, n):
        assert r.pvalue > 1e-3, str(r)


def test_entropy_bound_superadditive():
    """Lemma ENT-SA: the beta-model bound M* dominates N and is superadditive along vertex exposure."""
    mod = _load_experiment("entropy_bound_sa")
    for d in [(2, 2, 2, 2, 2, 2), (3, 1, 2, 2, 1, 3), (4, 0, 2, 3, 3, 2, 2)]:
        lp = mod.logMstar(d)
        assert mod.count(d) <= np.exp(lp) * (1 + 1e-9)
        tot = sum(np.exp(mod.logMstar(c)) for _, c in mod.children(d))
        assert tot <= np.exp(lp) * (1 + 1e-7)


def test_poisson_binomial_max_bound():
    mod = _load_experiment("poisson_binomial_max")
    rng = np.random.default_rng(5)
    for _ in range(200):
        p = rng.random(rng.integers(1, 40))
        V = float((p * (1 - p)).sum())
        assert mod.pmf(p).max() <= np.sqrt(np.pi) / (2 * np.sqrt(2 * V)) + 1e-12


def test_entropy_bound_row_identity():
    """Lemma ENT-SA': sum_{|S|=d1} M_beta(child_S) = M_beta(d) * P_beta(row-1 sum = d1), for any beta."""
    mod = _load_experiment("beta_martingale")
    rng = np.random.default_rng(9)
    d = (3, 2, 4, 3, 2, 3, 1)
    b = rng.normal(0, 0.5, len(d))
    lhs = np.logaddexp.reduce([mod.logM(b[1:], c) for _, c in mod.node_children(d)])
    p1 = 1 / (1 + np.exp(-(b[0] + b[1:])))
    f = np.array([1.0])
    for q in p1:
        f = np.convolve(f, [1 - q, q])
    assert abs(lhs - (mod.logM(b, d) + np.log(f[d[0]]))) < 1e-10


def test_multiset_count_matches_self_reduction():
    mod = _load_experiment("multiset_count")
    from importlib import import_module
    sar = _load_experiment("sar_sampler")
    rng = np.random.default_rng(12)
    for m in range(3, 8):
        for _ in range(5):
            d = tuple(int(x) for x in rng.integers(0, m, size=m))
            assert mod.count_seq(d) == sar.count(d)
    assert mod.count_seq((3,) * 10) == 11180820


def test_neighbourhood_is_uniform_subset():
    from math import comb
    mod = _load_experiment("neighbourhood_uniform")
    c = mod.neighbourhood_counts(7, 2)
    assert len(c) == comb(6, 2) and len(set(c.values())) == 1


def test_sar_bf_step_exact():
    """Lemma SAR-BF with an oracle factory: proposal + rejection reproduce SAR's exact output law."""
    mod = _load_experiment("sar_bf")
    sar = _load_experiment("sar_sampler")
    U = sar.slack_U()
    d = (2,) * 6
    probs = []

    def walk(node, pr):
        if not node:
            probs.append(pr)
            return
        law, _ = mod.step_law(node, U)
        for S, c in sar.children(node):
            if law.get(S, 0) > 0 and sar.count(c) > 0:
                walk(c, pr * law[S])
    walk(d, 1.0)
    assert len(probs) == sar.count(d) and np.allclose(probs, 1 / U(d), rtol=1e-9)


def test_det_ratio_lemma():
    """Lemma DETR on all children of one near-regular node (m = 10)."""
    mod = _load_experiment("det_ratio_check")
    d = (5, 4, 5, 4, 4, 5, 4, 5, 4, 4)
    b = mod.beta_star(d)
    Q, w = mod.Qw(b)
    m = len(d)
    V1 = w[0].sum()
    wmin = w[~np.eye(m, dtype=bool)].min()
    ld = np.linalg.slogdet(Q)[1]
    for S, c in mod.node_children(d):
        bc = mod.beta_star(c)
        eta0 = np.abs(bc - b[1:]).max()
        lhs = ld - np.linalg.slogdet(mod.Qw(bc)[0])[1]
        assert lhs <= np.log(V1) + V1 / ((m - 3) * wmin) + 2 * eta0 * (m - 1) + 1e-9


def test_swap_switching_identity():
    """Lemma SWAP (i): N(x) E_x[x_b - codeg - 1_ab] = N(x') E_x'[x'_a - codeg - 1_ab], x' = x + e_a - e_b."""
    mod = _load_experiment("swap_check")
    for x, a, b in [([3, 2, 3, 2, 2, 2], 1, 0), ([2, 3, 3, 1, 2, 3, 2], 3, 2)]:
        xp = list(x); xp[a] += 1; xp[b] -= 1
        N, L = mod.side(x, a, b, True)
        Np, R = mod.side(xp, a, b, False)
        assert L == R


def test_implicit_nodes_sar_uniform():
    """Lemma IMPLICIT: SAR with implicit nodes accessed only via nested coins is exactly uniform (Monte Carlo)."""
    mod = _load_experiment("implicit_check")
    rng = np.random.default_rng(21)
    for d0 in [(2,) * 6, (3,) * 6]:
        states = realizations(d0)
        out = []
        while len(out) < 2000:
            A = mod.sample(d0, rng)
            if A is not None:
                out.append(A)
        for r in full_report(np.array(out), states, len(d0)):
            assert r.pvalue > 1e-3, str(r)


def test_cprob_recursion_exact():
    """Lemma CPROB: MW-type f/b-rejection gives every pairing of stratum j the explicit probability sigma_j."""
    mod = _load_experiment("cprob_check")
    ok, J, ns, c, N = mod.run((3, 2, 2, 2, 2, 1))
    assert ok and N == 36 and 0 < c * N <= 1


def test_sar_handoff_cprob_uniform():
    """HANDOFF + CPROB inside SAR: hand-off to one run of an f/b-rejection sampler with U = 1/c is exactly uniform."""
    import random
    mod = _load_experiment("handoff_toy")
    rng = random.Random(23)
    d0 = (3,) * 6
    states = realizations(d0)
    out = []
    while len(out) < 1500:
        A = mod.sample(d0, rng)
        if A is not None:
            out.append(A)
    for r in full_report(np.array(out), states, len(d0)):
        assert r.pvalue > 1e-3, str(r)


def test_sar_leafcoin_uniform():
    """LEAF-COIN inside SAR: terminal nodes have U = N (never computed); the parent's step uses one FB run per proposal
    AND a computable coin; on arrival FB is repeated until success. Exactly uniform; acceptance N/U(root)."""
    import random
    mod = _load_experiment("leafcoin_toy")
    rng = random.Random(29)
    d0 = (3,) * 6
    states = realizations(d0)
    out = []
    tries = 0
    while len(out) < 1500:
        A = mod.sample(d0, rng)
        tries += 1
        if A is not None:
            out.append(A)
    for r in full_report(np.array(out), states, len(d0)):
        assert r.pvalue > 1e-3, str(r)
    acc = float(mod.count(d0) / mod.U(d0))
    se = (acc * (1 - acc) / tries) ** 0.5
    assert abs(len(out) / tries - acc) < 5 * se


def test_fbprime_cprob_exact():
    """FB′ (loops phase then doubles phase, per-edge b_low in the 2-D strata DAG): exact rational propagation gives every
    simple graph the same output probability, equal to the CPROB value c = sigma(0,0) * prod y!."""
    mod = _load_experiment("fbprime_toy")
    for y in [(2,) * 6, (3, 3, 2, 2, 1, 1)]:
        c, probs, ng = mod.exact_check(y)
        assert probs == {c} and ng > 1


def test_fbprime_root_uniform():
    """FB′ run until success at the root (the d <= n^{1/4} branch of Theorem FULL), Monte Carlo through the harness."""
    import random
    mod = _load_experiment("fbprime_toy")
    rng = random.Random(41)
    d0 = (2,) * 6
    states = realizations(d0)
    out = [mod.sample_until_success(d0, rng) for _ in range(1500)]
    for r in full_report(np.array(out), states, len(d0)):
        assert r.pvalue > 1e-3, str(r)


def test_im_thresholds_all_finite():
    """Step 6 of notes/im_explicit.md: every explicit threshold (T1-T14, both branches, EEP, SWAP) is finite for
    FULL's parameters; the double factorial and Bell helpers are exact on small cases."""
    import math
    mod = _load_experiment("im_thresholds")
    assert [mod.bell(k) for k in range(7)] == [1, 1, 2, 5, 15, 52, 203]
    assert abs(math.exp(mod.ln_dfact(6)) - 15) < 1e-9 and abs(math.exp(mod.ln_dfact(5)) - 8) < 1e-9
    C = 24.0218
    res = mod.eim_thresholds(3, 1 / 8, 1 / 128, 0.25, C)
    assert all(math.isfinite(v) for v in res.values())
    eep, _, _ = mod.eep_thresholds(1 / 8, 1 / 128, 0.5, C)
    assert all(math.isfinite(v) for v in eep.values())
    fc = mod.full_cutoffs(402180.0, 1.0, 1 / 8, 1 / 8, 2, 0.0)
    assert all(math.isfinite(v) for v in fc['thresholds'].values())


def test_full_toy_end_to_end_uniform():
    """SAR-FULL end to end at small n (experiments/full_toy.py). All four node types (BASE, FB-fallback with LEAF-COIN,
    HAND-OFF with FB′ and CPROB, formula nodes with SAR-BF base coins) use the real component samplers. The factory is an
    oracle, and K_m and Bt are calibrated so that (E1)-(E4) hold. The output passes the harness uniformity report."""
    import random
    mod = _load_experiment("full_toy")
    for d0, N, seed in [((3, 3, 2, 2, 2, 2), 3000, 5), ((2,) * 7, 6000, 11)]:
        toy = mod.Toy(d0)
        assert toy.check_inequalities() <= 1 + 1e-12
        assert {mod.kind(v) for v in toy.nodes} >= {"formula", "fb", "ho"}
        rng = random.Random(seed)
        out = [toy.sample(rng) for _ in range(N)]
        for r in full_report(np.array(out), realizations(d0), len(d0)):
            assert r.pvalue > 1e-3, str(r)


def test_huber_linear_factory_mean():
    """[H]'s linear Bernoulli factory (experiments/huber_factory.py, transcribed from arXiv:1308.1562 §2.2) outputs
    1 with frequency C*p (Monte Carlo, 5 standard errors)."""
    import random
    mod = _load_experiment("huber_factory")
    rng = random.Random(5)
    for C, p, eps in [(3.0, 0.2, 0.3), (8.0, 0.1, 0.15)]:
        N = 40000
        s = sum(mod.linear_factory(C, eps, lambda: int(rng.random() < p), rng) for _ in range(N))
        assert abs(s / N - C * p) < 5 * (C * p * (1 - C * p) / N) ** 0.5


def test_full_toy_with_huber_factory_uniform():
    """SAR-FULL end to end with NO oracle: the SAR-BF factory event is produced by [H]'s linear factory driven by the
    real base coins (including LEAF-COIN coins with FB runs). Uses FULL's slack m^-2 on one root and slack 1/2 on the
    other. The output passes the harness uniformity report."""
    import random
    mod = _load_experiment("full_toy")
    for d0, N, seed, slack in [((3, 3, 2, 2, 2, 2), 3000, 4, None), ((2,) * 7, 4000, 21, lambda m: 0.5)]:
        toy = mod.Toy(d0, factory="huber", slack=slack)
        assert toy.check_inequalities() <= 1 + 1e-12
        rng = random.Random(seed)
        out = [toy.sample(rng) for _ in range(N)]
        for r in full_report(np.array(out), realizations(d0), len(d0)):
            assert r.pvalue > 1e-3, str(r)
