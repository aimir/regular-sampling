"""Numerical checks for porting Fu-Qin-Wang (arXiv:2606.22636) from bipartite graphs to graphs.

For each graphical degree sequence (n small) we compute, in the vertex-pair normalisation
of regsamp.chains:

  sw   = gap(switch chain) * C(n,2) * C(n-2,2)      conjecture (graph analogue of FQW Thm 2.2): >= 1
  hb   = gap(vertex-pair heat bath) * C(n,2)        analogue of FQW gamma_H >= 1/C(m,2):        >= 1
  tri  = 3 * min over triples T and fibres of the local 3-vertex heat-bath gap   (FQW Thm 5.1 analogue: >= 1)
  comm = max operator norm of [E_t, E_u] over disjoint vertex pairs t, u           (FQW: exactly 0)
  dis, ovl, all = minima of S_dis/A, S_ovl/A, (S_dis+S_ovl)/A (see spectral.decomposition_constants)

Usage:  python experiments/fqw_port_checks.py --nmax 7 [--regular-n 8] > results/fqw_port_checks.tsv
"""
from __future__ import annotations

import argparse
import sys
import time
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from regsamp.chains import (StateSpace, graph_pair_blocks, graph_switch_matrix,  # noqa: E402
                            graph_vertex_pair_keep, heat_bath_matrix)
from regsamp.enumerate import graphical_sequences, realizations  # noqa: E402
from regsamp.spectral import (decomposition_constants, disjoint_commutators,  # noqa: E402
                              local_heat_bath_gaps, spectral_gap)

DECOMP_LIMIT = 1200


def analyse(seq, decomp_limit=DECOMP_LIMIT, do_hb=True):
    n = len(seq)
    S = StateSpace(realizations(seq))
    N = len(S)
    row = {"seq": "".join(map(str, seq)), "n": n, "N": N}
    if N < 2:
        return row
    row["sw"] = spectral_gap(graph_switch_matrix(n, S)) * comb(n, 2) * comb(n - 2, 2)
    B = graph_pair_blocks(n, S)
    if do_hb:
        row["hb"] = spectral_gap(heat_bath_matrix(B, N)) * comb(n, 2)
    tri = []
    for T in combinations(range(n), 3):
        subs = [B[th] for th in combinations(T, 2)]
        tri += local_heat_bath_gaps(S, graph_vertex_pair_keep(n, T), subs)
    row["tri"] = 3 * min(tri) if tri else float("nan")
    if N <= decomp_limit:
        row["comm"] = max((c for _, _, c in disjoint_commutators(B, N)), default=0.0)
        dc = decomposition_constants(B, N)
        row.update(dis=dc["min_dis"], ovl=dc["min_ovl"], all=dc["min_all"])
    return row


COLS = ["seq", "n", "N", "sw", "hb", "tri", "comm", "dis", "ovl", "all"]


def fmt(v):
    return f"{v:.4f}" if isinstance(v, float) else str(v)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmin", type=int, default=4)
    ap.add_argument("--nmax", type=int, default=7)
    ap.add_argument("--regular-n", type=int, nargs="*", default=[])
    args = ap.parse_args()
    print("\t".join(COLS))
    seqs = [s for n in range(args.nmin, args.nmax + 1) for s in graphical_sequences(n)]
    seqs += [(d,) * n for n in args.regular_n for d in range(2, n // 2 + 1) if n * d % 2 == 0]
    for seq in seqs:
        t0 = time.time()
        row = analyse(seq)
        if row["N"] < 2:
            continue
        print("\t".join(fmt(row.get(c, "")) for c in COLS), flush=True)
        print(f"# {row['seq']} took {time.time() - t0:.1f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
