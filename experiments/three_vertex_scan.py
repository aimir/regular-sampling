"""Scan the conditional three-vertex model for the graph analogue of FQW Theorem 5.1.

For all p + q <= --max-cols and all feasible (D_0, D_1, D_2) (up to symmetry, D sorted),
compute 3 * gap(K3) for the graph model (with triangle edges) and for the FQW bipartite
model (triangle edges forced to 0).  The FQW theorem says the latter is >= 1; the graph
analogue conjectures the former is >= 1.

Usage: python experiments/three_vertex_scan.py --max-cols 7 > results/three_vertex_scan.tsv
"""
from __future__ import annotations

import argparse
import sys
from itertools import combinations_with_replacement
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from regsamp.three_vertex import three_vertex_gap  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-cols", type=int, default=7)
    ap.add_argument("--min-cols", type=int, default=0)
    args = ap.parse_args()
    print("p\tq\tD\tN_graph\tgraph\tN_bip\tbip")
    for tot in range(args.min_cols, args.max_cols + 1):
        for p in range(tot + 1):
            q = tot - p
            for D in combinations_with_replacement(range(p + q + 3), 3):
                Ng, gg = three_vertex_gap(p, q, D, True)
                Nb, gb = three_vertex_gap(p, q, D, False)
                if Ng < 2 and Nb < 2:
                    continue
                f = lambda g: "" if g is None else f"{3 * g:.6f}"
                print(f"{p}\t{q}\t{''.join(map(str, D))}\t{Ng}\t{f(gg)}\t{Nb}\t{f(gb)}", flush=True)


if __name__ == "__main__":
    main()
