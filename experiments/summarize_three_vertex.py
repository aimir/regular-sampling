"""Summarise three_vertex_scan TSVs."""
import csv
import sys

r = []
for path in sys.argv[1:]:
    r += list(csv.DictReader(open(path), delimiter="\t"))
for col, ncol in (("graph", "N_graph"), ("bip", "N_bip")):
    v = sorted((float(x[col]), x["p"], x["q"], x["D"], x[ncol]) for x in r if x[col])
    bad = [t for t in v if t[0] < 1 - 1e-9]
    print(f"{col:5s}: {len(v)} models, max N = {max(int(t[4]) for t in v)}, min 3*gap = {v[0][0]:.6f} "
          f"at p={v[0][1]} q={v[0][2]} D={v[0][3]}; violations (< 1): {len(bad)}")
    for t in bad[:10]:
        print("   ", t)
