"""Summarise fqw_port_checks TSV files: minima of each normalised constant and where attained."""
import csv
import sys

rows = []
for path in sys.argv[1:]:
    rows += list(csv.DictReader(open(path), delimiter="\t"))
print(f"{len(rows)} degree sequences with >= 2 realizations")
for col in ["sw", "hb", "tri", "comm", "dis", "ovl", "all"]:
    vals = [(float(r[col]), r["seq"], r["N"]) for r in rows if r.get(col)]
    if not vals:
        continue
    lo, hi = min(vals), max(vals)
    print(f"{col:5s} min {lo[0]:8.4f} at {lo[1]} (N={lo[2]})   max {hi[0]:8.4f} at {hi[1]} (N={hi[2]})   [{len(vals)} values]")
