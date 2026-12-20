"""Command-line test harness.

  # sample with a candidate sampler and test uniformity against exact enumeration
  python experiments/harness.py test --n 7 --d 2 --sampler switch --steps 300 --samples 20000

  # exact TV distance to uniform after t steps (switch: standard chain; curveball: trades)
  python experiments/harness.py curve --n 8 --d 3

  # the jump-chain bias example (6 vertices, 2-regular: two triangles should be 1/7)
  python experiments/harness.py jump-demo

Samplers: switch (fixed number of attempted switches), curveball (fixed number of trades),
config (configuration model + rejection, exact), enum (uniform from enumeration, exact),
jump (BIASED: fixed number of successful switches; for demonstration only).
"""
from __future__ import annotations

import argparse
import sys
import time
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from regsamp.chains import (StateSpace, graph_pair_blocks, graph_switch_matrix_std,  # noqa: E402
                            heat_bath_matrix)
from regsamp.enumerate import realizations  # noqa: E402
from regsamp.samplers import (circulant_regular, configuration_rejection,  # noqa: E402
                              curveball_chain, enumeration_sampler, havel_hakimi,
                              switch_chain, switch_jump_chain, to_bitmask)
from regsamp.spectral import spectral_gap  # noqa: E402
from regsamp.uniformity import exact_distance_curve, full_report, triangles  # noqa: E402


def start_graph(n, d):
    return circulant_regular(n, d) if (n * d) % 2 == 0 else havel_hakimi((d,) * n)


def draw(sampler, n, d, steps, K, rng, states):
    A0 = start_graph(n, d)
    if sampler == "switch":
        return switch_chain(A0, steps, K, rng)
    if sampler == "curveball":
        return curveball_chain(A0, steps, K, rng)
    if sampler == "jump":
        return switch_jump_chain(A0, steps, K, rng)
    if sampler == "config":
        return configuration_rejection(n, d, K, rng)
    if sampler == "enum":
        return enumeration_sampler(states, n, K, rng)
    raise ValueError(sampler)


def cmd_test(a):
    rng = np.random.default_rng(a.seed)
    states = realizations((a.d,) * a.n)
    print(f"n={a.n} d={a.d}: {len(states)} labelled realizations; sampler={a.sampler} "
          f"steps={a.steps} samples={a.samples}")
    t0 = time.time()
    adj = draw(a.sampler, a.n, a.d, a.steps, a.samples, rng, states)
    print(f"sampled in {time.time() - t0:.1f}s")
    ok = True
    for r in full_report(adj, states, a.n):
        flag = "" if r.pvalue > a.alpha else "   <-- REJECT"
        ok &= r.pvalue > a.alpha
        print("  " + str(r) + flag)
    print("PASS" if ok else "FAIL", f"(alpha={a.alpha})")
    return 0 if ok else 1


def cmd_curve(a):
    S = StateSpace(realizations((a.d,) * a.n))
    start = S.index[int(to_bitmask(start_graph(a.n, a.d)[None])[0])]
    Psw = graph_switch_matrix_std(a.n, S)
    Pcb = heat_bath_matrix(graph_pair_blocks(a.n, S), len(S))
    m = a.n * a.d // 2
    print(f"n={a.n} d={a.d} N={len(S)} m={m}")
    gsw, gcb = spectral_gap(Psw), spectral_gap(Pcb)
    print(f"spectral gaps: switch {gsw:.6g} (relaxation {1 / gsw:.1f} steps), "
          f"curveball {gcb:.6g} (relaxation {1 / gcb:.1f} trades; 2/n = {2 / a.n:.6g})")
    ts = sorted(set(int(x) for x in np.unique(np.geomspace(1, a.tmax, 25).astype(int))))
    csw = exact_distance_curve(Psw, start, ts)
    ccb = exact_distance_curve(Pcb, start, ts)
    print(f"{'t':>7} {'TV switch':>12} {'TV curveball':>13}")
    for t in ts:
        print(f"{t:7d} {csw[t]:12.3e} {ccb[t]:13.3e}")


def cmd_jump(a):
    rng = np.random.default_rng(a.seed)
    n, d, K = 6, 2, a.samples
    A0 = circulant_regular(n, d)
    fixed = switch_chain(A0, 200, K, rng)
    jump = switch_jump_chain(A0, 60, K, rng)
    print("P(two triangles), 2-regular graphs on 6 vertices; uniform = 1/7 = 0.1429")
    print(f"  fixed number of steps (200 attempts):  {(triangles(fixed) == 2).mean():.4f}")
    print(f"  fixed number of successes (60):        {(triangles(jump) == 2).mean():.4f}"
          "   (jump chain; stationary value 1/5)")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("test")
    t.add_argument("--n", type=int, required=True)
    t.add_argument("--d", type=int, required=True)
    t.add_argument("--sampler", choices=["switch", "curveball", "config", "enum", "jump"],
                   default="switch")
    t.add_argument("--steps", type=int, default=500)
    t.add_argument("--samples", type=int, default=20000)
    t.add_argument("--alpha", type=float, default=1e-3)
    t.add_argument("--seed", type=int, default=0)
    c = sub.add_parser("curve")
    c.add_argument("--n", type=int, required=True)
    c.add_argument("--d", type=int, required=True)
    c.add_argument("--tmax", type=int, default=2000)
    j = sub.add_parser("jump-demo")
    j.add_argument("--samples", type=int, default=40000)
    j.add_argument("--seed", type=int, default=0)
    a = ap.parse_args()
    return {"test": cmd_test, "curve": cmd_curve, "jump-demo": cmd_jump}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main() or 0)
