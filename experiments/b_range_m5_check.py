"""Lemma B-range'' at multiplicity 5 (§69): B_general (any multiplicities) == brute force on loopless
pairings with maximum multiplicity 5."""
import random, sys
sys.path.insert(0, ".")
from experiments.b_range_multigraph import B_brute
from experiments.b_range_general import B_general
from experiments.f_multi_check import random_pairing_mult

if __name__ == "__main__":
    rng = random.Random(55)
    for (n, d) in [(7, 6), (8, 5)]:
        mate, M = random_pairing_mult(n, d, 5, rng, tries=2000000)
        assert B_general(M) == B_brute(M), (n, d)
        print(f"n={n} d={d}: B-range'' formula == brute force with a 5-fold edge")
