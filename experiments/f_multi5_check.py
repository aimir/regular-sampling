"""Lemma F-multi at multiplicity 5 (§69): the forward-count formula of f_multi_check.py, checked by
enumeration on pairings whose maximum multiplicity is 5."""
import random, sys
sys.path.insert(0, ".")
from experiments.f_multi_check import random_pairing_mult, f_enum, f_formula

if __name__ == "__main__":
    rng = random.Random(5)
    for (n, d) in [(7, 6), (8, 5)]:
        for _ in range(2):
            mate, _ = random_pairing_mult(n, d, 5, rng, tries=2000000)
            fe, M = f_enum(mate, n, d, 5)
            assert fe == f_formula(M, n, d, 5), (n, d)
        print(f"n={n} d={d}: quintuple-part forward count enumeration == formula (2 pairings)")
