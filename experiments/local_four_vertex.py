"""Local 4-vertex versions of the decomposition constants (notes §3): all sequences, n = 5, 6."""
import sys; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from itertools import combinations
from regsamp.enumerate import *
from regsamp.chains import *
from regsamp.spectral import *
import numpy as np
worst = {"min_dis": (9,None), "min_ovl": (9,None), "min_all": (9,None)}
for n in (5,6):
    for seq in graphical_sequences(n):
        S = StateSpace(realizations(seq))
        if len(S) < 2: continue
        B = graph_pair_blocks(n, S)
        for W in combinations(range(n), 4):
            sub = {th: B[th] for th in combinations(W, 2)}
            r = local_decomposition_constants(S, graph_vertex_pair_keep(n, W), sub)
            for k in worst:
                if r[k] < worst[k][0]: worst[k] = (r[k], (seq, W))
print(worst)
