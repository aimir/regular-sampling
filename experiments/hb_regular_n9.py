"""Curveball (vertex-pair heat bath) gap for 2-regular graphs on 9 vertices (notes §5)."""
import sys, time; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from math import comb
from regsamp.enumerate import realizations
from regsamp.chains import *
from regsamp.spectral import spectral_gap
t=time.time()
S=StateSpace(realizations((2,)*9)); print("N",len(S), time.time()-t, flush=True)
B=graph_pair_blocks(9,S); H=heat_bath_matrix(B,len(S)); print("built",time.time()-t, flush=True)
print("hb", spectral_gap(H)*comb(9,2), time.time()-t)
