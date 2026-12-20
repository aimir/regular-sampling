"""Check of Lemma I: (n-2) Q - lambda_{n-1} (n I - S) >= 0 on mean-zero functions, n = 5..7 (notes section 8)."""
import sys; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import numpy as np, scipy.linalg as la
from regsamp.enumerate import graphical_sequences, realizations, pair_list
from regsamp.chains import StateSpace, BlockOp, group_labels, graph_pair_blocks
def star(n,v):
    k=0
    for i,(a,b) in enumerate(pair_list(n)):
        if v in (a,b): k|=1<<i
    return k
worst=9; cnt=0
for n in range(5,8):
    for q in graphical_sequences(n):
        S=StateSpace(realizations(q)); N=len(S)
        if N<2 or N>700: continue
        I=np.eye(N); P0=I-np.ones((N,N))/N
        Q=sum(I-b.dense() for b in graph_pair_blocks(n,S).values())
        Ssum=sum(BlockOp(group_labels(S,star(n,v))).dense() for v in range(n))
        lam_prev=2.0  # inf of lambda over all sequences on n-1 <= 6 vertices (tables: min hb = 2)
        D=P0@((n-2)*Q-lam_prev*(n*I-Ssum))@P0
        worst=min(worst,la.eigvalsh((D+D.T)/2).min()); cnt+=1
print(cnt,"sequences; min eigenvalue of (n-2)Q - lambda_{n-1}(nI - S) on mean-zero functions:",worst)
