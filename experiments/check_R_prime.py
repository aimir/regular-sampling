"""Hypothesis R' check: smallest c with S <= 2I + cQ on mean-zero functions (notes section 8.5).
Usage: python experiments/check_R_prime.py N_MAX_STATES N   (e.g. 900 7, 1500 8)"""
import sys; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import numpy as np, scipy.linalg as la
from regsamp.enumerate import graphical_sequences, realizations, pair_list
from regsamp.chains import StateSpace, BlockOp, group_labels, graph_pair_blocks
def star(n,v): return sum(1<<i for i,(a,b) in enumerate(pair_list(n)) if v in (a,b))
res=[]
for n in [int(sys.argv[2])]:
    for q in graphical_sequences(n):
        S=StateSpace(realizations(q)); N=len(S)
        if N<2 or N>int(sys.argv[1]): continue
        I=np.eye(N); one=np.ones(N)/np.sqrt(N)
        U=la.null_space(one[None,:])            # basis of mean-zero functions
        Q=sum(I-b.dense() for b in graph_pair_blocks(n,S).values())
        Sm=sum(BlockOp(group_labels(S,star(n,v))).dense() for v in range(n))
        Qr=U.T@Q@U; Sr=U.T@Sm@U
        # best c with S <= 2I + cQ :  c* = max over f of (<f,Sf>-2|f|^2)/<f,Qf>
        w,V=la.eigh(Qr)
        Wm=V/np.sqrt(w)                          # Q is positive definite on mean-zero (irreducible)
        cstar=la.eigvalsh(Wm.T@(Sr-2*np.eye(len(Sr)))@Wm).max()
        res.append((cstar,"".join(map(str,q)),N))
res.sort(reverse=True)
print(len(res),"sequences; smallest c with S <= 2I + cQ: worst cases",[(round(a,4),b,c) for a,b,c in res[:6]])
print("regular:",[(round(a,4),b) for a,b,c in res if len(set(b))==1])
