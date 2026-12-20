"""Row-decorrelation constant s(d) = lambda_max(sum_v E[. | N(v)]) on mean-zero functions (notes section 8).
Usage: python experiments/row_decorrelation.py all   |   python experiments/row_decorrelation.py seq 22222222 ..."""
import sys; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import numpy as np, scipy.linalg as la, scipy.sparse.linalg as spla
from regsamp.enumerate import graphical_sequences, realizations, pair_list
from regsamp.chains import StateSpace, BlockOp, group_labels
def star(n,v):
    k=0
    for i,(a,b) in enumerate(pair_list(n)):
        if v in (a,b): k|=1<<i
    return k
def s_of(seq):
    n=len(seq); S=StateSpace(realizations(seq)); N=len(S)
    ops=[BlockOp(group_labels(S,star(n,v))) for v in range(n)]
    one=np.ones(N)/np.sqrt(N)
    mv=lambda f:(lambda g: sum(o.apply(g) for o in ops))(np.ravel(f)-one*(one@np.ravel(f)))
    if N<=1500:
        A=np.stack([mv(e) for e in np.eye(N)],1); return N, la.eigvalsh((A+A.T)/2).max()
    return N, spla.eigsh(spla.LinearOperator((N,N),matvec=mv,dtype=float),k=1,which="LA",return_eigenvectors=False)[0]
mode=sys.argv[1]
if mode=="all":
    worst={}
    for n in range(4,8):
        for q in graphical_sequences(n):
            N,s=s_of(q)
            if N<2: continue
            worst.setdefault(n,[]).append((s,q,N))
    for n in worst:
        w=sorted(worst[n],reverse=True); reg=[x for x in w if len(set(x[1]))==1]
        print(n,"max s:",[(round(a,3),"".join(map(str,b)),c) for a,b,c in w[:4]],"| regular:",[(round(a,4),"".join(map(str,b))) for a,b,c in reg])
else:
    for a in sys.argv[2:]:
        q=tuple(map(int,a)); N,s=s_of(q); print(a,N,"s =",round(s,5))
