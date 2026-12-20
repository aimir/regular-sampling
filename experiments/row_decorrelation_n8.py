"""Row-decorrelation constant s(d) for all degree sequences on 8 vertices (notes section 8.3)."""
import sys, time; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import numpy as np, scipy.linalg as la, scipy.sparse.linalg as spla
from regsamp.enumerate import graphical_sequences, realizations, pair_list
from regsamp.chains import StateSpace, BlockOp, group_labels
def star(n,v): return sum(1<<i for i,(a,b) in enumerate(pair_list(n)) if v in (a,b))
n=8; t=time.time(); best=[]
for q in graphical_sequences(n):
    R=realizations(q); N=len(R)
    if N<2 or N>int(sys.argv[1]): continue
    S=StateSpace(R); ops=[BlockOp(group_labels(S,star(n,v))) for v in range(n)]
    one=np.ones(N)/np.sqrt(N)
    mv=lambda f:(lambda g: sum(o.apply(g) for o in ops))(np.ravel(f)-one*(one@np.ravel(f)))
    if N<=800:
        A=np.stack([mv(e) for e in np.eye(N)],1); s=la.eigvalsh((A+A.T)/2).max()
    else:
        s=spla.eigsh(spla.LinearOperator((N,N),matvec=mv,dtype=float),k=1,which="LA",return_eigenvectors=False,tol=1e-8)[0]
    best.append((s,"".join(map(str,q)),N))
best.sort(reverse=True)
print(len(best),"sequences on 8 vertices; top s:",[(round(a,4),b,c) for a,b,c in best[:8]],f"{time.time()-t:.0f}s")
