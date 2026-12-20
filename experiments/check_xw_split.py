"""Check of the exact split identity for X_w (notes section 8.8):
   <f, X_w f> = [2|m|^2 + <m,(Q-S)m>] + H(h) + 2<(Q-S)m, h>,   m = E_w f, h = f - m,
   H(h) = <h,(Q - Q^(w))h> + sum_{u != w} |(I - E_u) E_uw h|^2  >= 0."""
import sys; from pathlib import Path; sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import numpy as np, scipy.linalg as la
from itertools import combinations
from regsamp.chains import BlockOp, StateSpace, group_labels
from regsamp.enumerate import pair_list, pidx, realizations
def mask(n,pairs):
    m=0
    for a,b in pairs: m|=1<<pidx(n,a,b)
    return m
rng=np.random.default_rng(0)
for seq in [(3,3,2,2,2),(2,2,2,2,2,2),(4,3,3,2,2,2),(3,3,3,2,2,1)]:
    n=len(seq); S_=StateSpace(realizations(seq)); N=len(S_); P=pair_list(n)
    E=lambda keep: BlockOp(group_labels(S_,keep)).dense()
    star=lambda v:[p for p in P if v in p]; off=lambda th:[p for p in P if not set(p)&set(th)]
    I=np.eye(N); Ev={v:E(mask(n,star(v))) for v in range(n)}
    Eth={th:E(mask(n,off(th))) for th in combinations(range(n),2)}
    S=sum(Ev.values()); Q=sum(I-M for M in Eth.values()); A=Q-S
    worst=0
    for w in range(n):
        Euw={u:E(mask(n,star(u)+star(w))) for u in range(n) if u!=w}
        Et={th:E(mask(n,off(th)+[(w,th[0]),(w,th[1])])) for th in combinations(range(n),2) if w not in th}
        Kw=sum(Ev[u]+Ev[w]-Euw[u] for u in Euw)
        Dlw=sum(Et[th]-Eth[th] for th in Et)
        Dw=sum(I-Eth[th] for th in Eth if w in th)
        Xw=Ev[w]+Dw+Dlw-Kw
        Qw=sum(I-Et[th] for th in Et)                 # fibre Curveball Q^{(w)}
        for _ in range(5):
            f=rng.standard_normal(N); f-=f.mean()
            m=Ev[w]@f; h=f-m
            H=h@(Q-Qw)@h+sum(np.sum(((I-Ev[u])@(Euw[u]@h))**2) for u in Euw)
            rhs=2*m@m+m@A@m+H+2*(A@m)@h
            worst=max(worst,abs(f@Xw@f-rhs)/max(1,abs(rhs)))
    print("".join(map(str,seq)),N,"max relative error of the split identity:",worst)
