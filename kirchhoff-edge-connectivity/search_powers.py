"""Local search for the maximum of sum mu_i^(-s) (for s = 0: of -sum log mu_i) over all weights with cuts >= 1, n = 4..7. In every case the best\nvalue found is that of the cycle (s < 1) or of the path (s > 1)."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
rng=np.random.default_rng(3)
def setup(k):
    E=list(itertools.combinations(range(k),2))
    C=np.array([[-1.0 if ((S>>a)&1)!=((S>>b)&1) else 0. for a,b in E] for S in range(1,2**(k-1))]); return E,C
def lapl(c,E,k):
    L=np.zeros((k,k))
    for w,(a,b) in zip(c,E): L[a,a]+=w;L[b,b]+=w;L[a,b]-=w;L[b,a]-=w
    return L
def val(c,E,k,s):
    w,U=np.linalg.eigh(lapl(c,E,k)); w=w[1:];U=U[:,1:]
    if s==0: v=-np.log(w).sum(); d=-1/w
    else: v=(w**-s).sum(); d=-s*w**(-s-1)
    M=(U*d)@U.T; g=np.array([M[a,a]+M[b,b]-2*M[a,b] for a,b in E]); return v,g
for k in (4,5,6,7):
    E,C=setup(k)
    path=np.array([1. if b==a+1 else 0 for a,b in E]); cyc=np.array([.5 if b==a+1 or (a,b)==(0,k-1) else 0 for a,b in E])
    for s in (0,.25,.5,.9,1,1.1,1.5,2,4):
        best=(-1e9,None)
        for it in range(60):
            obj=rng.random(len(E))**rng.choice([.3,1,3]); last=-1e9
            for step in range(40):
                r=linprog(obj,A_ub=C,b_ub=-np.ones(len(C)),bounds=(0,None),method='highs'); v,g=val(r.x,E,k,s)
                if v<=last+1e-10: break
                last=v;obj=-g+0*obj
            if last>best[0]: best=(last,np.sort(r.x[r.x>1e-9]).round(3))
        p=val(path,E,k,s)[0];q=val(cyc,E,k,s)[0]
        print(k,s,'path-cyc %+.5f'%(p-q),'best-max(path,cyc) %+.2e'%(best[0]-max(p,q)),flush=True)
