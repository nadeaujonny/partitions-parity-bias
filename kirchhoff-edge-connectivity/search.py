"""max Kirchhoff index over nonneg. weights with all cuts >= 1 on k nodes: Kf convex decreasing in weights, so max at vertices of the cut polyhedron.
random LP objectives -> vertices; also local ascent (linearize Kf: Frank-Wolfe style, converges to vertex)."""
import numpy as np, itertools, sys
from scipy.optimize import linprog
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
k=int(sys.argv[1]); E=list(itertools.combinations(range(k),2)); C=[]
for S in range(1,2**(k-1)):
    C.append([-1.0 if ((S>>a)&1)!=((S>>b)&1) else 0. for a,b in E])
C=np.array(C)
def Lp(c):
    L=np.zeros((k,k))
    for w,(a,b) in zip(c,E): L[a,a]+=w;L[b,b]+=w;L[a,b]-=w;L[b,a]-=w
    return np.linalg.pinv(L)
def kf(c): return k*np.trace(Lp(c))
def grad(c):
    P=Lp(c);Q=P@P; return np.array([-k*(Q[a,a]+Q[b,b]-2*Q[a,b]) for a,b in E])
T=(k**3-k)/6; best={}
for it in range(int(sys.argv[3]) if len(sys.argv)>3 else 300):
    obj=rng.random(len(E))**rng.choice([.3,1,3])
    last=None
    for step in range(50):
        r=linprog(obj,A_ub=C,b_ub=-np.ones(len(C)),bounds=(0,None),method='highs'); c=r.x
        v=kf(c)
        if last is not None and v<=last+1e-9: break
        last=v; obj=-grad(c)  # maximise linearization
    key=(round(v/T,6),tuple(sorted(np.round(c[c>1e-9],3))))
    best[key]=best.get(key,0)+1
print(k,"target ratio 1; top local maxima:")
for q in sorted(best,reverse=True)[:12]: print(q,best[q])
