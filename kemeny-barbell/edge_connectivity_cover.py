# Usage: python3 edge_connectivity_cover.py lambda [seed]
# exact cover value: periodic gaps g (period p), choose distinct intervals (periodic, multiplicity <=1) covering each cut >= L times, min sum g(I)^2 ; ratio to mean(g)^2 per cut
import numpy as np, sys, time
from scipy.optimize import linprog, minimize
def setup(p,L,J=7):
    I=[(i,l) for i in range(p) for l in range(1,J+1)]
    A=np.zeros((p,len(I)))
    for k,(i,l) in enumerate(I):
        for q in range(l):A[(i+q)%p,k]+=1
    return I,A
def val(g,A,L,ret=False):
    ln=g@A
    r=linprog(ln**2,A_ub=-A,b_ub=-L*np.ones(len(g)),bounds=(0,1),method='highs')
    f=r.fun/len(g)/g.mean()**2
    return (f,r.x) if ret else f
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0); L=int(sys.argv[1]); T=time.time()
for p in (3,4,5,6,7,8,9):
    I,A=setup(p,L); best=(9e9,None)
    t0=time.time()
    while time.time()-t0<7:
        g=rng.exponential(1,p)*(rng.random(p)<.85)+.05
        # alternate: fix cover x -> best g is a convex QP: min g'Mg s.t. sum g = p, g>=0
        for it in range(25):
            f,x=val(g,A,L,True); M=(A*x)@A.T
            e=np.linalg.solve(M+1e-9*np.eye(p),np.ones(p)); g2=np.maximum(e/e.sum()*p,0)
            if np.abs(g2-g).max()<1e-9:break
            g=g2
        if f<best[0]-1e-9:best=(f,g/g.mean(),x)
    print(L,p,round(best[0],5),best[1].round(3),[I[k] for k in range(len(I)) if best[2][k]>.5] if best[0]<{2:3,3:5,4:8,5:11,6:14}[L]-1e-6 else '',flush=True)
