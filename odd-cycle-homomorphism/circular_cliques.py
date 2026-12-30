import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(0)
def adj(N,S):
    return np.array([[1. if (i-j)%N in S else 0. for j in range(N)] for i in range(N)])
def vals(H,z):
    s=np.exp(z-z.max());s/=s.sum();r=np.sqrt(s);l=np.linalg.eigvalsh(H*np.outer(r,r))
    d=H@s; q=np.linalg.eigvalsh(H*np.outer(r,r)+np.diag(d))[0]
    # signless: also eigenvalue d_i for vectors supported in one class
    return l[0]+l[-1],q,min(q,d.min()),s
def best(H,w,T=14):
    b=0;bs=None;N=len(H)
    for t in range(T):
        z=rng.normal(size=N)*[.1,1,2,3][t%4]
        f=lambda z:-1e3*vals(H,np.maximum(z,z.max()-25))[w]
        r=minimize(f,z,method='BFGS',options=dict(maxiter=800));r=minimize(f,r.x,method='Nelder-Mead',options=dict(maxiter=8000,maxfev=8000,xatol=1e-7,fatol=1e-12))
        if -r.fun/1e3>b:b=-r.fun/1e3;bs=vals(H,np.maximum(r.x,r.x.max()-25))[3]
    return b,bs
for k in(2,3,4,5):
    K=2*k+1;B=4*np.sin(np.pi/2/K)**2/K
    H=adj(4*k,{2*k-1,2*k,2*k+1})
    for w in(0,1):
        b,s=best(H,w);print('Mobius k',k,['adj','q'][w],round(b/B,7),np.round(s*K,3),flush=True)
for k in(3,4,5):   # Andrasfai graphs, triangle-free
    N=3*k-1;H=adj(N,set(range(k,2*k)))
    B=4*np.sin(np.pi/10)**2/5
    b,s=best(H,0);print('Andrasfai',k,round(b/B,6),np.round(s*5,3),flush=True)
