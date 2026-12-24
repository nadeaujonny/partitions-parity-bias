"""Random structured changes of the best barbell, n=20..60: does Kemeny's constant ever grow?"""
from barbell import *
import numpy as np
def Kd(M):
    d=M.sum(1)
    if d.min()==0: return -1
    w=np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d)))[:-1]
    return -1 if w[-1]>1-1e-11 else float((1/(1-w)).sum())
def bar(x,y,r):
    v=x+y+r;M=np.zeros((v,v));M[:x,:x]=1;M[x:x+y,x:x+y]=1;p=[0]+list(range(x+y,v))+[x]
    for i in range(len(p)-1):M[p[i],p[i+1]]=M[p[i+1],p[i]]=1
    np.fill_diagonal(M,0);return M
f=sp.lambdify((a,b,N),formula()[0]);rng=np.random.default_rng(11);worst=1e9;cnt=0
for t in range(20000):
    v=int(rng.integers(20,61));k=(v+1)//3;B=f(float(k),float(k),float(v-2*k))
    x=k+int(rng.integers(-2,3));y=k+int(rng.integers(-2,3));M=bar(x,y,v-x-y);base=M.copy()
    for _ in range(int(rng.integers(0,5))):
        i,j=rng.choice(v,2,replace=False);r=rng.random()
        if r<.35: M[i,j]=M[j,i]=1-M[i,j]
        elif r<.55: M[i]=0;M[:,i]=0;M[i,j]=M[j,i]=1            # leaf
        elif r<.75: M[i]=M[j];M[i,i]=0;M[:,i]=M[i];M[i,j]=M[j,i]=1 # twin
        else: # vertex i joined to a random part of the neighbourhood of j
            q=M[j]*(rng.random(v)<rng.random());q[i]=0;M[i]=q;M[:,i]=q;M[i,j]=M[j,i]=1
    if (M==bar(k,k,v-2*k)).all(): continue
    q=Kd(M)
    if q<0: continue
    cnt+=1
    if B-q<worst: worst=B-q;print(v,(x,y),'edges',int(M.sum()/2),'best barbell minus this graph',round(worst,6),flush=True)
print('connected graphs tested',cnt,'smallest gap',worst,'(0 up to rounding means an isomorphic copy)')
