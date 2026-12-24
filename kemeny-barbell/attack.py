"""Annealing over connected graphs, n=11..18: does any graph beat the best barbell?"""
import numpy as np, sys
from barbell import *
f=sp.lambdify((a,b,N),formula()[0])
def best(n): p=(n+1)//3; return f(float(p),float(p),float(n-2*p))
def Kd(M):
    d=M.sum(1)
    if d.min()==0: return -1
    w=np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d)))[:-1]
    return -1 if w[-1]>1-1e-10 else float((1/(1-w)).sum())
rng=np.random.default_rng(5)
for n_ in range(11,19):
    B=best(n_);top=[]
    for run in range(12):
        M=(np.triu(rng.random((n_,n_))<rng.uniform(.15,.7),1)).astype(float);M+=M.T;k=Kd(M);bk=k;T=.12*B
        for it in range(12000):
            Q=M.copy();r=rng.random()
            if r<.6: i,j=rng.choice(n_,2,replace=False);Q[i,j]=Q[j,i]=1-Q[i,j]
            elif r<.8: # move an edge end
                i,j,l=rng.choice(n_,3,replace=False);Q[i,j],Q[i,l]=Q[i,l],Q[i,j];Q[j,i],Q[l,i]=Q[i,j],Q[i,l]
            else: # make i a copy of j, or a leaf at j
                i,j=rng.choice(n_,2,replace=False);Q[i]=Q[j] if rng.random()<.6 else 0;Q[i,i]=0;Q[:,i]=Q[i];Q[i,j]=Q[j,i]=1
            q=Kd(Q)
            if q>k or (q>0 and rng.random()<np.exp((q-k)/T)): M,k=Q,q;bk=max(bk,k)
            T=max(T*.9993,1e-4)
        top.append(bk)
    print(n_,'barbell',round(B,6),'best found',round(max(top),6),'runs reaching it',sum(t>B-1e-7 for t in top),'exceeds',max(top)>B+1e-7,flush=True)
