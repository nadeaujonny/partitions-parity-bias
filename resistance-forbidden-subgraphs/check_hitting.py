import numpy as np
# Largest hitting time in K_{r+1}-free graphs: a complete r-partite graph on about 2n/3 vertices at one end of a chain
# of complete r-partite clusters. Prints (order, number of clusters, hitting time / asymptotic bound); needs about 1 GB.
def run(r,delta,lam,n):
    q=-(-delta//(r-1)); m=max(lam,delta-lam); a=n//3; k=max(1,a//(r*q+1)); N=n-k*(r*q+1); s=N//r
    V=[];part=[]
    idx=0; blocks=[]
    def block(p):
        nonlocal idx; B=[list(range(idx+i*p,idx+(i+1)*p)) for i in range(r)]; idx+=r*p; return B
    B=[block(s)]+[block(q) for _ in range(k)]; vs=list(range(idx,idx+k)); T=idx+k
    A=np.zeros((T,T))
    for b in B:
        for i in range(r):
            for j in range(r):
                if i!=j: A[np.ix_(b[i],b[j])]=1
    for i in range(k):
        L=sum(B[i][:r-1],[])[:m]; R=sum(B[i+1][:r-1],[])[:lam]
        A[vs[i],L]=A[L,vs[i]]=1; A[vs[i],R]=A[R,vs[i]]=1
    d=A.sum(1); assert d.min()>=delta
    y=B[-1][-1][-1]; keep=[i for i in range(T) if i!=y]
    h=np.linalg.solve(np.diag(d[keep])-A[np.ix_(keep,keep)],d[keep])
    Ph=1/lam+1/max(lam,delta-lam)
    return T,k,h.max()/((1-1/r)*4/27*T**3*Ph*(r-1)/(r*delta))
for r,delta,lam in ((2,10,1),(2,10,5),(2,10,10),(3,10,5)):
    print(r,delta,lam,[tuple(round(float(x),3) for x in run(r,delta,lam,n)) for n in (600,1500,3000,5000)])
