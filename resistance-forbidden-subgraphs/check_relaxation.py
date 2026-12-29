"""Relaxation time and Kemeny constant of the walk on the barbell-type chain: complete r-partite graphs on about n/3 vertices at both ends of a chain
of complete r-partite clusters. Prints (order, clusters, relaxation time / asymptotic bound, Kemeny constant / the same bound)."""
import numpy as np, scipy.linalg as sl
def run(r,delta,lam,n):
    q=-(-delta//(r-1)); m=max(lam,delta-lam); k=max(1,(n//3)//(r*q+1)); s=(n-k*(r*q+1)-1)//(2*r)
    idx=0;B=[]
    for p in [s]+[q]*k+[s]:
        B.append([list(range(idx+i*p,idx+(i+1)*p)) for i in range(r)]); idx+=r*p
    T=idx+k+1; A=np.zeros((T,T))
    for b in B:
        for i in range(r):
            for j in range(r):
                if i!=j: A[np.ix_(b[i],b[j])]=1
    for i in range(k+1):
        v=idx+i; L=sum(B[i][:r-1],[])[:m]; R=sum(B[i+1][:r-1],[])[:lam]
        A[v,L]=A[L,v]=1; A[v,R]=A[R,v]=1
    d=A.sum(1); assert d.min()>=delta
    S=A/np.sqrt(np.outer(d,d)); w=sl.eigh(S,eigvals_only=True)[:-1]
    Ph=1/lam+1/max(lam,delta-lam); B=((r-1)/r)**2*T**3*Ph/(54*delta)
    return T,k,round(float(1/(1-w[-1])/B),3),round(float((1/(1-w)).sum()/B),3)
if __name__=="__main__":
    for r,delta,lam in ((2,10,1),(2,10,5),(2,10,10),(3,10,5)):
        print(r,delta,lam,[run(r,delta,lam,n) for n in (600,1500,3000)])
