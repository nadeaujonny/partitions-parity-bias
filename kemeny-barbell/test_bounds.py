"""Test the two key estimates (fine) and (finer) of the note on perturbed barbells: K and the relaxation time against the
right-hand sides without error terms.  Differences should be O(n^{3/2}) resp. o(n^2) from above; we print (value - bound)/n."""
import numpy as np
rng=np.random.default_rng(3)
def run(n,s1,s2,k1,k2,miss,off):
    # cores 0..s1-1, s1..s1+s2-1; path vertices after; off = number of path vertices moved off the path (leaves / twins)
    M=np.zeros((n,n));M[:s1,:s1]=1;M[s1:s1+s2,s1:s1+s2]=1;np.fill_diagonal(M,0)
    U=list(range(s1+s2,n));N=len(U);P=U[:N-off];O=U[N-off:]
    for x,y in zip(P,P[1:]):M[x,y]=M[y,x]=1
    M[P[0],:k1]=M[:k1,P[0]]=1;M[P[-1],s1:s1+k2]=M[s1:s1+k2,P[-1]]=1
    for o in O:
        j=int(rng.integers(1,len(P)-1));t=[P[j]] if rng.random()<.5 else [P[j-1],P[j+1]]
        for x in t:M[o,x]=M[x,o]=1
    c=0
    while c<miss:
        b=int(rng.integers(2));lo,hi=(0,s1) if b==0 else (s1,s1+s2);x,y=rng.integers(lo,hi,2)
        if x!=y and M[x,y]:M[x,y]=M[y,x]=0;c+=1
    d=M.sum(1);w=np.sort(np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d))))[:-1]
    K=(1/(1-w)).sum();T=1/(1-w[-1]);m=d.sum()/2;D=s1-s2;ep=m-(s1*(s1-1)+s2*(s2-1))/2+miss
    xi=ep-N-1;tau=off if off else 2-1/k1-1/k2
    g=(N+1)/2*((n-N)**2/4-(n-N)/2+N+1)
    rhs=g-3/8*D*D*N-miss*N/2+(N+1)*xi/2-tau*m/2
    return (K-rhs)/n,(T-(rhs-N*N/3))/n
for n in (150,300,600,1200):
    A=[];B=[]
    for _ in range(40 if n<700 else 8):
        s1=n//3+int(rng.integers(-3,4));s2=n//3+int(rng.integers(-3,4));f=int(rng.integers(0,4))
        k=(1,1) if f else tuple(int(x) for x in rng.integers(1,max(2,n//50)+1,2))
        r=run(n,s1,s2,*k,int(rng.integers(0,n//10)),f)
        A.append(r[0]);B.append(r[1]) if f==0 else None
    print(n,'K: (value-bound)/n in [%.3f, %.3f]'%(min(A),max(A)),'  relaxation (f=0): [%.3f, %.3f]'%(min(B),max(B)),flush=True)
