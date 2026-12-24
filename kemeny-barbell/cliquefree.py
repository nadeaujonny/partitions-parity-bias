"""Largest Kemeny constant without K_{r+1}: two complete r-partite cores joined by a path.  Exact rational values from resistances."""
from fractions import Fraction as F
from functools import lru_cache
import itertools,sys
def res(P,i,j,same): # resistance between a vertex of part i and one of part j in the complete multipartite graph with parts P
    s=sum(P)
    if same: return F(2,s-P[i])
    return F(P[i]-1,P[i]*(s-P[i]))+F(P[j]-1,P[j]*(s-P[j]))+(F(1,P[i])+F(1,P[j]))/s
@lru_cache(None)
def core(P,w): # port in part w; the port has degree +1.  returns D, a, I
    s=sum(P);r=len(P);D=sum(p*(s-p) for p in P)+1
    a=sum((s-P[j])*(P[j]*res(P,j,w,False) if j!=w else (P[j]-1)*res(P,w,w,True)) for j in range(r))
    I=F(0)
    for i in range(r):
        I+=(s-P[i])**2*P[i]*(P[i]-1)*res(P,i,i,True)
        for j in range(r):
            if j!=i: I+=(s-P[i])*(s-P[j])*P[i]*P[j]*res(P,i,j,False)
    return D,a,I+2*a   # extra degree of the port adds 2*sum_x d_x R_xw
def K(P,w,Q,v,N):
    D1,a1,I1=core(P,w);D2,a2,I2=core(Q,v)
    return (2*(N+1)*D1*D2+2*N*(N+1)*(D1+D2)+F(4*(N-1)*N*(N+1),3)+2*a1*(D2+2*N)+2*a2*(D1+2*N)+I1+I2)/(2*(D1+D2+2*N))
def turan(r,s): return tuple(sorted([s//r+(i<s%r) for i in range(r)],reverse=True))
def direct(P,w,Q,v,N):
    import numpy as np
    lab=[('a',i) for i,p in enumerate(P) for _ in range(p)]+[('b',i) for i,p in enumerate(Q) for _ in range(p)];n=len(lab)+N;M=np.zeros((n,n));m=len(lab)
    for i in range(m):
        for j in range(m): M[i,j]=lab[i][0]==lab[j][0] and lab[i]!=lab[j]
    p=[lab.index(('a',w))]+list(range(m,n))+[lab.index(('b',v))]
    for x,y in zip(p,p[1:]):M[x,y]=M[y,x]=1
    d=M.sum(1);e=np.sort(np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d))))[:-1];return float((1/(1-e)).sum())
if __name__=="__main__":
    for t in [((3,2),0,(2,2),1,3),((3,3,2),2,(4,3,3),0,5),((2,1),1,(5,4),0,2)]: print(t,float(K(*t)),direct(*t))
    for r in (2,3,4):
        for n in ([60+i for i in range(3*r)]+[600+i for i in range(3*r)]+[6000+i for i in range(3*r)]):
            L=[]
            for N in range(n//3-5,n//3+6):
                s=n-N
                for D in range(0,7):
                    if (s+D)%2: continue
                    P=turan(r,(s+D)//2);Q=turan(r,(s-D)//2)
                    for w in {0,r-1}:
                        for v in {0,r-1}: L.append((K(P,w,Q,v,N),sum(P),sum(Q),N,P[w]-n//(3*r),Q[v]-n//(3*r),P[w]==max(P),Q[v]==max(Q)))
            L.sort(key=lambda t:-t[0]);b=L[0];o=[x for x in L if x[1:4]!=b[1:4]][0]
            print('r=%d n=%d mod %d: s1,s2,N = %d,%d,%d ports in largest parts: %s %s; next (s1,s2,N)=%s, gap/n %.4f gap %.3f'%(r,n,n%(3*r),b[1],b[2],b[3],b[6],b[7],o[1:4],float((b[0]-o[0])/n),float(b[0]-o[0])))
