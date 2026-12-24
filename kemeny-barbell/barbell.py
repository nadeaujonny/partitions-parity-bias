"""Kemeny's constant of the simple random walk on the barbell B(a,b,N): K_a and K_b joined by a path with N inner vertices (N+1 edges). Exact formula, expansion, best barbell."""
import sympy as sp
from fractions import Fraction as F
a,b,N,n=sp.symbols('a b N n',positive=True)
def formula():
    # K = (1/4m) sum_{u,v} d_u d_v R_uv.  parts: clique minus port, port, path vertices
    m=a*(a-1)/2+b*(b-1)/2+N+1; l=N+1; j,k=sp.symbols('j k')
    def cl(x): # (mass, first moment of resistance to the port, ordered internal sum) for the clique with its port (degree x)
        q=(x-1)*(x-1); return q+x, q*sp.Rational(2)/x, (x-1)*(x-2)*(x-1)**2*2/x+2*(x-1)*(x-1)*x*2/x
    A,Am,Ai=cl(a);B,Bm,Bi=cl(b)
    pth=sp.summation(2*(A*j+Am),(j,1,N))+sp.summation(2*(B*j+Bm),(j,1,N)); pp=sp.summation(4*j*(N-j)*2,(j,1,N-1))
    return sp.factor(sp.together((2*(A*B*l+Am*B+Bm*A)+Ai+Bi+2*pth+pp)/(4*m))),m
def direct(x,y,N_):
    import numpy as np
    v=x+y+N_;M=np.zeros((v,v))
    M[:x,:x]=1;M[x:x+y,x:x+y]=1;p=[0]+list(range(x+y,v))+[x]
    for i in range(len(p)-1):M[p[i],p[i+1]]=M[p[i+1],p[i]]=1
    np.fill_diagonal(M,0);d=M.sum(1);w=np.sort(np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d))))[:-1];return float((1/(1-w)).sum())
if __name__=="__main__":
    K,m=formula();print('K =',K)
    f=sp.lambdify((a,b,N),K)
    for t in ((3,3,1),(4,6,3),(7,7,8),(20,21,22),(5,5,0)): print(t,f(*map(float,t)),direct(*t))
    z,d,x=sp.symbols('z d x')
    g=sp.cancel(K.subs({a:(n-N)/2,b:(n-N)/2},simultaneous=True).subs(N,n/3+z));out=[]
    for k in (3,2,1):
        l=sp.limit(g/n**k,n,sp.oo);out.append(sp.expand(l));g=sp.cancel(g-l*n**k)
    print('a=b, N=n/3+z: n^3*',out[0],'+ n^2*',out[1],'+ n*(',out[2],') + O(1)')
    g=sp.cancel((K.subs({a:N+z-1,b:N+z-d+1},simultaneous=True)-K.subs({a:N+z,b:N+z-d},simultaneous=True))/N);print('K(a-1,b+1)-K(a,b), a-b=d: N *',sp.factor(sp.limit(g,N,sp.oo)))
    for v in list(range(6,31))+[100,101,102,103,104,105,1000,1001,1002]:
        c=sorted(((f(float(p),float(q),float(v-p-q)),p,q,v-p-q) for p in range(max(2,v//3-4),v//3+5) for q in range(max(2,p-3),p+1) if v-p-q>=0),reverse=True)[:2];print(v,[(round(t[0],4),)+t[1:] for t in c])
