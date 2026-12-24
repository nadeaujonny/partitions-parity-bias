"""Multiplicative degree-Kirchhoff index sum_{i<j} d_i d_j R_ij of barbells B(a,b;N): exact formula, eigenvalue check, expansion, best barbell."""
import sympy as sp
a,b,N,n=sp.symbols('a b N n',positive=True)
D=lambda a:a*(a-1)+1
A=lambda a:2*(a-1)**2/a
I=lambda a:2*(a-1)/a*((a-1)**2*(a-2)+2*a*(a-1))
P=(N+1)*D(a)*D(b)+N*(N+1)*(D(a)+D(b))+sp.Rational(2,3)*(N-1)*N*(N+1)+A(a)*(D(b)+2*N)+A(b)*(D(a)+2*N)+(I(a)+I(b))/2
def direct(x,y,N_):
    import numpy as np
    v=x+y+N_;M=np.zeros((v,v));M[:x,:x]=1;M[x:x+y,x:x+y]=1;p=[0]+list(range(x+y,v))+[x]
    for i in range(len(p)-1):M[p[i],p[i+1]]=M[p[i+1],p[i]]=1
    np.fill_diagonal(M,0);d=M.sum(1);w=np.sort(np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d))))[:-1];return d.sum()*(1/(1-w)).sum()
if __name__=="__main__":
    f=sp.lambdify((a,b,N),P)
    print('check against eigenvalues:',max(abs(f(*map(float,t))/direct(*t)-1) for t in [(3,3,1),(4,6,3),(7,7,8),(20,21,22),(5,5,0),(9,4,30)]))
    z=sp.symbols('z')
    for e in (0,1,2):
        h=sp.cancel(P.subs({a:(n-N+e)/2,b:(n-N-e)/2},simultaneous=True).subs(N,n/5+z));o=[]
        for k in (5,4,3):
            l=sp.limit(h/n**k,n,sp.oo);o.append(sp.expand(l));h=sp.cancel(h-l*n**k)
        print('Delta =',e,'coefficients of n^5, n^4, n^3:',o)
    x=sp.symbols('x');G=(x+1)*((n-x)**2/4-(n-x)/2+x+1)**2;g=sp.expand(G.subs(x,n/5+z));print('G(n/5+z):',[sp.Poly(g,n).coeff_monomial(n**k) for k in (5,4,3)])
    bad=[]
    for v in range(9,401):
        L=sorted(((f(float(p),float(r),float(v-p-r)),p,r,v-p-r) for p in range(1,v) for r in range(1,p+1) if v-p-r>=0 and 2 not in (p,r)),reverse=True)[:2]
        t=v//5;s_=v-t
        if L[0][1:]!=((s_+1)//2,s_//2,t): bad.append((v,L[0][1:]))
    print('9<=n<=400, best barbell is not N=floor(n/5) with balanced cliques:',bad)
    print('best barbell / B(n/3,n/3;n/3):',[(v,round(max(f(float(p),float(r),float(v-p-r)) for p in range(3,v) for r in range(3,p+1) if v-p-r>=0)/f(*[v/3]*3),4)) for v in (6,9,12,30,99,300)],'limit',round(16/3125*243,4))
    k=sp.symbols('k');q=sp.factor(sp.cancel(P.subs({a:k+1,b:k+1,N:k-2},simultaneous=True)-P.subs({a:k,b:k,N:k},simultaneous=True)));print('B(k+1,k+1;k-2)-B(k,k;k) =',q,'; numerator at k=j+2:',sp.expand(sp.numer(q).subs(k,k+2)))
