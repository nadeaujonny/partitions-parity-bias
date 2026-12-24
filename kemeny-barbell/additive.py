"""Additive degree-Kirchhoff index sum_{i<j} (d_i+d_j) R_ij = sum_x d_x sum_y R_xy of barbells B(a,b;N)."""
import sympy as sp
a,b,N,n=sp.symbols('a b N n',positive=True)
# sum_x d_x sum_y R_xy.  clique of order a with port w: nonports a-1 of degree a-1, port degree a; R=2/a inside.
l=N+1
def S():
    # positions: clique A port at 0, path 1..N, port B at l.  F(j)=sum_y R(point at position j on path, y)
    j=sp.symbols('j')
    F=lambda t: (a-1)*(t+2/a)+t+t*(t-1)/2+(N-t)*(N-t+1)/2+(l-t)+(b-1)*(l-t+2/b)
    FA0=(a-1)*2/a+N*(N+1)/2+l+(b-1)*(l+2/b)   # port A
    FAn=(a-1)*2/a+N*(N+1)/2+N*2/a+(l+2/a)+(b-1)*(l+2/a+2/b)
    FB0=(b-1)*2/b+N*(N+1)/2+l+(a-1)*(l+2/a)
    FBn=(b-1)*2/b+N*(N+1)/2+N*2/b+(l+2/b)+(a-1)*(l+2/a+2/b)
    return (a-1)**2*FAn+a*FA0+(b-1)**2*FBn+b*FB0+2*sp.summation(sp.expand(F(j)),(j,1,N))
P=sp.factor(sp.together(S()))
def direct(x,y,N_):
    import numpy as np
    v=x+y+N_;M=np.zeros((v,v));M[:x,:x]=1;M[x:x+y,x:x+y]=1;p=[0]+list(range(x+y,v))+[x]
    for i in range(len(p)-1):M[p[i],p[i+1]]=M[p[i+1],p[i]]=1
    np.fill_diagonal(M,0);d=M.sum(1);G=np.linalg.pinv(np.diag(d)-M,rcond=1e-10);R=np.diag(G)[:,None]+np.diag(G)-2*G;return float(d@R.sum(1))
if __name__=="__main__":
    f=sp.lambdify((a,b,N),P)
    print('P =',P);print('largest relative difference to direct computation:',max(abs(f(*map(float,t))/direct(*t)-1) for t in [(3,3,1),(4,6,3),(7,7,8),(5,5,0),(9,4,30),(20,21,22)]))
    z,k=sp.symbols('z k')
    for e in (0,1,2):
        h=sp.cancel(P.subs({a:(n-N+e)/2,b:(n-N-e)/2},simultaneous=True).subs(N,n/3+z));o=[]
        for i in (4,3,2):
            c=sp.limit(h/n**i,n,sp.oo);o.append(sp.expand(c));h=sp.cancel(h-c*n**i)
        print('Delta =',e,'coefficients of n^4, n^3, n^2:',o)
    at=lambda p,q,r:P.subs({a:p,b:q,N:r},simultaneous=True)
    print('n=3k: value =',sp.factor(sp.cancel(at(k,k,k))))
    t=sp.factor(sp.cancel(at(k+1,k,k)-at(k,k,k+1)));print('n=3k+1, tie at order n^2: B(k+1,k;k)-B(k,k;k+1) =',t,'~',sp.limit(t/k,k,sp.oo),'k')
    bad=[]
    for v in range(6,401):
        L=sorted(((f(float(p),float(r),float(v-p-r)),p,r,v-p-r) for p in range(1,v) for r in range(1,p+1) if v-p-r>=0 and 2 not in (p,r)),reverse=True)[:2]
        t=(v+1)//3;s_=v-t
        if L[0][1:]!=((s_+1)//2,s_//2,t): bad.append((v,L[0][1:]))
    print('6<=n<=400, best barbell is not N=floor((n+1)/3) with balanced cliques:',bad)
