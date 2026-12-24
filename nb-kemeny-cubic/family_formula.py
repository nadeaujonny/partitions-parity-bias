"""Exact K_E of two cliques K_{s1}, K_{s2} joined by a chain of L copies of K_4 (single links, two different vertices of each K_4).
All current between different parts passes the nodes of the links, so resistances add along the chain. The clique sums are found as
rational functions of s by exact computation for small s and checked at further values."""
from fractions import Fraction as F
import sympy as sp, sys
def solve(A,B):
    n=len(A);M=[A[i][:]+B[i][:] for i in range(n)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[p]=M[p],M[i];q=M[i][i];M[i]=[z/q for z in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0: f=M[r][i];M[r]=[x-f*y for x,y in zip(M[r],M[i])]
    return [r[n:] for r in M]
def block(s,ports):
    """K_s whose vertices in `ports` carry one link each. returns (sum_e R(e,link i)) , ordered sum of R_ef, sum of q_e, R(link,link')"""
    d=[s-1+ports.count(v) for v in range(s)];h=[F(1,2)-F(1,x) for x in d];E=[(u,v) for u in range(s) for v in range(u)]
    L=[[F(0)]*s for _ in range(s)]
    for u,v in E:
        g=1/(h[u]+h[v]);L[u][u]+=g;L[v][v]+=g;L[u][v]-=g;L[v][u]-=g
    G=solve([[L[i][j]+F(1,s) for j in range(s)] for i in range(s)],[[F(int(i==j)) for j in range(s)] for i in range(s)])
    W=[{u:h[v]/(h[u]+h[v]),v:h[u]/(h[u]+h[v])} for u,v in E];se=[h[u]*h[v]/(h[u]+h[v]) for u,v in E]
    g=lambda a,b:sum(x*y*G[i][j] for i,x in a.items() for j,y in b.items())
    D=[se[i]+g(W[i],W[i]) for i in range(len(E))]
    I=2*sum((D[i]+D[j]-2*g(W[i],W[j]) for i in range(len(E)) for j in range(i)),F(0))
    a=[sum((D[i]+G[p][p]+h[p]-2*g(W[i],{p:F(1)}) for i in range(len(E))),F(0)) for p in ports]
    q=sum(((1-(G[u][u]+G[v][v]-2*G[u][v])/(h[u]+h[v]))/(h[u]+h[v]) for u,v in E),F(0))
    t=h[ports[0]]+h[ports[1]]+G[ports[0]][ports[0]]+G[ports[1]][ports[1]]-2*G[ports[0]][ports[1]] if len(ports)==2 else None
    return a,I,q,t
s=sp.symbols('s')
def fit(vals,name):
    xs=sorted(vals);V={x:sp.Rational(vals[x].numerator,vals[x].denominator) for x in xs}
    den=s*(s-1)*(s**3-3*s**2+s-1)*(s**2-s-1)     # try polynomial numerators over products of small factors
    for p in range(0,3):
        for D in ((s**3-3*s**2+s-1)**p,(s**3-3*s**2+s-1)**p*(s-2)*(s-1),(s**3-3*s**2+s-1)**p*(s-3)*(s-2)*(s-1)*s):
            k=len(xs)-3
            f=sp.interpolate([(x,V[x]*D.subs(s,x)) for x in xs[:k]],s)
            if sp.degree(f,s)<k-2 and all(f.subs(s,x)==V[x]*D.subs(s,x) for x in xs):
                f=sp.factor(sp.cancel(f/D));print(name,'=',f,'  (fits',len(xs),'values)');return f
    raise SystemExit('no fit '+name)
B={x:block(x,[0]) for x in range(4,20)}
a=fit({x:B[x][0][0] for x in B},'a(s)');I=fit({x:B[x][1] for x in B},'I(s)');Q=fit({x:B[x][2] for x in B},'Q(s)')
k4=block(4,[0,1]);S=lambda f:sp.Rational(f.numerator,f.denominator);al,be,q4,r4=S(k4[0][0]),S(k4[1]),S(k4[2]),S(k4[3]);print('K4:',al,be,q4,r4)
def formula():
    s1,s2,L=sp.symbols('s1 s2 L');r=r4;M=lambda x:x*(x-1)/2;j,k=sp.symbols('j k')
    m=M(s1)+M(s2)+7*L+1; A=lambda f,x:f.subs(s,x)
    T=A(I,s1)+A(I,s2)+L*be
    cross=A(a,s1)*M(s2)+A(a,s2)*M(s1)+M(s1)*M(s2)*r*L                            # clique - clique
    links=sp.summation(A(a,s1)+M(s1)*r*j,(j,0,L))+sp.summation(A(a,s2)+M(s2)*r*j,(j,0,L))   # clique - link nodes
    cl4=sp.summation(6*A(a,s1)+M(s1)*(6*r*j+al),(j,0,L-1))+sp.summation(6*A(a,s2)+M(s2)*(6*r*j+al),(j,0,L-1))
    ll=sp.summation(r*j*(L+1-j),(j,1,L)); l4=2*sp.summation((6*r*j+al)*(L-j),(j,0,L-1))
    k44=sp.summation((36*r*(j-1)+12*al)*(L-j),(j,1,L-1))
    R=T+2*(cross+links+cl4+ll+l4+k44); q=A(Q,s1)+A(Q,s2)+L*q4
    return s1,s2,L,sp.together((2*R+2*m**2+m*q-m)/(2*m)),m
if __name__=="__main__":
    s1,s2,L,K,m=formula()
    from family_values import K as Kf,barbell
    for x,y,l in ((5,5,1),(6,9,3),(12,7,4),(74,75,13),(75,75,13)):
        print((x,y,l),float(K.subs({s1:x,s2:y,L:l})),Kf(*barbell(x,y,l)))
    x,b,D=sp.symbols('x b D')
    f=sp.lambdify((s1,s2,L),K,'math')
    print('best (s1,s2,L) for some n and the difference to the best unbalanced or shifted one:')
    for n in (202,203,300,500,1000,3000,10000):
        c=sorted(((f(u,n-4*l-u,l),u,n-4*l-u,l) for l in range(max(1,n//12-8),n//12+9) for u in range((n-4*l)//2-3,(n-4*l)//2+1)),reverse=True)[:2];print(n,c)
    # difference when the cliques are balanced: K(u,u,L)-K(u+d,u-d,L) etc. as L -> infinity with s = 4L + c
    c=sp.symbols('c')
    for d1,d2,e1,e2,name in ((0,0,1,-1,'(s,s) - (s+1,s-1)'),(1,0,2,-1,'(s+1,s) - (s+2,s-1)'),(0,0,2,-2,'(s,s) - (s+2,s-2)')):
        g=sp.cancel(K.subs({s1:4*L+c+d1,s2:4*L+c+d2},simultaneous=True)-K.subs({s1:4*L+c+e1,s2:4*L+c+e2},simultaneous=True));p,q=sp.fraction(g)
        print(name,': leading term',sp.limit(g/L,L,sp.oo),'* L')
    # second-order term and best L: n = 2s+4L
    n,z=sp.symbols('n z')
    g=sp.cancel(K.subs({s1:(n-4*L)/2,s2:(n-4*L)/2},simultaneous=True).subs(L,n/12+z));p,q=sp.fraction(g)
    ser=[];g2=g
    for k in (3,2,1):
        l=sp.limit(g2/n**k,n,sp.oo);ser.append(sp.factor(sp.expand(l)));g2=sp.cancel(g2-l*n**k)
    print('K for s1=s2, L=n/12+z :  n^3 *',ser[0],'+ n^2 *',ser[1],'+ n *',ser[2],'+ O(1)')
