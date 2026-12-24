"""Exact checks for kemeny-barbell.tex: the D, a_1, I form of (exact), closed forms, limits, expansion, highest-degree part."""
from barbell import *
K,m=formula()
D=lambda a:a*(a-1)+1
A=lambda a:2*(a-1)**2/a
I=lambda a:2*(a-1)/a*((a-1)**2*(a-2)+2*a*(a-1))
four=2*(N+1)*D(a)*D(b)+2*N*(N+1)*(D(a)+D(b))+sp.Rational(4,3)*(N-1)*N*(N+1)+2*A(a)*(D(b)+2*N)+2*A(b)*(D(a)+2*N)+I(a)+I(b)
print('formula (exact):',sp.cancel(four/(2*(D(a)+D(b)+2*N))-K)==0)
k,s,x,y,z=sp.symbols('k s x y z')
at=lambda p,q,r:K.subs({a:p,b:q,N:r},simultaneous=True)
print('n=3k  ',sp.cancel(at(k,k,k)-(3*k**6+3*k**5+23*k**4-27*k**3+31*k**2-39*k+24)/(6*k*(k**2+1)))==0)
print('n=3k+1',sp.cancel(at(k,k,k+1)-(3*k**6+6*k**5+29*k**4-12*k**3+55*k**2-72*k+48)/(6*k*(k**2+2)))==0)
print('n=3k-1:',sp.factor(sp.cancel(at(k,k,k-1))),sp.cancel(at(k,k,k-1)-(3*k**5+17*k**3-30*k**2+7*k+6)/(6*k**2))==0)
W=at(k+1,k+1,k)
print('limits',sp.limit(sp.cancel(W-at(k+1,k,k+1)),k,sp.oo),sp.limit(sp.cancel(W-at(k,k,k+2)),k,sp.oo))
h=K.subs({a:s*(1+x)/2,b:s*(1-x)/2,N:y*s},simultaneous=True)
print('highest degree part / s^3:',sp.factor(sp.limit(sp.cancel(h)/s**3,s,sp.oo)))
for e in (0,1):
    g=sp.cancel(K.subs({a:(n-N+e)/2,b:(n-N-e)/2},simultaneous=True).subs(N,n/3+z));o=[]
    for j in (3,2,1):
        l=sp.limit(g/n**j,n,sp.oo);o.append(sp.expand(l));g=sp.cancel(g-l*n**j)
    print('Delta =',e,'coefficients of n^3, n^2, n:',o)
print('B(3,3;1), P7:',at(3,3,1),at(2,2,3))
