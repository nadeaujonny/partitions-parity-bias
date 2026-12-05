# -S(e^{-z}) for BCN's F^{ou}_{ed} identity, via Euler-Maclaurin (BCN Prop 2.4): check -S-1 = 2z + O(z^2) uniformly in cones
from sympy import Rational as R, bernoulli, symbols, exp, diff, factorial, series, expand
x,w,z=symbols('x w z')
f=exp(-24*x**2); N=8
eps={R(5,24):1,R(7,24):1,R(11,24):1,R(25,24):1,R(13,24):-1,R(17,24):-1,R(19,24):-1,R(23,24):-1}
assert sum(eps.values())==0
P=sum(-e*bernoulli(n+1,a)*diff(f,x,n).subs(x,0)/factorial(n+1)*w**n for a,e in eps.items() for n in range(N))
tot=expand(P*series(exp(w**2/24),w,0,N).removeO())
tot=sum(tot.coeff(w,k)*w**k for k in range(N))
print('-S(e^-z) =',tot.subs(w,z**R(1,2)))
