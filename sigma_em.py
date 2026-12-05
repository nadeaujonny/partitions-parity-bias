# Exact small-z expansion of sigma(zeta*e^{-z}), zeta=+-1, uniformly in cones R_Delta,
# via Andrews-Dyson-Hickerson's Hecke-type formula and Euler-Maclaurin (BCN Props 2.4, 2.5).
from sympy import Rational as R, bernoulli, symbols, exp, diff, factorial, series, expand, simplify, S
import itertools
y1,y2,w=symbols('y1 y2 w')
NMAX=8   # expansion to w^(NMAX-1)
def Q0(x1,x2): return R(3,2)*(x1+x2)**2-x2**2
F=exp(-16*Q0(y1,y2)); G=exp(-24*y1**2)
# derivatives of F, G at 0
dF={}
for n1 in range(NMAX):
    for n2 in range(NMAX-n1):
        dF[(n1,n2)]=diff(F,y1,n1,y2,n2).subs({y1:0,y2:0})
dG={n:diff(G,y1,n).subs(y1,0) for n in range(NMAX)}
def B(n,x): return bernoulli(n,x)
def sigma_exp(zeta,shift):          # shift = 1/6 (A part) or 5/6 (B part); returns 2D-L series in w (no e^{z/24})
    # exponent integer E(n,j) = (3/2)(n+shift)^2 - j^2 - 1/24
    def E(n,j): return R(3,2)*(n+shift)**2-j**2-R(1,24)
    def chi2(m,k):   # n=m+k, j=k
        n=m+k; e=E(n,k); assert e==int(e); return (-1)**(n+k)*zeta**int(e)
    def chi1(m):
        e=E(m,0); return (-1)**m*zeta**int(e)
    # checks that integral terms cancel
    ok=all(sum(chi2(a,b) for b in range(4))==0 for a in range(4)) and all(sum(chi2(a,b) for a in range(4))==0 for b in range(4)) and sum(chi1(a) for a in range(4))==0
    D=0
    for a in range(4):
        for b in range(4):
            c=chi2(a,b); a1=R(a,4)+shift/4; a2=R(b,4)
            for (n1,n2),v in dF.items():
                if n1+n2<NMAX: D+=c*B(n1+1,a1)*B(n2+1,a2)*v/(factorial(n1+1)*factorial(n2+1))*w**(n1+n2)
    L=0
    for a in range(4):
        c=chi1(a); a1=R(a,4)+shift/4
        for n in range(NMAX): L+=-c*B(n+1,a1)*dG[n]/factorial(n+1)*w**n
    return ok, expand(2*D-L)
z=symbols('z')
for zeta in (1,-1):
    okA,A=sigma_exp(zeta,R(1,6)); okB,Bp=sigma_exp(zeta,R(5,6))
    tot=expand((A-Bp)*series(exp(w**2/24),w,0,NMAX).removeO())
    tot=sum(tot.coeff(w,k)*w**k for k in range(NMAX))
    print('zeta=%d integral-terms-cancel=%s'%(zeta,okA and okB), ' sigma =', tot.subs(w,z**R(1,2)))

# zeta=1: include integral terms
from sympy import integrate, oo, sqrt, pi, nsimplify, N as Nn
x=symbols('x',positive=True)
def full(zeta,shift,sgn):
    def E(n,j): return R(3,2)*(n+shift)**2-j**2-R(1,24)
    def chi2(m,k):
        n=m+k; return (-1)**(n+k)*zeta**int(E(n,k))
    def chi1(m): return (-1)**m*zeta**int(E(m,0))
    tot=0
    s2=sum(chi2(a,b) for a in range(4) for b in range(4))
    if s2: tot+= s2*integrate(integrate(F,(y1,0,oo)),(y2,0,oo))/w**2
    for n1 in range(NMAX+1):
        c=sum(chi2(a,b)*B(n1+1,R(a,4)+shift/4) for a in range(4) for b in range(4))
        if c: tot+=-c/factorial(n1+1)*w**(n1-1)*integrate(diff(F,y1,n1).subs(y1,0).subs(y2,x),(x,0,oo))
    for n2 in range(NMAX+1):
        c=sum(chi2(a,b)*B(n2+1,R(b,4)) for a in range(4) for b in range(4))
        if c: tot+=-c/factorial(n2+1)*w**(n2-1)*integrate(diff(F,y2,n2).subs(y2,0).subs(y1,x),(x,0,oo))
    s1=sum(chi1(a) for a in range(4))
    if s1: tot+= -s1*integrate(G.subs(y1,x),(x,0,oo))/w   # minus because L enters as -L... handled by sgn below
    return tot
extra = 2*full(1,R(1,6),1)-2*full(1,R(5,6),1)
# L-part integral: sigma = e^{z/24}[2D_A - L_A - 2D_B + L_B]; full() put -s1*int for L with weight 2 above; fix: recompute separately
def Lint(shift):
    def E(n): return R(3,2)*(n+shift)**2-R(1,24)
    s1=sum((-1)**a for a in range(4)); return s1*integrate(G.subs(y1,x),(x,0,oo))/w
print('extra integral terms (zeta=1):', simplify(extra))

ex=series(exp(w**2/24),w,0,NMAX).removeO()
okA,A=sigma_exp(1,R(1,6)); okB,Bp=sigma_exp(1,R(5,6))
plus=expand((A-Bp+extra)*ex); plus=sum(plus.coeff(w,k)*w**k for k in range(NMAX))
okA,A=sigma_exp(-1,R(1,6)); okB,Bp=sigma_exp(-1,R(5,6))
minus=expand((A-Bp)*ex); minus=sum(minus.coeff(w,k)*w**k for k in range(NMAX))
print('sigma(e^-z)  =', plus.subs(w,z**R(1,2)))
print('sigma(-e^-z) =', minus.subs(w,z**R(1,2)))
import mpmath as mp
mp.mp.dps=400
def sig(q):
    s=mp.mpc(0); den=mp.mpc(1); n=0
    while True:
        if n>0: den*=(1+q**n)
        t=q**(n*(n+1)//2)/den; s+=t
        if n>10 and abs(t)<mp.mpf(10)**-60: return s
        n+=1
for zz in [mp.mpf('0.01'), mp.mpf('0.002'), mp.mpc('0.01','0.007'), mp.mpc('0.002','-0.0015')]:
    pp=complex(plus.subs(w,complex(mp.sqrt(zz))).evalf()); mm=complex(minus.subs(w,complex(mp.sqrt(zz))).evalf())
    e1=abs(sig(mp.e**(-zz))-pp); e2=abs(sig(-mp.e**(-zz))-mm)
    print('z=',mp.nstr(zz,5),' err+ =',mp.nstr(e1,4),' err- =',mp.nstr(e2,4),' |z|^4=',mp.nstr(abs(zz)**4,4))
