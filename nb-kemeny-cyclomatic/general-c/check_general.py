#!/usr/bin/env python3
"""Exact checks of the local inequalities in the proof that S(H) <= c/4 - 5/24 (all in units of 1/12), over a large box of parameters.
The note proves them for all parameters; this is a safeguard against slips. Also checks the three-end case and the second-order comparison."""
from fractions import Fraction as F
import itertools
h=lambda d:F(1,2)-F(1,d)
N=26; low={}
def rec(k,v,p):
    if k not in low or v<low[k][0]: low[k]=(v,p)
half=[F(i,24) for i in range(13)]; unit=[F(i,24) for i in range(25)]
y=lambda x:2*x*(1-x)
# loops at one vertex: total mass m on lam loops: sum y_j <= 2m - 2m^2/lam
Y=lambda m,l:2*m-2*m*m/l
# (a) ends made of loops at the end of a bridge (d = 1+2 lam)
for l in range(1,N):
    d=1+2*l
    for m in unit: rec("a: loop end",5*y(m)+3*(l-1)-(12*h(d)*y(m)+2*y(m)+6*h(d)*Y(m,l)),(l,m))
# (b) middle vertex, no non-loop block: slack + 3m
for b in range(2,N):
    for l in range(0,N):
        d=b+2*l
        if d<3: continue
        for m in (unit if l else [F(0)]): rec("b: vertex, bridges and loops",-6+6*F(b,d)+3*l-(6*h(d)*Y(m,l) if l else 0)+3*m,(b,l,m))
# (c) exits: total over the internal blocks at v, minus 1 for each
for k in range(1,5):
    for A in range(2*k,2*k+14):
        for b in range(0,14):
            if b+k<2: continue
            for l in range(0,6):
                d=A+b+2*l
                for m in (unit[::4] if l else [F(0)]): rec("c: exit gives >= 1 to each middle block",A+6*F(k+b,d)-6+3*l-(6*h(d)*Y(m,l) if l else 0)+3*m,(k,A,b,l,m))
# (d) loops at a non-exit vertex u of a block (a edges of the block), any masses
for a in range(2,N):
    for l in range(1,N):
        d=a+2*l; rec("d: decorated vertex",3*l+(a-2)-(3-F(6,d))-6*h(d)*(F(1,2) if l==1 else 2-F(2,l)),(a,l))
# (e) end blocks with b = 1, 2 and mass mu <= 1/2 (P = 2mu - mu^2)
def X(b,a,d,mu,dec):
    P=2*mu-mu*mu; x=5*y(mu)+3*(b-1)-(2*b+3-a-F(6,d))*P
    for (au,l) in dec: du=au+2*l; x+=3*l-((3-F(6,du))-(au-2))*P-6*h(du)*(y(mu) if l==1 else Y(mu,l))
    return x
xs=[]
decs=[[(2,1)],[(2,2)],[(2,3)],[(2,1),(2,1)],[(2,4)],[(2,2),(2,1)]]
for a,b,dl in [(2,1,decs),(2,2,[[],[(2,1)],[(3,1)],[(2,2)]]),(3,2,[[],[(2,1)],[(2,2)]])]:
    for ki in range(0,3):
        for A in ([0] if ki==0 else range(2*ki,2*ki+6)):
            for be in range(0,14):
                if be+ki<1: continue
                for l in range(0,4):
                    d=a+A+be+2*l
                    for dec in dl:
                        for mu in half:
                            base=A+6*F(ki+be,d)-6+2+3*l+X(b,a,d,mu,dec)
                            for m in ([F(0)] if l==0 else half): rec("e: one end block at v",base-(6*h(d)*Y(m,l) if l else 0)+3*m,(a,b,ki,A,be,l,dec,mu,m))
for d in range(4,40):
    for (a1,b1,D1),(a2,b2,D2) in itertools.combinations_with_replacement([(2,1,decs[0]),(2,1,decs[1]),(2,2,[]),(3,2,[])],2):
        if a1+a2>d: continue
        for m1 in half:
            for m2 in half: rec("f: two end blocks at v",-6+4+X(b1,a1,d,m1,D1)+X(b2,a2,d,m2,D2),(d,a1,b1,a2,b2,m1,m2))
for k,(v,p) in sorted(low.items()): print(f"{k:45s} min = {str(v):>10s} = {float(v):.4f} at {p}"); assert v>=0
# (g) double edge between two exits: b-4+t = -1 plus savings, plus 2*mass, w = 2h_s+2h_t
mn=min((-1+3*(2*h(s)+2*h(t))*F(1,2)*(1-l)**2+2*l,s,t,l) for s in range(3,30) for t in range(3,30) for l in unit); print("g: double edge",mn); assert mn[0]>=0
# (h) totals 3c + f(l) must be <= 3c - 5/2 (l != 3)
f=lambda l:2*(l-3)+10-F(10,l)-3*l
print("h: f(l) =",{l:str(f(l)) for l in range(2,9)}); assert f(4)==F(-5,2) and all(f(l)<F(-5,2) for l in range(5,60)) and f(2)+F(9,20)<F(-5,2)
# (i) three pendant loops, L/T spacers on the legs: G <= 13/2
q=lambda A,B,C:(C+B*B/(4*A),B/(2*A))             # max of C + B s - A s^2
g1=q(F(174,10),F(148,10),F(335,100)); g2=q(F(27),F(25),F(11,16)); g3=F(59,16)+F(13,2)-F(15,4); print("i:",[(str(a),float(a),float(b)) for a,b in (g1,g2)],float(g3)); assert max(g1[0],g2[0],g3)<F(13,2)
# (j) order-m cost of a spacer: L (triangle) vs T (lengths 1, 2); both also use one connecting path
dL=3*(4*F(1,12)+3-2); dT=3*(4*F(1,6)+3-F(3,2)); print("j: cost L",dL,"cost T",dT); assert dL<dT
print("ALL LOCAL CHECKS PASSED")
