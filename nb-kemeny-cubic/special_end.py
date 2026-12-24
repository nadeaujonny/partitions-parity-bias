"""Pieces at a terminal s that is not entered by a link. s sends 1/2 along two edges: cost 1/4 instead of the allowed 1/2 (h_s=1/2).
Parallel edges at s: p_1 and q_1 may have any degree, so each is charged 1/4; the other inner path vertices share the degree sum Delta-4 (or Delta-2 if only one path has inner vertices).
Kinds of the other end: separator c(y), end of the run next to a link e(y), or the other terminal."""
from fractions import Fraction as F
h=lambda d:F(1,2)-F(1,d)
e=lambda y:F(3,2)*h(3+y)-F(2,11)
c=lambda y:F(13,100)-F(1,11)+F(y,25)
best={}
def rec(kind,v,arg):
    if kind not in best or v>best[kind][0]: best[kind]=(v,arg)
for t in range(1,60):
    for u in range(0,60):
        for one in (True,False):          # one path is a single edge
            if not one and t<2: continue
            sp=1 if one else 2            # number of vertices next to s
            for y in range(u+1):
                if t<=2 and not one or t==1: D=(2+u) if t==1 else 6+2*u     # case (I)
                else: D=(4+3*u-y) if t==2 else 5*t-2+6*u-2*y                # case (II)
                r=t-sp; Dr=D-2*sp
                inner=F(sp,4)+(min(F(r,4)-F(r*r,2*Dr) if Dr>0 else F(0),F(r,4)) if r else 0)
                base=-F(1,4)+inner-F(2,11)*(t+u)
                rec('separator',base+c(y),(t,u,y,one)); rec('end',base+e(y),(t,u,y,one))
                if t+u>=12: rec('other terminal (t+u>=12)',base-F(1,4)+F(1,4),(t,u,y,one))
for k,(v,a) in best.items(): print(k,float(v),a)
# t=0: c joined to s by mu>=2 parallel edges, current 1/mu on each. c has x further neighbours (outsiders of its other piece, or a component at c)
w1=max((F(1,2)+h(mu+2+x))/mu-F(1,2)+h(mu+2+x)/2-F(2,11)-F(x,25)-(F(13,100)-F(1,11)) for mu in range(2,200) for x in range(0,200))
w2=max((F(1,2)+h(mu+1+x))/mu-F(1,2)+h(mu+1+x)-F(2,11)-F(2*x,11) for mu in range(2,200) for x in range(0,200))
print('t=0: next piece',float(w1),' next link',float(w2))
