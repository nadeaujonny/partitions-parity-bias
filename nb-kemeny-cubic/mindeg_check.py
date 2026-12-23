from fractions import Fraction as F
import math
def rho(d): return F(d-2,d*(d-1))
def ok(d,eta):
    T=rho(d)*(d+1)
    m=d-math.floor(2/eta)            # vertices per centre (nbrs inside the block within eta, plus itself): fewer than 2/eta neighbours are farther
    # p>=2 : 1+(p-1)(1/2+2eta)+2eta <= rho p m ; enough at p=2 plus slope
    if not (1+F(1,2)+4*eta<=2*rho(d)*m and F(1,2)+2*eta<=rho(d)*m): return False
    # p=1 : either 1+2eta <= rho k, or k=d+1+s small and the common neighbour bound
    s=1
    while rho(d)*(d+1+s)<1+2*eta:
        if d-1-s<=0 or 1-F(2,d)+F(2,d-1-s)>rho(d)*(d+1+s): return False
        s+=1
    return True
def exact0(d): # k=d+1: complete graph vs complete minus edge
    T=rho(d)*(d+1);ha=F(1,2)-F(1,d+1);ho=F(1,2)-F(1,d)
    RK=2*ha+1/(1/(2*ha)+(d-1)/(2*(ha+ho)))
    return RK<=T
print([d for d in range(3,40) if not exact0(d)])
best=None
for d in range(9,400):
    if any(ok(d,F(1,j)) for j in range(6,60)):
        best=d;break
print("first delta",best,[j for j in range(6,60) if ok(best,F(1,j))])
bad=[d for d in range(best,3000) if not any(ok(d,F(1,j)) for j in range(6,60))]
print("failures after first",bad[:10],len(bad)); print("eta=1/16 works for all delta in [d0,3000], d0 =",1+max(d for d in range(9,3000) if not ok(d,F(1,16))))
