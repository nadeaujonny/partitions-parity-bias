# Helpers + geodesic test. For sqrt(m) and Pell matrices P^k (P = fundamental unit matrix [[u, m v],[v, u]]), examine geodesics in the Farey graph
# from infinity to w = P^k(inf) = u_k/v_k, and test the closing condition  g_{d-1} != P^k(g_1).
from fractions import Fraction as F
from functools import lru_cache
import math, sys
INF=None
def mob(M,x):
    a,b,c,d=M
    if x is INF: return INF if c==0 else F(a,c)
    num=a*x+b; den=c*x+d
    return INF if den==0 else num/den
@lru_cache(maxsize=None)
def dist(x):  # x Fraction, Farey distance from infinity
    if x.denominator==1: return 1
    k=math.floor(x)
    return 1+min(dist(1/(x-k)), dist(1/(x-(k+1))))
def geos(x):  # all geodesic words [c0..c_{d-1}] with x=[c0,...]
    if x.denominator==1: return [[int(x)]]
    k=math.floor(x); res=[]; best=dist(x)-1
    for n in (k,k+1):
        y=1/(x-n)
        if dist(y)==best:
            for w in geos(y): res.append([n]+w)
    return res
def cf_eval(word):  # value of [c0..c_{n-1}] as Fraction or INF
    v=INF
    for c in reversed(word):
        v = F(c) if v is INF else (c + (0 if v==0 else None) if False else (c + 1/v if v!=0 else INF))
    return v
def fund(m):
    a0=math.isqrt(m); p0,p1=1,a0; q0,q1=0,1; mm,d,a=0,1,a0
    while p1*p1-m*q1*q1 not in (1,-1):
        mm=d*a-mm; d=(m-mm*mm)//d; a=(a0+mm)//d
        p0,p1=p1,a*p1+p0; q0,q1=q1,a*q1+q0
    return p1,q1
def run(M, K, DMAX):
    fails=[]
    for m in range(2,M+1):
        if math.isqrt(m)**2==m: continue
        u1,v1=fund(m); N1=u1*u1-m*v1*v1
        u,v=u1,v1
        info=[]
        for k in range(1,K+1):
            w=F(u,v); d=dist(w); norm=N1**k
            if d<=DMAX:
                Pk=(u,m*v,v,u)
                G=geos(w); ok=0
                for g in G:
                    g1=F(g[0]); gd1=cf_eval(g[:-1]) if len(g)>1 else INF
                    if gd1!=mob(Pk,g1): ok+=1
                info.append((k,d,norm,len(G),ok))
            u,v=u*u1+m*v*v1, u*v1+v*u1
        for (k,d,norm,ng,ok) in info:
            if ok==0: fails.append((m,k,d,norm,ng,info))
    return fails
if __name__=="__main__":
    M=int(sys.argv[1]); K=int(sys.argv[2]); DMAX=int(sys.argv[3])
    fl=run(M,K,DMAX)
    print("geodesic-closing failures:",len(fl))
    for f in fl[:40]: print(f)
