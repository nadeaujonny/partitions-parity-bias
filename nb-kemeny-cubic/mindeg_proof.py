"""Exact verification of the finite part of the minimum-degree theorem (4 <= delta <= 10).

Vertices of a block are ordered by potential, x_1 <= ... <= x_L, g_j = x_{j+1}-x_j >= 0, and e_j is the number of edges
that cross the cut between x_j and x_{j+1}.  Every statement "sum w_j g_j <= target" is proved by branch and bound on
  (a) the value of e_j at a chosen cut,  (b) which neighbouring gap of a cut is the smaller one.
At every leaf HiGHS proposes multipliers; they are rounded to fractions and the bound is recomputed in EXACT arithmetic.
Inequalities used at a leaf (d = delta, s_i = i(d+1-i)):
  I1  prefix i of the vertices above a cut with e edges:  sum_j [min(i,j)(d+1-max(i,j)) - e] g_j <= H   (j=1..d)
  I2  end vertex of degree a:  sum_{j<a} (a-j) g_j <= 1-1/a
  I3  e_j g_j <= 1;  e_j >= s_|j-j'| - e_j'
  I4  c g_j + (c-1) m1 + (c-3) m2 <= 1 for c <= e_j,  m1 = min(g_{j-1},g_{j+1}), m2 = the smallest of g_{j-2}, g_{j+2} and the other neighbour"""
import sys,time,math
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
class Stat: nodes=0;leaves=0
def rows_side(d,L,e,at,H,pen,part=None):      # upwards from the cut at position `at` (vertices at+1..L); list of (integer/Fraction row, rhs)
    out=[]
    for i in range(1,min(d,L-at-1)+1):
        r=[F(0)]*(L-1)
        for j in range(1,d+1):
            if at+j>L-1: continue
            r[at+j-1]+=min(i,j)*(d+1-max(i,j))
            if part is None: r[at+j-1]-=e
            elif part=='same': r[at+j-1]-=1+(j<=d-1)      # both edges end at one vertex
            else: r[at+j-1]-=1+(j>=2 and i>=2)             # at two different vertices
        if pen:
            for j in range(at+1,L): r[j-1]-=pen
        out.append((r,H))
    return out
def row_end(L,a,rhs,pen):
    r=[F(0)]*(L-1)
    for j in range(1,a):
        if j<=L-1: r[j-1]+=a-j
    if pen:
        for j in range(1,L): r[j-1]-=pen
    return (r,rhs)
def certify(rows,w,ub,target):
    """is max w.g <= target on {rows, 0<=g<=ub}?  exact check of rounded dual multipliers. returns (ok, float value, float g)"""
    n=len(w)
    if rows:
        A=np.array([[float(z) for z in r] for r,_ in rows]);b=np.array([float(v) for _,v in rows])
    else: A=None;b=None
    c=-np.array([float(z) for z in w])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,float(u)) for u in ub],method='highs')
    if res.status==2:   # infeasible: minimise the violation, use its dual as a ray
        m=len(rows)
        A2=np.hstack([A,-np.ones((m,1))]);res2=linprog(np.r_[np.zeros(n),1.],A_ub=A2,b_ub=b,bounds=[(0,float(u)) for u in ub]+[(0,None)],method='highs')
        ray=[F(max(0.,-z)).limit_denominator(10**7) for z in res2.ineqlin.marginals]
        val=sum(y*v for y,(r,v) in zip(ray,rows) if y)
        for j in range(n):
            q=-sum(y*r[j] for y,(r,v) in zip(ray,rows) if y)
            if q>0: val+=q*ub[j]
        if val<0: return True,-9.,None
        return False,9.,np.array([float(u) for u in ub])
    assert res.status==0,res.message
    if -res.fun>float(target)-1e-9: return False,-res.fun,res.x
    y=[F(max(0.,-z)).limit_denominator(10**7) for z in res.ineqlin.marginals] if rows else []
    val=sum((yy*v for yy,(r,v) in zip(y,rows) if yy),F(0))
    for j in range(n):
        q=w[j]-sum((yy*r[j] for yy,(r,v) in zip(y,rows) if yy),F(0))
        if q>0: val+=q*ub[j]
    return (val<=target),float(val),res.x
def prove(d,L,w,target,low=None,high=None,ends=(None,None),cap=None,E=3,maxn=200000,parts=(None,None)):
    """low/high: number of edges in the cut below x_1 / above x_L (None: unknown). ends: rows for end vertices (a, rhs).
    cap: upper bound D for all degrees in the segment (then the low and high cuts are the only ways out)."""
    s=[i*(d+1-i) for i in range(d+2)]; H=1-F(1,d); pen=F(0)
    if cap: Hi=1-F(1,d)-F(1,cap); ext=1-Hi/H; H=Hi
    cache={}
    def side(j,e,up):
        if (j,e,up) not in cache:
            p=(ext*((high or 0) if up else (low or 0))) if cap else F(0)
            R=rows_side(d,L,e,j if up else L-j,H,p,parts[0] if j==0 and up else parts[1] if j==L and not up else None)
            if cap: R=R+rows_side(d,L,e,j if up else L-j,1-F(1,d),F(0),parts[0] if j==0 and up else parts[1] if j==L and not up else None)
            cache[j,e,up]=R if up else [(r[::-1],v) for r,v in R]
        return cache[j,e,up]
    base=[]
    for k,(en) in enumerate(ends):
        if en:
            a,rhs=en; p=F(0)
            if cap: p=ext*((high or 0) if k==0 else (low or 0)); rhs=rhs-F(1,cap)
            r,v=row_end(L,a,rhs,p); base.append((r if k==0 else r[::-1],v))
            if cap: r,v=row_end(L,a,en[1],F(0)); base.append((r if k==0 else r[::-1],v))
    marks={}
    if low: marks[0]=low
    if high: marks[L]=high
    stack=[(marks,[E]*(L+1),{})];n=0
    while stack:
        marks,lo,sd=stack.pop();n+=1;Stat.nodes+=1
        if n>maxn: return False,n
        lo=lo[:];bad=False
        for a,e in marks.items():
            for j in range(1,L):
                D=abs(j-a)
                if 0<D<=d: lo[j]=max(lo[j],s[D]-e)
        for a,e in marks.items():
            if 0<a<L:
                if lo[a]>e: bad=True
                lo[a]=e
        if bad: continue
        rows=list(base)
        for a,e in marks.items():
            if a<=L-2: rows+=side(a,e,True)
            if a>=2: rows+=side(a,e,False)
        for j,k in sd.items():
            k2=None
            if isinstance(k,tuple): k,k2=k
            r=[F(0)]*(L-1);r[j-1]+=lo[j];r[j+k-1]+=lo[j]-1
            z=[F(0)]*(L-1);z[j+k-1]=F(1);z[j-k-1]=F(-1);rows.append((z,F(0)))
            if k2 and lo[j]>3:
                r[j+k2-1]+=lo[j]-3
                for o in (-2,2,-k):
                    if o!=k2: z=[F(0)]*(L-1);z[j+k2-1]=F(1);z[j+o-1]=F(-1);rows.append((z,F(0)))
            rows.append((r,F(1)))
        ok,v,g=certify(rows,w,[F(1,lo[j]) for j in range(1,L)],target)
        if ok: Stat.leaves+=1;continue
        vio=[]
        for j in range(2,L-1):
            if j not in sd:
                x=lo[j]*g[j-1]+(lo[j]-1)*min(g[j-2],g[j])-1
                if x>1e-7: vio.append((x*float(w[j-1]),j,None))
        if not vio:
            for j in range(3,L-2):
                k=sd.get(j)
                if k in (-1,1) and lo[j]>3:
                    x=lo[j]*g[j-1]+(lo[j]-1)*g[j-1+k]+(lo[j]-3)*min(g[j-1+o] for o in (-2,2,-k))-1
                    if x>1e-7: vio.append((x*float(w[j-1]),j,k))
        if vio:
            _,j,k=max(vio,key=lambda t:t[0])
            for o in ((-1,1) if k is None else (-2,2,-k)):
                z=dict(sd);z[j]=o if k is None else (k,o);stack.append((marks,lo,z))
            continue
        cand=[(g[j-1]*float(w[j-1]),-abs(j-L/2),j) for j in range(1,L) if j not in marks]
        if not cand or max(cand)[0]<1e-7: return False,n
        j=max(cand)[2];m0=lo[j];m1=min(max(m0+1,int(math.floor(1/max(g[j-1],1e-9)))+1),m0+3)
        for m in range(m0,m1): z=dict(marks);z[j]=m;stack.append((z,lo,sd))
        l=lo[:];l[j]=m1;stack.append((marks,l,sd))
    return True,n
def theorem(d,r,t,s0,verbose=True):
    rho=F(d-2,d*(d-1)); ok=True; t0=time.time()
    say=lambda *a: verbose and print(*a,flush=True)
    c=[min(F(1),F(i+1,t+1),F(r-i,t+1)) for i in range(r)]; C=sum(c)
    x=prove(d,r+1,c,rho*C); ok&=x[0]; say(f'delta={d}: window lemma r={r} taper={t}:',x)
    cum=F(0);p=[F(1)]*s0
    for z in c[:-1]: cum+=z/C; p.append(1-cum)
    L=len(p)+1; T=rho*(sum(p)+F(1,2))
    # a cut of two edges costs 1/2; the side where both edges end at one vertex pays tau less, the other side tau more
    tau=F(1,50) if d==5 else F(0)
    if tau: x=[prove(d,L,p,T-F(1,4)+z,low=2,parts=(q,None)) for q,z in (('same',tau),('diff',-tau))]; x=(x[0][0] and x[1][0],x[0][1]+x[1][1])
    else: x=prove(d,L,p,T-F(1,4),low=2)
    ok&=x[0]; say('  prefix lemma, cut of 2 edges:',x)
    S=6;nn=0;good=True
    for a in range(d,d+S+1):
        en=(a,1-F(1,a)) if a<d+S else (a,F(1)); h=F(1,2)-F(1,a) if a<d+S else F(1,2)
        x=prove(d,L,p,T-h,low=1,ends=(en,None)); good&=x[0];nn+=x[1]
    ok&=good; say('  prefix lemma, end vertex:',(good,nn))
    Lmax=2*s0+r-1
    s=lambda i:i*(d+1-i)
    for L in range(2,Lmax+1):
        one=[F(1)]*(L-1)
        for low,high in ((2,2),(1,2),(1,1)):
            if L<=d and low+high<s(L): continue
            if low==high==1 and L==d+1: continue        # K_{d+1} or K_{d+1} minus an edge: by hand
            D=L-1+low+high; sh=(F(1,2)-F(1,D))/2; good=True;nn=0
            for a in (range(d,D+1) if low==1 else [None]):
                for b in (range(d,a+1) if high==1 else [None]):
                    cost=(F(1,2)-F(1,a) if a else sh)+(F(1,2)-F(1,b) if b else sh)
                    en=((a,1-F(1,a)) if a else None,(b,1-F(1,b)) if b else None)
                    split=lambda e:(('same',-tau),('diff',tau)) if e==2 and tau else ((None,F(0)),)
                    x=[True,0]
                    for pl,zl in split(low):
                        for ph,zh in split(high):
                            y=prove(d,L,one,rho*L-cost-zl-zh,low=low,high=high,ends=en,cap=D,parts=(pl,ph)); x[0]&=y[0]; x[1]+=y[1]
                            if not y[0]: say('     open:',L,low,high,pl,ph,a,b,y)
                    nn+=x[1]
                    good&=x[0]
            ok&=good
            if verbose and not good: say('  segment FAILS',L,low,high)
    say(f'  segments with at most {Lmax} vertices: checked;  delta={d}:','PROVED' if ok else 'NOT PROVED',f'({time.time()-t0:.0f} s)')
    return ok
if __name__=="__main__":
    P={4:(6,1,3),5:(8,2,5),6:(7,0,1),7:(8,0,1),8:(9,0,1),9:(10,0,1),10:(11,1,1)}
    for d in (map(int,sys.argv[1:]) if len(sys.argv)>1 else range(5,11)): theorem(d,*P[d])
    print('nodes',Stat.nodes,'certified leaves',Stat.leaves)
