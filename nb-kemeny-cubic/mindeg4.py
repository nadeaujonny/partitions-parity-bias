"""delta = 4 (rho = 1/6), exact arithmetic.
Part 1: two-path bound with crossings for pieces, using that every inner path vertex has degree >= 4.
Part 2: enumeration of the pieces with one end and one separator on at most 7 vertices.
Whole blocks on at most 9 vertices are covered by mindeg_exhaustive.cpp."""
from fractions import Fraction as F
import functools
N=26; rho=F(1,6); sl=F(3,100); h=lambda d:F(1,2)-F(1)/d
TAN=[]
for d0 in [F(k,4) for k in range(12,41)]:
    B=1/(2*d0*d0);A=F(1,4)-1/d0
    G=min([A+B*d-F(3,8)*h(d) for d in range(3,80)]+[(A+B*d-F(1,4)*h(d))/2 for d in range(4,80)])
    TAN.append((A,B,max(G,F(0))))
@functools.lru_cache(None)
def inner(t,G,nu):          # nu antidiagonals with pairs, X crossings; degree sum >= 4t is forced
    best=None
    for X in range((nu+1)//2+1):
        if X>nu or 2*t+G+2*nu+2*X<4*t: continue
        v=min(A*t+B*(2*t+G+2*nu+2*X)-4*g*X for A,B,g in TAN)
        if best is None or v>best: best=v
    return best
c0=max(h(4+X)-sl*X for X in range(200))         # h(4+X) <= c0+sl X
cut=lambda x:c0/2+sl*x-rho/2
end=lambda x:F(3,2)*h(3+x)-rho if x>=1 else None
def table():
    mx={}
    def rec(t,u,x,y,G,nu):
        b=inner(t,G,nu)
        if b is None: return
        b-=rho*(t+u);k=2+t+u;ex,ey=end(x),end(y)
        L=[('cc',cut(x)+cut(y)+b)]
        if ex is not None: L.append(('ec',ex+cut(y)+b))
        if ey is not None: L.append(('ec',ey+cut(x)+b))
        if ex is not None and ey is not None: L.append(('ee',ex+ey+b))
        for kd,v in L:
            if (kd,k) not in mx or v>mx[kd,k]: mx[kd,k]=v
    for u in range(N):
        for x in range(u+1):
            for y in range(u+1): rec(1,u,x,y,u,0);rec(2,u,x,y,2*u,1)
        for t in range(2,N):
            for x in range(u+1):
                for y in range(u-x+1):
                    e=x+y
                    if t>2: rec(t,u,x,y,6*(u-e)+4*e,t-1)
                    rec(t,u,x,y,3*(u-e)+2*e,0)
    return mx
import networkx as nx, itertools
from networkx.generators.atlas import graph_atlas_g
def solve(A,b):
    n=len(A);M=[r[:]+[v] for r,v in zip(A,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[p]=M[p],M[i]
        q=M[i][i];M[i]=[z/q for z in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0: f=M[r][i];M[r]=[x-f*y for x,y in zip(M[r],M[i])]
    return [r[-1] for r in M]
mx=table()
for kd in ('cc','ec','ee'): print(kd,{k:round(float(v),4) for (a,k),v in sorted(mx.items()) if a==kd and k<=16})
assert all(v<0 for (a,k),v in mx.items() if a=='cc') and all(v<0 for (a,k),v in mx.items() if a=='ec' and k>=8) and all(v<0 for (a,k),v in mx.items() if a=='ee' and k>=10)
print('OK: negative for two separators always, for an end and a separator if k>=8, for two ends if k>=10 (t,u<26)')
best={};cnt=0;sig=0;forced=0
for G in graph_atlas_g():
    k=G.number_of_nodes()
    if k<4 or not nx.is_connected(G): continue
    dg=dict(G.degree());low=[v for v in G if dg[v]<4]
    if len(low)>2: continue
    for a,c in itertools.permutations(G,2):
        if dg[a]<3 or dg[c]<2 or any(dg[v]<4 for v in G if v not in(a,c)): continue
        # a and c must not be separated by a bridge or vertex: two inner disjoint paths
        if nx.node_connectivity(G,a,c)<2 if not G.has_edge(a,c) else False: continue
        cnt+=1
        H={v:h(dg[v]) for v in G};H[a]=h(dg[a]+1)
        idx=[v for v in G if v!=c];pos={v:i for i,v in enumerate(idx)}
        def flow(lam):      # optimal flow when the separator has h=c0+lam; returns cost with c0, sigma
            H[c]=c0+lam
            A=[[F(0)]*len(idx) for _ in idx];bb=[F(0)]*len(idx);bb[pos[a]]=F(1)
            for u,v in G.edges():
                g=1/(H[u]+H[v])
                for x,y in((u,v),(v,u)):
                    if x!=c:
                        A[pos[x]][pos[x]]+=g
                        if y!=c:A[pos[x]][pos[y]]-=g
            phi=solve(A,bb);s=sum((phi[pos[u]]/(H[u]+H[c]))**2 for u in G[c])
            return phi[pos[a]]-lam*s,s
        val,s=flow(F(0))
        if s>F(1,2):
            forced+=1
            if dg[c]==2:    # send exactly 1/2 along both edges at c
                p,q=G[c]; K=G.copy();K.remove_node(c); ix=[v for v in K if v!=p]; ps={v:i for i,v in enumerate(ix)}
                A=[[F(0)]*len(ix) for _ in ix];bb=[F(0)]*len(ix)
                dem={v:F(0) for v in K};dem[a]+=1;dem[p]-=F(1,2);dem[q]-=F(1,2)
                for v in ix: bb[ps[v]]=dem[v]
                for u,v in K.edges():
                    g=1/(H[u]+H[v])
                    for x,y in((u,v),(v,u)):
                        if x!=p:
                            A[ps[x]][ps[x]]+=g
                            if y!=p:A[ps[x]][ps[y]]-=g
                sol=solve(A,bb);phi={v:sol[ps[v]] for v in ix};phi[p]=F(0)
                val=sum(dem[v]*phi[v] for v in K)+F(1,4)*(H[p]+H[q]+2*c0);s=F(1,2)
            else:
                for lam in (F(1,20),F(1,10),F(1,5),F(1,2),F(1),F(2),F(5),F(20)):
                    val,s=flow(lam)
                    if s<=F(1,2): break
        assert s<=F(1,2); sig=max(sig,s)
        ex=H[a]+val+sl*(dg[c]-2)-rho*(k-F(1,2))
        if k not in best or ex>best[k][0]: best[k]=(ex,a,c,list(G.edges()))
print(cnt,'pieces;',forced,'with a constrained flow; max sigma',float(sig))
for k in best: print(k,float(best[k][0]),best[k][1:])
assert all(v[0]<0 for v in best.values())
print('OK: all enumerated end pieces have negative excess')
