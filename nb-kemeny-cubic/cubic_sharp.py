"""Exact computations used in the proof of Lemma "pure" of nb-kemeny-note/nb-kemeny-cubic-sharp.pdf.
1. Every block on k<=7 vertices has resistance <= 2k/11 (incoming edge at a, outgoing edge at b), equality only for K4.
2. The finite list of excess values: all negative.
Rational arithmetic only. Needs networkx (graph atlas). About 30 s."""
import networkx as nx
from networkx.generators.atlas import graph_atlas_g
from fractions import Fraction as F
def solve(A,b):
    n=len(A);M=[r[:]+[b[i]] for i,r in enumerate(A)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0);M[c],M[p]=M[p],M[c]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]/M[c][c];M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][n]/M[i][i] for i in range(n)]
def h(d): return F(1,2)-F(1,d)
def block_R(G,a,b):
    d={v:G.degree(v)+(v==a)+(v==b) for v in G}
    if min(d.values())<2: return None
    if a==b: return 2*h(d[a])
    # merge nodes joined by zero resistance
    H=nx.Graph();H.add_nodes_from(G);z=nx.utils.UnionFind(G.nodes)
    for u,v in G.edges:
        if h(d[u])+h(d[v])==0: z.union(u,v)
    rep={v:z[v] for v in G};nodes=sorted(set(rep.values()));ix={v:i for i,v in enumerate(nodes)}
    if rep[a]==rep[b]: return h(d[a])+h(d[b])
    n=len(nodes);L=[[F(0)]*n for _ in range(n)]
    for u,v in G.edges:
        i,j=ix[rep[u]],ix[rep[v]]
        if i!=j:
            g=1/(h(d[u])+h(d[v]));L[i][i]+=g;L[j][j]+=g;L[i][j]-=g;L[j][i]-=g
    t=ix[rep[b]];s=ix[rep[a]];keep=[i for i in range(n) if i!=t]
    x=solve([[L[i][j] for j in keep] for i in keep],[F(int(i==s)) for i in keep])
    return h(d[a])+h(d[b])+x[keep.index(s)]
def blocks():
    tot=0;eq=[];worst={}
    for G in graph_atlas_g():
        k=G.number_of_nodes()
        if k==0 or not nx.is_connected(G): continue
        for a in G:
            for b in G:
                if b<a: continue
                r=block_R(G,a,b)
                if r is None: continue
                tot+=1;e=r-F(2*k,11)
                assert e<=0,(G.edges,a,b,r)
                if e==0: eq.append((k,sorted(G.edges),a,b))
                if k not in worst or e>worst[k]: worst[k]=e
    print("blocks checked",tot,"equality cases",{(k,tuple(E)) for k,E,_,_ in eq})
    print({k:(str(v),float(v)) for k,v in worst.items()})

# ---------- part 2: finite list ----------
def finite():
    R=F(2,11);hh=lambda d:F(1,2)-F(1)/d
    end=lambda x:F(3,2)*hh(3+x)-R
    cut=lambda x:F(13,100)-F(1,11)+F(x,25)      # half of tangent at 5: h(d)<=1/10+d/25, d=4+x+y
    I=lambda t,D:F(t,4)-F(t*t,1)/(2*D)          # Jensen, D=sum of degrees
    bad=[];mx={}
    def rec(kind,val,key):
        if kind not in mx or val>mx[kind][0]: mx[kind]=(val,key)
        if val>=0: bad.append((kind,float(val),key))
    N=40
    # case I: both paths have <=1 inner vertex
    for t in (1,2):
        for u in range(N):
            D=2*t+t*u+(2 if t==2 else 0); b=I(t,D)-R*(t+u)
            rec('cc I',2*cut(u)+b,(t,u)); rec('ec I',end(u)+cut(u)+b,(t,u))
            if 2+t+u>=8: rec('ee I',2*end(u)+b,(t,u))
    # case II: some path has >=2 inner vertices
    for t in range(2,N):
        for u in range(N):
            for x in range(u+1):
                for y in range(u-x+1):
                    e=x+y
                    D=(4+3*u-e) if t==2 else (5*t-2+6*u-2*e)
                    b=I(t,D)-R*(t+u)
                    rec('cc II',cut(x)+cut(y)+b,(t,u,x,y)); rec('ec II',end(x)+cut(y)+b,(t,u,x,y))
                    if 2+t+u>=8: rec('ee II',end(x)+end(y)+b,(t,u,x,y))
    for k,v in mx.items(): print(k,float(v[0]),v[1])
    assert not bad; print("no nonnegative excess for t,u < 40")

if __name__=="__main__":
    blocks(); finite()
