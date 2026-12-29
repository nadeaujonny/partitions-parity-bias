"""Exact checks: (1) forest identities, (2) rotation identity, (3) the random rotation process ends in a path and L_T^+ <= average."""
import random, itertools, networkx as nx, numpy as np
from fractions import Fraction as Fr
random.seed(2)
def form(T,y):   # y^T L_T^+ y for unit weights = sum over edges of (sum of y on one side)^2
    s=0
    for a,b in list(T.edges):
        T.remove_edge(a,b); s+=sum(y[v] for v in nx.node_connected_component(T,a))**2; T.add_edge(a,b)
    return s
def rot(T,v,x,r):
    U=T.copy(); U.remove_edge(v,x); U.add_edge(r,x); return U
n_rot=0
for _ in range(1500):
    n=random.randint(4,11); T=nx.random_labeled_tree(n,seed=random.randint(0,10**9)); vs=[v for v in T if T.degree(v)>=3]
    if not vs: continue
    y=[Fr(random.randint(-9,9)) for _ in range(n-1)]; y.append(-sum(y)); v=random.choice(vs); N=random.sample(list(T[v]),3)
    S=0
    for b in N:
        U=T.copy();U.remove_edge(v,b);S+=sum(y[w] for w in nx.node_connected_component(U,b))
    q=form(T,y); avg=sum(form(rot(T,v,a,b),y) for a in N for b in N if a!=b)/Fr(6)
    assert avg-q==S*S/3; n_rot+=1
print("rotation identity: ok on",n_rot)
# forest identities on random weighted graphs
def quad(c,k,y):
    m=k-1;M=[[Fr(0)]*(m+1) for _ in range(m)]
    for (a,b),w in c.items():
        for p,q in((a,b),(b,a)):
            if p<m:
                M[p][p]+=w
                if q<m: M[p][q]-=w
    for i in range(m): M[i][m]=y[i]
    for i in range(m):
        p=next(r for r in range(i,m) if M[r][i]!=0);M[i],M[p]=M[p],M[i];M[i]=[x/M[i][i] for x in M[i]]
        for r in range(m):
            if r!=i: f=M[r][i];M[r]=[x-f*z for x,z in zip(M[r],M[i])]
    return sum(M[i][m]*y[i] for i in range(m))
g=0
for _ in range(150):
    k=random.randint(3,6);E=[e for e in itertools.combinations(range(k),2) if random.random()<.8];c={e:Fr(random.randint(1,7),random.randint(1,4)) for e in E}
    G=nx.Graph();G.add_nodes_from(range(k));G.add_edges_from(E)
    if not nx.is_connected(G): continue
    lam=min(sum(w for (a,b),w in c.items() if (S>>a&1)!=(S>>b&1)) for S in range(1,2**(k-1)))
    y=[Fr(random.randint(-9,9)) for _ in range(k-1)];y.append(-sum(y))
    Z=A=B1=B2=Fr(0)
    for T in itertools.combinations(E,k-1):
        H=nx.Graph();H.add_nodes_from(range(k));H.add_edges_from(T)
        if nx.is_connected(H):
            w=Fr(1)
            for e in T:w*=c[e]
            Z+=w;A+=w*form(H,y)
    for F in itertools.combinations(E,k-2):
        H=nx.Graph();H.add_nodes_from(range(k));H.add_edges_from(F);cc=list(nx.connected_components(H))
        if len(cc)==2:
            w=Fr(1)
            for e in F:w*=c[e]
            yy=sum(y[v] for v in cc[0])**2;cut=sum(x for (a,b),x in c.items() if (a in cc[0])!=(b in cc[0]));assert cut>=lam
            B1+=w*yy;B2+=w*cut*yy
    q=quad(c,k,y); assert B1/Z==q and B2/Z==A/Z and lam*q<=A/Z; g+=1
print("forest identities: ok on",g)
steps=[]
for _ in range(300):
    T=nx.random_labeled_tree(9,seed=random.randint(0,10**9));t=0
    while True:
        vs=[v for v in T if T.degree(v)>=3]
        if not vs: break
        v=random.choice(vs);a,b=random.sample(list(T[v]),2);T=rot(T,v,a,b);t+=1
    steps.append(t)
print("process always ended in a path; mean steps",np.mean(steps),"max",max(steps))
