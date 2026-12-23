#!/usr/bin/env python3
"""Tests every step of the upper bound K_E <= (0.0578+o(1)) n^3 on random simple graphs (min degree >= 2, degree-2 vertices included)."""
import numpy as np, random, itertools
from collections import deque
from nbk_cubic_k4 import KE, graph, tri
def resist(n, ed):
    m=len(ed); deg=[0]*n
    for u,v in ed: deg[u]+=1; deg[v]+=1
    h=[.5-1/d for d in deg]; eps=1e-9; N=n+m; L=np.zeros((N,N))
    for i,(u,v) in enumerate(ed):
        for w in (u,v):
            g=1/max(h[w],eps); a=n+i; L[a,a]+=g; L[w,w]+=g; L[a,w]-=g; L[w,a]-=g
    G=np.linalg.pinv(L,rcond=1e-14,hermitian=True) if False else np.linalg.inv(L+np.ones((N,N))/N)
    d=np.diag(G); R=d[:,None]+d[None,:]-2*G; return deg,h,R
def dist(n,ed):
    adj=[[] for _ in range(n)]
    for u,v in ed: adj[u].append(v); adj[v].append(u)
    D=np.full((n,n),-1)
    for s in range(n):
        D[s,s]=0; q=deque([s])
        while q:
            u=q.popleft()
            for w in adj[u]:
                if D[s,w]<0: D[s,w]=D[s,u]+1; q.append(w)
    return D
def rnd(n,extra):
    while True:
        E=set(); o=list(range(n)); random.shuffle(o)
        for i in range(1,n): E.add(tuple(sorted((o[i],o[random.randrange(max(0,i-3),i)]))))
        for _ in range(extra): 
            i=random.randrange(n); j=min(n-1,max(0,i+random.randint(-4,4)))
            if i!=j: E.add(tuple(sorted((o[i],o[j]))))
        d=[0]*n
        for u,v in E: d[u]+=1; d[v]+=1
        if min(d)>=2 and len(E)>n: return n,sorted(E)
random.seed(5); worst=0; tight=9; cnt=0
tests=[rnd(random.randint(6,40),random.randint(6,90)) for _ in range(400)]+[graph(s,L)[:2] for s,L in ((3,2),(6,3),(10,4),(14,5))]+[tri(8,4)]
for n,ed in tests:
    m=len(ed); K=KE(n,ed); deg,h,R=resist(n,ed); Re=R[n:,n:]; q=0
    for i,(u,v) in enumerate(ed):               # R'_e: resistance u-v with edge node e removed
        r=R[u,v]; s=h[u]+h[v]; 
        if s-r>1e-6 or s<1e-6:
            if s<1e-6:                          # both ends of degree 2: remove e and recompute
                N=n+m; 
                e2=[e for j,e in enumerate(ed) if j!=i]; L=np.zeros((n,n))
                for (a,b) in e2: g=1/max(h[a]+h[b],2e-9); L[a,a]+=g; L[b,b]+=g; L[a,b]-=g; L[b,a]-=g
                w=np.linalg.eigvalsh(L); 
                if w[1]<1e-9: continue
                G=np.linalg.inv(L+np.ones((n,n))/n); q+=1/(G[u,u]+G[v,v]-2*G[u,v])
            else: Rp=1/(1/r-1/s); q+=1/(s+Rp)
    lhs=2*m*K+m; rhs=2*Re.sum()/1+2*m*m+m*q if False else None
    for c in (1,2):
        val=c*Re.sum()+2*m*m+m*q
        if abs(val-lhs)<1e-4*lhs: break
    else: raise SystemExit(("identity fails",n,m,lhs,Re.sum(),q))
    assert c==2; worst=max(worst,abs(val-lhs)/lhs); assert q<=3*m+1e-6
    D=dist(n,ed); dm=int(D.max())
    for i,j in itertools.combinations(range(m),2):
        t=min(D[a,b] for a in ed[i] for b in ed[j])+1        # number of vertices on a shortest edge-to-edge path
        assert Re[i,j]<=t*(3*(n-t)+2)/(3*(n-t)+2+2*t)+1e-5   # sum(1-2/d) with sum(d-2) <= 3(n-t)+2
    P=dm+1; assert m<=(n-P)*(n-P-1)//2+3*(n-P)+P-1
    assert K<=m*Re.max()+2.5*m+1e-6; cnt+=1
print(cnt,"graphs: identity (max rel. error %.1e), q_e sum <= 3m, path bound, edge bound, K <= m max R + 5m/2: all pass"%worst)
