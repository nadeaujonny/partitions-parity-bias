# check: orientation-averaged commute time = 2m(R_ef + 1 + (q_e+q_f)/4), and |H(e,ebar)| <= 8m
import networkx as nx,numpy as np,random
random.seed(3);mx=0;mt=0
for _ in range(120):
    n=random.randint(5,13);G=nx.gnp_random_graph(n,random.choice([.25,.4,.7]),seed=random.randrange(10**9))
    if not nx.is_connected(G) or min(d for _,d in G.degree)<3: continue
    E=list(G.edges);m=len(E);A=E+[(v,u) for u,v in E];ix={a:i for i,a in enumerate(A)};N=2*m;P=np.zeros((N,N))
    for (u,v),i in ix.items():
        for w in G[v]:
            if w!=u:P[i,ix[v,w]]=1/(G.degree(v)-1)
    Z=np.linalg.inv(np.eye(N)-P+np.ones((N,N))/N);H=N*(np.diag(Z)[None,:]-Z)
    h={v:.5-1/G.degree(v) for v in G};L=np.zeros((n+m,n+m))
    for k,(u,v) in enumerate(E):
        for x in(u,v):
            g=1/h[x];a,b=n+k,x;L[a,a]+=g;L[b,b]+=g;L[a,b]-=g;L[b,a]-=g
    J=np.linalg.inv(L+1./(n+m));R=lambda a,b:J[a,a]+J[b,b]-2*J[a,b]
    q=[]
    for u,v in E:
        r=h[u]+h[v];
        # R'_e: resistance u-v without node e; 1/R_uv = 1/r+1/R'
        Ru=R(u,v);q.append(0 if abs(1/Ru-1/r)<1e-9 else 1/(r+1/(1/Ru-1/r)))
    for e in range(m):
        mt=max(mt,H[e,e+m]/m,H[e+m,e]/m)
        for f in range(e):
            C=sum(H[a,b]+H[b,a] for a in(e,e+m) for b in(f,f+m))/4
            mx=max(mx,abs(C-2*m*(R(n+e,n+f)+1+(q[e]+q[f])/4))/C)
print("max rel err",mx,"max H(e,ebar)/m",mt)
