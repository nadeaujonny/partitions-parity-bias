"""Chains built from extremal graphs H: in each inner copy two vertices u,u' are deleted, and the connecting vertex v_i
takes over max(lam,delta-lam) neighbours of u' on the left and lam neighbours of u on the right."""
import networkx as nx, numpy as np, itertools
def points(q): return [(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
def polarity(q):
    P=points(q);G=nx.Graph();G.add_nodes_from(P)
    G.add_edges_from((x,y) for x,y in itertools.combinations(P,2) if sum(a*b for a,b in zip(x,y))%q==0); return G
def incidence(q):
    P=points(q);G=nx.Graph()
    G.add_edges_from((('p',)+x,('l',)+y) for x in P for y in P if sum(a*b for a,b in zip(x,y))%q==0); return G
def multipartite(r,p): return nx.complete_multipartite_graph(*[p]*r)
def fueredi(q,t):  # K_{2,t+1}-free, order (q^2-1)/t, q prime, t | q-1
    g=next(g for g in range(2,q) if len({pow(g,i,q) for i in range(q-1)})==q-1) if q>3 else 2
    H=[pow(g,(q-1)//t*i,q) for i in range(t)]
    cl={}
    for x in itertools.product(range(q),repeat=2):
        if x!=(0,0): cl[x]=min(tuple(h*c%q for c in x) for h in H)
    V=sorted(set(cl.values()));G=nx.Graph();G.add_nodes_from(V)
    G.add_edges_from((x,y) for x,y in itertools.combinations(V,2) if (x[0]*y[0]+x[1]*y[1])%q in H); return G
def chain(H,delta,lam,k):
    V=sorted(H,key=str); u=V[0]; w=next(v for v in V[1:] if not H.has_edge(u,v) and v!=u)
    G=nx.Graph()
    for i in range(k):
        D=[u]*(i>0)+[w]*(i<k-1); G.add_edges_from(((i,a),(i,b)) for a,b in H.edges if a not in D and b not in D)
    for i in range(k-1):
        L=[x for x in H[w] if not(x==u and i>0)][:max(lam,delta-lam)]; R=[x for x in H[u] if not(x==w and i+1<k-1)][:lam]
        assert len(L)==max(lam,delta-lam) and len(R)==lam
        G.add_edges_from([(('v',i),(i,x)) for x in L]+[(('v',i),(i+1,x)) for x in R])
    return G
def maxcodeg(G):
    N=list(G);A=nx.to_numpy_array(G,nodelist=N);C=A@A;np.fill_diagonal(C,0);return int(C.max())
def test(name,H,k,codeg=None,girth=None):
    delta=min(d for _,d in H.degree())-2
    for lam in sorted({1,delta//2,delta}):
        G=chain(H,delta,lam,k);n=len(G);N=list(G)
        assert min(d for _,d in G.degree())>=delta
        c=maxcodeg(G);g=nx.girth(G);ec=nx.edge_connectivity(G)
        assert ec>=lam and (codeg is None or c<=codeg) and (girth is None or g>=girth)
        L=nx.laplacian_matrix(G,nodelist=N).toarray().astype(float);mu=np.linalg.eigvalsh(L)[1];P=np.linalg.pinv(L);dg=np.diag(P)
        a=[i for i,v in enumerate(N) if v[0]==0];b=[i for i,v in enumerate(N) if v[0]==k-1]
        R=(dg[a][:,None]+dg[b][None,:]-2*P[np.ix_(a,b)]).max();Ph=1/lam+1/max(lam,delta-lam)
        print(f"{name:22s} |H|={len(H)} delta={delta} lam={lam} k={k} n={n} codegree {c} girth {g} conn {ec}  R/((k-1)Phi)={R/((k-1)*Ph):.3f}  mu|H|Phi/2={mu*len(H)*Ph/2:.3f}",flush=True)
if __name__=="__main__":
    for q in (5,7,11,13): test(f"C4-free q={q}",polarity(q),2,codeg=1)
    test("C4-free q=7",polarity(7),4,codeg=1)
    for q in (5,7,11): test(f"girth 6 q={q}",incidence(q),2,girth=6)
    for q,t in ((7,2),(13,3),(17,2)): test(f"K_2,{t+1}-free q={q}",fueredi(q,t),2,codeg=t)
    for r,p in ((2,20),(3,12)): test(f"{r}-partite",multipartite(r,p),3)
