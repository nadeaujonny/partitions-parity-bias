import sympy as sp, networkx as nx, itertools
k=sp.symbols('k',positive=True); u=0
w,L,l,r,R=sp.symbols('w L l r R')
E=((k-1)*(L-u)**2+(l-u)**2+(k-1)*(L-w)**2+(l-w)**2+(r-w)**2+(w-u)**2
  +(k-1)*(u+1-R)**2+(u+1-r)**2+(u+1-l)**2+(k-1)*(w+1-R)**2+(w+1-r)**2
  +(k-1)*(l-L)**2+(k-1)*(r-L)**2+(k-1)**2*(R-L)**2+(k-1)*(R-l)**2+(k-1)*(R-r)**2)
s=sp.solve([sp.diff(E,v) for v in (w,L,l,r,R)],[w,L,l,r,R],dict=True)[0]
e=sp.factor(sp.simplify(E.subs(s))); lam=2*k+1; m=k+1
print("E =",e); print({str(a):sp.factor(b) for a,b in s.items()})
print("check:",sp.simplify((lam+1)*e-((lam**2-lam+4)/2-(m+1)/(2*m**2-1))))
def odd_chain(lam,n):
    k=(lam-1)//2; g=nx.Graph(); big=lam+3
    for i in range(n):
        end=i in(0,n-1); N=2*k
        g.add_edges_from(((i,a),(i,b)) for a,b in itertools.combinations(range(N),2) if end or (a,b)!=(k-1,k))
        if end: g.add_edges_from((("E",i,a),("E",i,b)) for a,b in itertools.combinations(range(big),2)); g.add_edges_from((("E",i,a),(i,b)) for a in range(big) for b in range(N))
        if i+1<n:
            j=i+1
            g.add_edges_from((("u",i),(j,a)) for a in range(k)); g.add_edges_from((("w",i),(j,a)) for a in range(k+1))
            g.add_edges_from((("u",i),(i,a)) for a in range(k-1,2*k)); g.add_edges_from((("w",i),(i,a)) for a in range(k,2*k)); g.add_edge(("u",i),("w",i))
    return g
for lam in range(5,24,2):
    g=odd_chain(lam,4); print(lam,min(d for _,d in g.degree()),nx.edge_connectivity(g),end="; ")
