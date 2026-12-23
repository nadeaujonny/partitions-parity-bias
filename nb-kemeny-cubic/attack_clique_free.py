# test (not used in the proof): structural claims for clique-free graphs and the four-way split at crossings
import networkx as nx, random, sys, math, time
src=open('attack_pieces.py').read().split("stat=")[0].replace("import networkx as nx, random, sys, math","");exec(src)
rnd=random.Random(int(sys.argv[1]));T0=time.time();cnt=0;mxX=0;worst={}
def free(G,cls):
    if cls=='tf': return not any(set(G[u])&set(G[v]) for u,v in G.edges)
    for u,v in G.edges:
        c=set(G[u])&set(G[v])
        if any(set(G[x])&c for x in c): return False
    return True
def check(G,cls,a=0,b=1):
    global mxX
    H0=G
    try: seps,out=pieces(G,a,b)
    except AssertionError: raise
    d={v:G.degree(v)+(v in(a,b)) for v in G};cost=0;fl={}
    def add(u,v,f): fl[(u,v)]=fl.get((u,v),0)+f
    for i,K in enumerate(out):
        s,t=seps[i],seps[i+1]
        if not nx.has_path(G.subgraph(K|{s,t}),s,t): return None
        S=G.subgraph(K|{s,t})
        if nx.edge_connectivity(S,s,t)<2: return None
        P,Q=two_paths(G,s,t,K);A,B=len(P),len(Q);T=A+B
        pairs={(j+1,k+1) for j,p in enumerate(P) for k,q in enumerate(Q) if G.has_edge(p,q)}
        diag={}
        for j,k in pairs: diag.setdefault(j+k,[]).append((j,k))
        N1=len(diag);X=[sorted(v) for v in diag.values() if len(v)==2]
        assert all(len(v)<=2 for v in diag.values())
        assert N1<=(max(0,-(-(T-3)//2)) if cls=='tf' else T-1) or not pairs,(N1,T,cls)
        for v in X: assert v[1]==(v[0][0]+1,v[0][1]-1)
        mxX=max(mxX,len(X))
        inn=set(P)|set(Q)
        for w in K-inn:
            nb=set(G[w]);ends=(s in nb)+(t in nb);inner=len(nb&inn)
            if cls=='tf':
                assert inner+(0)<=4 and (ends==0 or inner<=2) and (ends<2 or inner==0),('tf out',ends,inner,P,Q)
            else:
                assert inner<=6 and (ends==0 or inner<=4)
                if T==1: assert ends+inner<=2
                if T==2 and N1: assert (ends==2 and inner<=1) or ends<2 and inner<=2
        for path in (P,Q):
            full=[s]+path+[t]
            for x,y in zip(full,full[1:]): add(x,y,.5)
        for (j,k),(j2,k2) in X:
            pj,pj1,qk1,qk=P[j-1],P[j],Q[k2-1],Q[k-1]
            add(pj,pj1,-.25);add(qk1,qk,-.25);add(pj,qk,.25);add(qk1,pj1,.25)
    bal={v:0 for v in G};sq={v:0 for v in G}
    for (u,v),f in fl.items():
        assert G.has_edge(u,v) and f>.2; bal[u]-=f;bal[v]+=f;sq[u]+=f*f;sq[v]+=f*f
    sq[a]+=1;sq[b]+=1;bal[a]+=1;bal[b]-=1
    assert all(abs(x)<1e-9 for x in bal.values())
    return sum(hh(d[v])*sq[v] for v in G)
while time.time()-T0<float(sys.argv[2]):
    cls=rnd.choice(['tf','k4f']);k=rnd.randint(5,15);G=nx.cycle_graph(k);cur=None;rho=2/15 if cls=='tf' else 1/6
    for it in range(500):
        H=G.copy()
        for _ in range(rnd.randint(1,4)):
            u,v=rnd.sample(range(k),2);H.remove_edge(u,v) if H.has_edge(u,v) else H.add_edge(u,v)
        if H.has_edge(0,1) and cls=='tf' and k<5: continue
        if min(dict(H.degree).values())<2 or not nx.is_connected(H) or not free(H,cls): continue
        c=check(H,cls)
        if c is None: continue
        cnt+=1;e=c-rho*k
        # objective alternates: large excess, or many edges (to reach many crossings)
        o=e if it%2 else e+.02*H.number_of_edges()
        if cur is None or o>=cur or rnd.random()<.05: G,cur=H,o
        if e>worst.get((cls,k),-9): worst[(cls,k)]=e
print("graphs",cnt,"max crossings",mxX);print({k:round(v,4) for k,v in sorted(worst.items())})
