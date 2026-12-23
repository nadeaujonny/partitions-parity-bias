# test (not used in the proof) of the structural lemma and cost bounds in nb-kemeny-cubic-sharp.pdf: random search for blocks with large excess
# usage: attack_pieces.py SEED SECONDS
import networkx as nx, random, sys, math
def hh(d): return .5-1/d
def pieces(G,a,b):
    """ordered separators, and node set for each piece"""
    P=nx.shortest_path(G,a,b);seps=[a]
    for v in P[1:-1]:
        H=G.copy();H.remove_node(v)
        if not nx.has_path(H,a,b): seps.append(v)
    seps.append(b);H=G.copy();H.remove_nodes_from(seps);out=[set() for _ in seps[1:]]
    ix={v:i for i,v in enumerate(seps)}
    for K in nx.connected_components(H):
        att=sorted({ix[w] for v in K for w in G[v] if w in ix})
        assert att and len(att)<=2 and att[-1]-att[0]<=1,('attach',att)
        i=min(att[0],len(out)-1);out[i]|=K
    return seps,out
def two_paths(G,s,t,K):
    D=nx.DiGraph();
    for v in K: D.add_edge((v,0),(v,1),capacity=1,weight=1)
    I=lambda v:(v,0) if v in K else v
    O=lambda v:(v,1) if v in K else v
    S=G.subgraph(K|{s,t})
    for u,v in S.edges:
        for x,y in((u,v),(v,u)):
            if y==s or x==t: continue
            D.add_edge(O(x),I(y),capacity=1,weight=0)
    D.nodes[s]['demand']=-2;D.nodes[t]['demand']=2
    f=nx.min_cost_flow(D);paths=[]
    for _ in 0,1:
        p=[];x=s
        while x!=t:
            y=next(y for y,c in f[x].items() if c>0);f[x][y]-=1;x=y
            if x!=t:
                if x[1]==0:p.append(x[0])
        paths.append(p)
    return paths
stat={'E':-9,'maxex':{}}
def cost(G,a,b):
    if nx.has_bridges(G):
        for u,v in nx.bridges(G):
            H=G.copy();H.remove_edge(u,v)
            if not nx.has_path(H,a,b): return None
    seps,out=pieces(G,a,b);d={v:G.degree(v)+(v in(a,b)) for v in G};c=1.5*(hh(d[a])+hh(d[b]))+sum(hh(d[v]) for v in seps[1:-1])
    for i,K in enumerate(out):
        s,t=seps[i],seps[i+1];P,Q=two_paths(G,s,t,K);T=len(P)+len(Q);inn=set(P)|set(Q)
        assert len(inn)==T
        E=sum(G.has_edge(p,q) for p in P for q in Q)
        assert E<=(3*T-2)/2,('E',P,Q)
        for path in(P,Q):
            full=[s]+path+[t]
            assert all(abs(full.index(x)-full.index(y))==1 or {x,y}=={s,t} for x in full for y in full if G.has_edge(x,y)),('chord',full)
        for w in K-inn:
            nb=set(G[w]);
            for path in(P,Q):
                pos=[j for j,x in enumerate([s]+path+[t]) if x in nb]
                assert not pos or pos[-1]-pos[0]<=2,('win',w,path)
        c+=sum(.5*hh(d[v]) for v in inn)
    return c
def ok(G): return nx.is_connected(G) and all(G.degree(v)>=2 for v in G)
rnd=random.Random(int(sys.argv[1]));tests=0
import time;T0=time.time();best={}
while time.time()-T0<float(sys.argv[2]):
    k=rnd.randint(4,16);p=rnd.choice([.15,.25,.4,.6,.8])
    G=nx.gnp_random_graph(k,p,seed=rnd.randrange(10**9));cur=None
    if not ok(G): continue
    for it in range(400):
        H=G.copy()
        for _ in range(rnd.randint(1,3)):
            u,v=rnd.sample(range(k),2)
            H.remove_edge(u,v) if H.has_edge(u,v) else H.add_edge(u,v)
        if not ok(H): continue
        c=cost(H,0,1);tests+=1
        if c is None: continue
        e=c-2*k/11
        if cur is None or e>=cur or rnd.random()<math.exp((e-cur)/.02): G,cur=H,e
        if e>best.get(k,(-9,))[0]: best[k]=(e,len(pieces(H,0,1)[1]),sorted(H.edges))
print("graphs tested",tests)
for k in sorted(best): print(k,'%.4f'%best[k][0],'pieces',best[k][1])
