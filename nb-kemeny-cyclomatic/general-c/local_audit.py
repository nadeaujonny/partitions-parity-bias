"""Second, structural audit: recompute every cost piece of the proof from the actual network and test each local inequality of the note on real kernels
with random measures (not only the total)."""
import numpy as np, sys, glob, networkx as nx, nbk_resist as R
from split import Rm
rng=np.random.default_rng(5);y=lambda x:2*x*(1-x)
def run(ker,mu):
    V=1+max(map(max,ker));E=len(ker);M=Rm(ker);d=np.zeros(V)
    for u,v in ker:d[u]+=1;d[v]+=1
    G=nx.Graph();G.add_nodes_from(range(V));G.add_edges_from((u,v) for u,v in ker if u!=v)
    bl=[[i for i,e in enumerate(ker) if e in {tuple(sorted(x)) for x in es}] for es in nx.biconnected_component_edges(G)]
    br=[b[0] for b in bl if len(b)==1];nb=[b for b in bl if len(b)>1];lo=[[i for i,(a,b) in enumerate(ker) if a==b==v] for v in range(V)]
    vs=[{x for e in b for x in ker[e]} for b in nb];beta=[sum(v in ker[e] for e in br) for v in range(V)];kap=[[j for j in range(len(nb)) if v in vs[j]] for v in range(V)]
    ex=[[v for v in vs[j] if (beta[v],len(kap[v]))!=(0,1)] for j in range(len(nb))]
    if V==1 or (not br and not any(ex)):return None
    eta=6-12/d;mu=mu.copy();mu[br]=0;mu/=mu.sum();cost=0;tot=12*mu@M@mu
    H=nx.MultiGraph();H.add_nodes_from(range(V))
    for i,(u,v) in enumerate(ker):
        if i not in br:H.add_edge(u,v,i)
    ybr={}
    for e in br:
        K=nx.Graph(G);K.remove_edge(*ker[e]);side=nx.node_connected_component(K,ker[e][0]);p=sum(mu[i] for i,(a,b) in enumerate(ker) if a in side and i!=e);ybr[e]=y(p);cost+=(eta[ker[e][0]]+eta[ker[e][1]])*y(p)
    for v in range(V):
        for i in lo[v]:cost+=eta[v]/2*y(mu[i])
    cb=[]
    for j,b in enumerate(nb):
        K=nx.Graph();K.add_nodes_from(range(V));K.add_edges_from((u,v) for i,(u,v) in enumerate(ker) if u!=v and i not in b);pi={}
        for i in b:pi[("e",i)]=mu[i]
        for v in vs[j]:
            c=nx.node_connected_component(K,v);pi[("v",v)]=sum(mu[i] for i,(a,bb) in enumerate(ker) if i not in b and a in c)
        N=nx.Graph()
        for i in b:
            for x in ker[i]:N.add_edge(("e",i),("v",x),g=1/(.5-1/d[x]))
        k=list(pi);L=nx.laplacian_matrix(N,nodelist=k,weight="g").toarray();P=np.linalg.pinv(L);D=np.diag(P);RB=D[:,None]+D[None]-2*P;q=np.array([pi[x] for x in k])
        w=sum(1-2/d[u] for u in vs[j]);assert RB.max()<=w/4+1e-9;c12=12*q@RB@q;assert c12<=3*w*(1-q@q)+1e-9;cb.append((c12,w,1-q@q));cost+=c12
    assert abs(cost-tot)<1e-7,(cost,tot)
    # nodes
    bb=[len(b)-len(vs[j])+1 for j,b in enumerate(nb)];dec=[[v for v in vs[j] if v not in ex[j] and lo[v]] for j in range(len(nb))]
    mass=[sum(mu[i] for i in b)+sum(mu[i] for v in dec[j] for i in lo[v]) for j,b in enumerate(nb)]
    endb=[len(ex[j])==1 and bb[j]<=2 and mass[j]<=.5 for j in range(len(nb))];mid=[j for j in range(len(nb)) if not endb[j]]
    lend=[v for v in range(V) if beta[v]==1 and not kap[v]];mv=[v for v in range(V) if beta[v]+len(kap[v])>=2]
    ends=[sum(mu[i] for i in lo[v]) for v in lend]+[mass[j] for j in range(len(nb)) if endb[j]];l=len(ends)
    if not mv:return None
    assert l==2+sum(beta[v]+len(kap[v])-2 for v in mv)+sum(len(ex[j])-2 for j in mid)
    X={};worst=9
    for j in range(len(nb)):
        dl=sum(eta[v]/2*y(mu[i]) for v in dec[j] for i in lo[v]);nl=sum(len(lo[v]) for v in dec[j])
        if endb[j]:X[j]=5*y(mass[j])+3*(bb[j]+nl-1)-cb[j][0]-dl
        else:
            t=len(ex[j]);s=2*(t-3)+3*bb[j]+3*nl-cb[j][0]-dl+sum(4-sum(v in ker[e] for e in nb[j])-6/d[v] for v in ex[j])
            heavy=t==1 and bb[j]<=2;worst=min(worst,s+(1.25 if heavy else 3*mass[j]))
    for v in lend:
        e=[e for e in br if v in ker[e]][0];worst=min(worst,5*y(sum(mu[i] for i in lo[v]))+3*(len(lo[v])-1)-(eta[v]+2)*ybr[e]-sum(eta[v]/2*y(mu[i]) for i in lo[v]))
    for v in mv:
        ki=[j for j in kap[v] if not endb[j]];s=2*(beta[v]+len(kap[v])-3)+3*len(lo[v])+2*len(ki)+sum(X[j] for j in kap[v] if endb[j])
        for e in br:
            if v in ker[e]:
                o=ker[e][0]+ker[e][1]-v;s-=(eta[v]-2)*ybr[e] if o in lend else eta[v]*ybr[e]-1
        s-=sum(eta[v]/2*y(mu[i]) for i in lo[v]);s-=sum(4-sum(v in ker[e] for e in nb[j])-6/d[v] for j in ki);worst=min(worst,s+3*sum(mu[i] for i in lo[v]))
    return worst
if __name__=="__main__":
  for c in map(int,sys.argv[1:]):
    w=9;n=0
    for k,ker in enumerate(R.readbin(sorted(glob.glob(f"b/b{c}_v*.bin")))):
        if c==6 and k%5:continue
        for a in (.05,.15,.5,2) if c<6 else (.05,.3):
            for _ in range(6 if c<6 else 3):
                x=run(ker,rng.dirichlet(np.full(len(ker),a))+1e-12)
                if x is not None:n+=1;w=min(w,x)
    print("c",c,"tests",n,"smallest local surplus",w,flush=True)
