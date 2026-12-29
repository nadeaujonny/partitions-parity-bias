"""Turn a cell solution into a real periodic graph, check simple / degrees / edge-connectivity / resistance per vertex."""
import json,sys,random,networkx as nx,numpy as np
from collections import defaultdict
def realize(rec,copies,tries=300,seed=0):
    rnd=random.Random(seed);n=rec['n'];L=rec['L'];off=np.r_[0,np.cumsum(n)];N=int(off[-1])
    for _ in range(tries):
        deg=[0]*N;E=[]
        def pick(cands,q):
            # choose q pairs keeping quotient degrees even
            ch=[]
            cands=list(cands);rnd.shuffle(cands)
            for _ in range(q):
                c=min(cands,key=lambda p:deg[p[0]]+deg[p[1]]);cands.remove(c);deg[c[0]]+=1;deg[c[1]]+=1;ch.append(c)
            return ch
        B=sorted(rec['b'],key=lambda e:-(e[3]/((n[e[0]]*n[e[1]]) if not(e[0]==e[1] and e[2]==0) else max(1,n[e[0]]*(n[e[0]]-1)/2))))
        for i,j,k,w in B:
            I=range(off[i],off[i+1]);J=range(off[j],off[j+1])
            c=[(a,b) for a in I for b in J if not(i==j and k==0 and a>=b)]
            E+=[(a,b,k) for a,b in pick(c,w)]
        if min(deg)>=L: break
    else: return None
    G=nx.Graph()
    for c in range(copies):
        for a,b,k in E: G.add_edge((a,c),(b,(c+k)%copies))
    return N,E,G
def check(rec):
    r=realize(rec,8)
    if r is None: return "no realization"
    N,E,G=r
    con=nx.edge_connectivity(G)   # closed chain of 8 periods
    # open chain: resistance per period from long chain with clamped ends
    # local connectivity: consecutive vertices joined by L edge-disjoint paths inside an open window of 7 periods
    H=nx.Graph()
    for c in range(7):
        for a,b,k in E:
            if c+k<7:H.add_edge((a,c),(b,c+k))
    ok=all(nx.edge_connectivity(H,(0,3),(v,c))>=rec['L'] for v in range(N) for c in (3,4) if (v,c)!=(0,3))
    # energy per period from exact potentials
    idx={a:a for a in range(N)};A=np.zeros((N,N));r=np.zeros(N)
    for a,b,k in E:
        A[a,a]+=1;A[b,b]+=1;A[a,b]-=1;A[b,a]-=1;r[a]+=k;r[b]-=k
    x=np.linalg.lstsq(A,r,rcond=None)[0];e=sum((x[b]+k-x[a])**2 for a,b,k in E)
    return dict(L=rec['L'],N=N,c=round(N*e,6),closed_conn=con,open_window_ok=ok,mindeg=min(d for _,d in G.degree()))
if __name__=="__main__":
    best={}
    for f in sys.argv[1:]:
        for l in open(f):
            r=json.loads(l)
            if r['int'] is not None: best.setdefault(r['L'],[]).append(r)
    for L in sorted(best):
        for r in sorted(best[L],key=lambda r:(r['int'],sum(r['n'])))[:6]:
            c=check(r)
            print(L,r['int'],r['n'],c,flush=True)
            if isinstance(c,dict) and c['closed_conn']>=L and c['open_window_ok']: break
