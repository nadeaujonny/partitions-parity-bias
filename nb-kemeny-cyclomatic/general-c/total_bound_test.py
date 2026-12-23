"""Test the key lemma: for every kernel, every prob. measure mu without mass on bridges and with every end of mass <= 1/2,
 12 mu'R mu <= 2(l-3) + 5 sum_i 2 mu_i(1-mu_i) + 3(c-l) + k*Lam,   k = 10/3 (l>=3), 3 (l=2)."""
import numpy as np, networkx as nx, sys, glob, nbk_resist as R
from split import Rm
def struct(ker):
    V=1+max(map(max,ker));E=len(ker);par=list(range(E))
    G=nx.Graph();G.add_nodes_from(range(V))
    for u,v in ker:
        if u!=v:G.add_edge(u,v)
    blocks=[]
    for es in nx.biconnected_component_edges(G):
        s={tuple(sorted(e)) for e in es};blocks.append([i for i,e in enumerate(ker) if e in s])
    loops=[[i for i,(a,b) in enumerate(ker) if a==b==v] for v in range(V)]
    bridges=[b[0] for b in blocks if len(b)==1];nb=[b for b in blocks if len(b)>1]
    beta=[0]*V;kap=[[] for _ in range(V)]
    for e in bridges:
        for x in ker[e]:beta[x]+=1
    for j,b in enumerate(nb):
        for x in {x for e in b for x in ker[e]}:kap[x].append(j)
    ends=[]
    for v in range(V):
        if beta[v]==1 and not kap[v]:ends.append(list(loops[v]))
    for j,b in enumerate(nb):
        vs={x for e in b for x in ker[e]};ex=[v for v in vs if (beta[v],len(kap[v]))!=(0,1)]
        if len(ex)==1:ends.append(b+[i for v in vs if v not in ex for i in loops[v]])
        if len(ex)==0:return None
    if V==1:return None
    return bridges,ends
if __name__=="__main__":
  rng=np.random.default_rng(1)
  for c in map(int,sys.argv[1:]):
    w={};n0=0;sing=-9
    for num,ker in enumerate(R.readbin(sorted(glob.glob(f"b/b{c}_v*.bin")))):
        if c==7 and num%12:continue
        M=Rm(ker);st=struct(ker)
        if st is None:
            n0+=1;s=R.qpf(M,np.zeros(len(ker)),1.0);k=len(s);A=np.zeros((k+1,k+1));A[:k,:k]=2*M[np.ix_(s,s)];A[:k,k]=-1;A[k,:k]=1;sing=max(sing,np.linalg.solve(A,np.r_[np.zeros(k),1.])[k]/2-(c/4-5/24));continue
        br,en=st;l=len(en);E=len(ker);kk=10/3 if l>=3 else 3
        N=np.zeros((l,E))
        for i,e in enumerate(en):N[i,e]=1
        lam=np.ones(E)-N.sum(0);ok=np.ones(E,bool);ok[br]=False;idx=np.where(ok)[0]
        Q=12*M+10*N.T@N;L=-10*N.sum(0)-kk*lam;const=2*(l-3)+3*(c-l)
        best=-9
        for tr in range(14 if c<7 else 6):
            m=np.zeros(E)
            if tr<2:
                for e in en:m[rng.choice(e)]+=1/l
            else:m[idx]=rng.dirichlet(np.full(len(idx),.25 if tr%2 else .8))
            if (N@m>.5).any():
                m[:]=0
                for e in en:m[rng.choice(e)]+=1/l
            f=m@Q@m+L@m
            for _ in range(60):           # pairwise exact line search (best pair), respecting mu>=0 and end mass<=1/2
                g=2*Q@m+L;im=False
                for a in idx[np.argsort(-g[idx])][:4]:
                    for b in idx[np.argsort(g[idx])]:
                        if a==b or m[b]<=1e-12:continue
                        t=m[b]
                        for i in range(l):
                            if N[i,a] and not N[i,b]:t=min(t,.5-N[i]@m)
                        if t<=1e-12:continue
                        s1=g[a]-g[b];s2=Q[a,a]+Q[b,b]-2*Q[a,b];c_=[t]+([-s1/2/s2] if s2<0 and 0<-s1/2/s2<t else [])
                        t=max(c_,key=lambda x:s1*x+s2*x*x)
                        if s1*t+s2*t*t>1e-10:m[a]+=t;m[b]-=t;im=True;break
                    if im:break
                if not im:break
            best=max(best,m@Q@m+L@m-const)
        x=w.setdefault(l,[0,-9,None]);x[0]+=1
        if best>x[1]:x[1]=best;x[2]=ker
    print("c",c,"no-end kernels",n0,"max S-target",round(sing,4))
    for l in sorted(w):print("   ends",l,"kernels",w[l][0],"max violation (units 1/12)",round(w[l][1],6),w[l][2],flush=True)
