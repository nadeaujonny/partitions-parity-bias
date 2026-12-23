import numpy as np,sys,itertools
from family_values import K
from extremal_family import build
def types(n,s,t,L):
    # colour vertices by automorphism class: clique A generic / x, clique C generic / y, blocks (i, role)
    c={}
    for v in range(s): c[v]=('A',v if v<2 else 2)     # keep a few distinct generic vertices
    for v in range(s,s+t): c[v]=('C',v-s if v-s<2 else 2)
    return c
def moves(n,s,t,L,ed):
    S=set(tuple(sorted(e)) for e in ed);A=[0,1,2];C=[s,s+1,s+2];B=list(range(s+t,n));rep=A+C+B
    out=[]
    for a,b in itertools.combinations(rep,2):
        out.append(((a,b),))
    return S,out
def tog(S,m):
    T=set(S)
    for e in m:
        e=tuple(sorted(e))
        T.symmetric_difference_update({e})
    return T
def val(n,T):
    d=np.zeros(n,int)
    for u,v in T:d[u]+=1;d[v]+=1
    if d.min()<3:return -1
    try:return K(n,list(T))
    except np.linalg.LinAlgError:return -1
for n,s,t,L in ((201,74,75,13),(202,75,75,13)):
    N,ed=build(s,t,['K4']*L);S,mv=moves(n,s,t,L,ed);k0=K(n,ed);res=[]
    # single toggles near the left end, middle and right end of the chain only (3 blocks each) to save time
    keep=set([0,1,2,s,s+1,s+2]+list(range(s+t,s+t+12))+list(range(s+t+20,s+t+28)))
    mv=[m for m in mv if all(v in keep for v in m[0])]
    for m in mv:
        v=val(n,tog(S,m));res.append((v-k0,m))
    res.sort(reverse=True);print(n,k0,'single toggles',len(mv),'best',res[:4],flush=True)
    top=[m[0] for d,m in res if d>-60][:40];r2=[]
    for a,b in itertools.combinations(top,2): r2.append((val(n,tog(S,(a,b)))-k0,(a,b)))
    r2.sort(reverse=True);print('   double toggles',len(r2),'best',r2[:3],flush=True)
