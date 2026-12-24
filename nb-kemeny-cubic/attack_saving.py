"""Test of the saving in Proposition 5: resistance between two special vertices <= 2N/11 - N'/100 + C, N' = vertices of degree >= 50.
Random chains of blocks (small cliques, big cliques, sparse and bipartite blocks), 0-3 hubs contracted to special vertices. Prints the largest excess per number of special vertices."""
import numpy as np,random,sys
rng=random.Random(int(sys.argv[1]));best={}
for trial in range(int(sys.argv[2])):
    A={};n=0;ports=[]
    def add(u,v):
        if u!=v: A[(min(u,v),max(u,v))]=A.get((min(u,v),max(u,v)),0)+1
    prev=None;nb=rng.randint(2,8)
    for b in range(nb):
        t=rng.choice(['K4','K4','K','big','big','bip','rnd']);k={'K4':4,'K':rng.randint(3,9),'big':rng.randint(51,110),'bip':rng.randint(6,130),'rnd':rng.randint(8,120)}[t]
        V=list(range(n,n+k));n+=k
        for i in range(k):
            for j in range(i):
                if t in('K4','K','big') or (t=='bip' and (i<k//2)!=(j<k//2)) or (t=='rnd' and rng.random()<q if t=='rnd' and (q:=[.1,.3,.6][b%3]) else False): add(V[i],V[j])
        if t=='rnd':
            for i in range(k): add(V[i],V[(i+1)%k])
        if prev:
            for _ in range(rng.choice([1,1,1,2,3])): add(rng.choice(prev),rng.choice(V))
        prev=V
    for key in A: A[key]=1
    q=rng.randint(0,2);S=[0,n-1]
    hubs=list(range(n,n+q));n+=q
    for z in hubs:
        for _ in range(rng.choice([5,60,300])):
            v=rng.randrange(n-q);A[(v,z)]=A.get((v,z),0)+1
    S+=hubs;sp=set(S);d=np.zeros(n)
    for (u,v),m in A.items(): d[u]+=m;d[v]+=m
    if min(d[v] for v in range(n) if v not in sp)<2: continue
    h=np.array([0. if v in sp else .5-1/d[v] for v in range(n)]);L=np.zeros((n,n))
    for (u,v),m in A.items():
        g=m/max(h[u]+h[v],1e-9);L[u,u]+=g;L[v,v]+=g;L[u,v]-=g;L[v,u]-=g
    b=np.zeros(n);b[0]=1;b[n-1-q]=-1;x=np.linalg.lstsq(L[1:,1:],b[1:],rcond=None)[0]
    R=-x[n-2-q]; N=n-len(sp);N1=sum(1 for v in range(n) if v not in sp and d[v]>=50)
    e=R-2*N/11+N1/100;key=len(sp)
    if key not in best or e>best[key]: best[key]=e
print(best)
