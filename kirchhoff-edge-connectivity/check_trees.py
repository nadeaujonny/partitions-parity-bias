"""Check lambda R_uv <= sum |i_e| <= E dist_T(u,v) exactly on random weighted graphs (all spanning trees enumerated), and Kf <= (k^3-k)/(6 lambda)."""
import itertools, random
from fractions import Fraction as Fr
random.seed(1)
def solve(A,b):
    n=len(A);M=[r[:]+[x] for r,x in zip(A,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0);M[i],M[p]=M[p],M[i]
        M[i]=[x/M[i][i] for x in M[i]]
        for r in range(n):
            if r!=i and M[r][i]!=0:
                f=M[r][i];M[r]=[x-f*y for x,y in zip(M[r],M[i])]
    return [r[-1] for r in M]
tight=0;cnt=0;worst=0
for trial in range(400):
    k=random.randint(3,6);E=[e for e in itertools.combinations(range(k),2) if random.random()<.75]
    if trial%8==0: E=[(i,i+1) for i in range(k-1)]+[(0,k-1)]
    c={e:Fr(1 if trial%8==0 else random.randint(1,6)) for e in E}
    lam=min(sum(w for (a,b),w in c.items() if (S>>a&1)!=(S>>b&1)) for S in range(1,2**(k-1)))
    if lam==0: continue
    cnt+=1
    # spanning trees
    Z=Fr(0);D=[[Fr(0)]*k for _ in range(k)]
    for T in itertools.combinations(E,k-1):
        adj=[[] for _ in range(k)]
        for a,b in T: adj[a].append(b);adj[b].append(a)
        dist=[]
        for s in range(k):
            d={s:0};st=[s]
            for x in st:
                for y in adj[x]:
                    if y not in d: d[y]=d[x]+1;st.append(y)
            dist.append(d)
        if len(dist[0])<k: continue
        w=Fr(1)
        for e in T: w*=c[e]
        Z+=w
        for u in range(k):
            for v in range(k): D[u][v]+=w*dist[u][v]
    kf=Fr(0);EW=Fr(0)
    for u,v in itertools.combinations(range(k),2):
        idx=[i for i in range(k) if i!=v];L=[[Fr(0)]*(k-1) for _ in idx]
        for (a,b),w in c.items():
            for x,y in((a,b),(b,a)):
                if x!=v:
                    L[idx.index(x)][idx.index(x)]+=w
                    if y!=v: L[idx.index(x)][idx.index(y)]-=w
        f=solve(L,[Fr(int(i==u)) for i in idx]);F=dict(zip(idx,f));F[v]=Fr(0)
        R=F[u];I=sum(w*abs(F[a]-F[b]) for (a,b),w in c.items());d=D[u][v]/Z
        assert lam*R<=I<=d; kf+=R;EW+=d
    b=Fr(k**3-k,6); assert lam*kf<=EW<=b
    tight+=lam*kf==b; worst=max(worst,lam*kf/b if trial%8 else 0)
print(cnt,"graphs ok; equality in",tight,"; largest ratio among random ones",float(worst))
