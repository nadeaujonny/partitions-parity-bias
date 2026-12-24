"""Tests every inequality of the minimum-degree proof on random graphs (floating point)."""
import numpy as np,sys,random,math
from fractions import Fraction as F
from mindeg_proof import rows_side,row_end
rng=random.Random(int(sys.argv[1]));T=int(sys.argv[2])
DISC=[0]
SEG={}
cnt=dict(graphs=0,I1=0,I2=0,I3=0,I4=0,seg=0,block=0,cap=0,split=0,capend=0,charge=0);worst={k:-9. for k in cnt}
def upd(k,v): cnt[k]+=1; worst[k]=max(worst[k],v)
for _ in range(T):
    d=rng.randint(4,12);nc=rng.randint(1,4);sizes=[d+rng.choice([0,1,1,1,2,2,3,rng.randint(1,d)]) for _ in range(nc)]
    k=sum(sizes);A=np.zeros((k,k),int);st=[sum(sizes[:i]) for i in range(nc+1)]
    for c in range(nc):
        q=rng.choice([1,1,.9,.7,.5])
        for i in range(st[c],st[c+1]):
            for j in range(i+1,st[c+1]):
                if rng.random()<q: A[i,j]=A[j,i]=1
        if c+1<nc:
            for _ in range(rng.choice([2,2,2,3,4])):
                i=rng.randrange(st[c],st[c+1]);j=rng.randrange(st[c+1],st[min(nc,c+1+rng.choice([1,1,1,2]))]);A[i,j]=A[j,i]=1
    al,be=rng.randrange(st[0],st[1]),rng.randrange(st[nc-1],st[nc])
    if al==be: continue
    link=np.zeros(k,int);link[al]+=1;link[be]+=1
    for v in range(k):            # repair degrees
        c=max(i for i in range(nc) if st[i]<=v)
        while A[v].sum()+link[v]<d:
            w=[u for u in range(st[c],st[c+1]) if u!=v and not A[u,v]] or [u for u in range(k) if u!=v and not A[u,v]]
            if not w: break
            u=rng.choice(w);A[u,v]=A[v,u]=1
    # remove superfluous edges at random
    ed=[(i,j) for i in range(k) for j in range(i) if A[i,j]];rng.shuffle(ed)
    if rng.random()<.8:
        for i,j in ed:
            if A[i].sum()+link[i]>d and A[j].sum()+link[j]>d: A[i,j]=A[j,i]=0
    deg=A.sum(1)+link
    seen={al};q=[al]
    while q:
        z=q.pop()
        for u in np.nonzero(A[z])[0]:
            if u not in seen: seen.add(u);q.append(u)
    if len(seen)<k: DISC[0]+=1;continue
    if deg.min()<d: continue
    h=.5-1/deg;G=np.where(A>0,1/(h[:,None]+h[None,:]),0.);Lp=np.diag(G.sum(1))-G
    b=np.zeros(k);b[al]=1;b[be]=-1
    try: x=np.linalg.solve(Lp+1/k,b)
    except Exception: continue
    if np.abs(Lp@x-b).max()>1e-7: continue
    x-=x[be];o=np.argsort(x,kind='stable')
    if o[0]!=be: o=np.r_[[be],o[o!=be]]
    if o[-1]!=al: o=np.r_[o[o!=al],[al]]
    y=x[o];B=A[np.ix_(o,o)];g=np.diff(y);dg=deg[o];cnt['graphs']+=1
    e=[1]+[int(B[:j,j:].sum()) for j in range(1,k)]+[1]
    rho=(d-2)/(d*(d-1));H=1-1/d
    # skip graphs with a link inside (then it is a chain of blocks): bound still tested
    upd('block',h[al]+h[be]+y[-1]-rho*k if k>d else -9)
    for j in range(1,k): upd('I3',e[j]*g[j-1]-1)
    for a in range(0,k):
        for i in range(1,min(d,k-a)+1):
            v=sum((min(i,j)*(d+1-max(i,j))-e[a])*g[a+j-1] for j in range(1,d+1) if a+j<=k-1)
            upd('I1',v-H)
    a=dg[0];upd('I2',sum((a-j)*g[j-1] for j in range(1,a) if j<=k-1)-(1-1/a))
    for j in range(3,k-2):
        G_=lambda t:g[t-1]
        m1=min(G_(j-1),G_(j+1));oth=max(G_(j-1),G_(j+1));m2=min(G_(j-2),G_(j+2),oth)
        for c in (3,e[j]):
            if 3<=c<=e[j]: upd('I4',c*G_(j)+(c-1)*m1+(c-3)*m2-1)
    # segments between consecutive small cuts without passing edge
    sm=[j for j in range(k+1) if e[j]<=2]
    for u,v in zip(sm,sm[1:]):
        if v-u<2 or (u==0 and v==k and v-u<=d): continue
        if B[:u,v:].sum(): continue
        sh=lambda j,end:(h[end] if j in(0,k) else .25)
        L=v-u;drop=y[v-1]-y[u]
        if d>=5 and L>=2:      # the refined rows of mindeg_proof.py on real data
            D=L-1+e[u]+e[v];h1=1-F(1,d);hi=h1-F(1,D);ext=1-hi/h1;gs=g[u:v-1]
            assert dg[u:v].max()<=D
            for up in (True,False):
                lo,hg=(e[u],e[v]) if up else (e[v],e[u]); G2=gs if up else gs[::-1]
                port=[int(B[z,:u].sum()) if up else int(B[z,v:].sum()) for z in range(u,v)]
                part=None if lo!=2 else ('same' if 2 in port else 'diff')
                for pt,key in ((None,'cap'),(part,'split')):
                    for row,rhs in rows_side(d,L,lo,0,hi,ext*hg,pt)+rows_side(d,L,lo,0,h1,F(0),pt):
                        upd(key,sum(float(q)*z for q,z in zip(row,G2))-float(rhs))
                if lo==1:
                    a=int(dg[u] if up else dg[v-1]);row,rhs=row_end(L,a,1-F(1,a)-F(1,D),ext*hg);upd('capend',sum(float(q)*z for q,z in zip(row,G2))-float(rhs))
            if v<k and e[v]==2:            # cost of a small cut <= charges of the two sides
                w=[z for z in sm if z>v][0]; D2=w-v-1+e[v]+e[w]
                if not B[:v,w:].sum(): upd('charge',g[v-1]-((.5-1/D)/2+(.5-1/D2)/2))
        # side at a link (also an inner one) pays h of its end vertex, other small cuts pay 1/4
        def side_charge(j,above):
            if j==0: return h[be]
            if j==k: return h[al]
            if e[j]>1: return .25
            r,c=np.argwhere(B[:j,j:])[0]; return .5-1/dg[j+c] if above else .5-1/dg[r]
        vv=drop+side_charge(u,True)+side_charge(v,False)-rho*L
        SEG[d]=max(SEG.get(d,-9),vv)
        if d>=5: upd('seg',drop+(h[be] if u==0 else .25)+(h[al] if v==k else .25)-rho*L)
print(cnt);print({k:round(v,6) for k,v in worst.items()})
print('disconnected skipped',DISC,'segment maxima by delta',{d:round(float(v),4) for d,v in sorted(SEG.items())})
