"""Test of the stability estimate behind the exact extremal graphs: near-extremal graphs of order n with random defects.
K <= Psi(N) - c n^2 D - ... + Cn is tested through (K_extremal - K)/n^2 for defects in the chain (should stay above a positive constant),
(K_extremal-K)/n for one or two missing clique edges, and shifts of the sizes."""
import numpy as np,random,sys
import inspect,family_values
from family_values import barbell,cl
exec(inspect.getsource(family_values.K).replace("assert d.min()>2","assert d.min()>=2"))      # degree 2 is allowed here (h=0)
rng=random.Random(int(sys.argv[1]));T=int(sys.argv[2])
BL={'K4':(4,cl([0,1,2,3]),(0,1)),'K5':(5,cl(range(5)),(0,1)),'K5-':(5,[e for e in cl(range(5)) if e!=(0,1)],(0,1)),'K3':(3,cl(range(3)),(0,1)),'K4-':(4,[e for e in cl(range(4)) if e!=(0,1)],(0,1)),
    'K4same':(4,cl(range(4)),(0,0)),'K6':(6,cl(range(6)),(0,1)),'K33':(6,[(a,b) for a in (0,1,2) for b in (3,4,5)],(0,3)),'prism':(6,[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)],(0,5)),'K7':(7,cl(range(7)),(0,1)),'K12':(12,cl(range(12)),(0,1))}
def build(s1,s2,blocks,double=(),extra=0,miss=0):
    e=[];A=list(range(s1));B=list(range(s1,s1+s2));ea=cl(A);eb=cl(B)
    for _ in range(miss): ea.remove(rng.choice(ea))
    e=ea+eb;n=s1+s2;prev=[A[0],A[1]];allv=[]
    for i,b in enumerate(blocks):
        k,E,(p,q)=BL[b];e+=[(n+u,n+v) for u,v in E];e.append((prev[0],n+p))
        if i in double: e.append((prev[1],n+(p+2)%k))
        prev=[n+q,n+(q+2)%k];allv+=range(n,n+k);n+=k
    e.append((prev[0],B[0]))
    if len(blocks) in double: e.append((prev[1],B[1]))
    S=set(map(lambda t:(min(t),max(t)),e))
    for _ in range(extra):
        u=rng.choice(allv);v=rng.randrange(n)
        if u!=v:S.add((min(u,v),max(u,v)))
    return n,sorted(S)
def best(n):
    L0=round((n-49)/12);return max(K(*barbell((n-4*L+1)//2,(n-4*L)//2,L)) for L in (L0-1,L0,L0+1))
worst={}
for _ in range(T):
    n=rng.choice([480,600,720]);kind=rng.choice(['block','double','extra','miss','size']);L=round((n-49)/12)+rng.randint(-1,1);bl=['K4']*L;kw={}
    if kind=='block':
        for _ in range(rng.randint(1,3)): bl[rng.choice([0,1,L//2,L-1])]=rng.choice([b for b in BL if b!='K4'])
    if kind=='double': kw['double']={rng.choice([0,1,L//2,L])}
    if kind=='extra': kw['extra']=rng.choice([1,2,3,10,40])
    if kind=='miss': kw['miss']=rng.randint(1,3)
    r=n-sum(BL[b][0] for b in bl);d=rng.choice([0,0,1]) if kind!='size' else rng.randint(2,6);s1=(r+1)//2+d;s2=r-s1
    if kind=='size' and s1-s2<2: continue
    nn,ed=build(s1,s2,bl,**kw);assert nn==n
    loss=(best(n)-K(n,ed))/(n if kind in('miss','size') else n*n)
    if kind not in worst or loss<worst[kind][0]: worst[kind]=(loss,n,sorted(set(bl)),kw,d)
for k,v in worst.items(): print(k,'smallest loss /'+('n' if k in('miss','size') else 'n^2'),round(v[0],5),v[1:])
