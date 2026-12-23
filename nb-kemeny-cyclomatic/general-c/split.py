import numpy as np, itertools, sys, glob, nbk_resist as R
from ind2 import S
from ind import fA
def Rm(ker):
    A,q=fA(ker);return (A-2-(q[:,None]+q[None])/2)/2
def splits(ker):
    """all ways to split a vertex of degree>=4 into two of degree>=3 joined by a new edge; new edge is appended last"""
    V=1+max(map(max,ker));H=[[] for _ in range(V)]
    for e,(u,v) in enumerate(ker):H[u].append((e,0));H[v].append((e,1))
    for v in range(V):
        h=H[v];d=len(h)
        if d<4:continue
        for r in range(2,d//2+1):
            for A in itertools.combinations(range(1,d) if 2*r==d else range(d),r):
                k=[list(x) for x in ker]
                for i in A:e,s=h[i];k[e][s]=V
                yield v,[tuple(x) for x in k]+[(v,V)]
if __name__=="__main__":
  for c in map(int,sys.argv[1:]):
    bad=[];n=0;fixed=0;rnd=0
    rng=np.random.default_rng(0)
    for ker in R.readbin(sorted(glob.glob(f"b/b{c}_v*.bin"))):
        sp=list(splits(ker))
        if not sp:continue
        n+=1;s,mu,M,q=S(ker);v=[(np.r_[mu,0]@Rm(k)@np.r_[mu,0],k) for _,k in sp];b=max(v)[0]
        if b<s-1e-9:
            fixed+=1;b2=max(S(k)[0] for _,k in sp)
            if b2<s-1e-9:bad.append((s-b2,s,ker))
        if c<=5:
            for _ in range(5):
                m=rng.dirichlet(np.full(len(ker),.4));m0=np.r_[m,0]
                if max(m0@Rm(k)@m0 for _,k in sp)<m@M@m-1e-9:rnd+=1
    bad.sort(key=lambda x:-x[0]);print("c",c,"noncubic",n,"same mu fails:",fixed,"S fails:",len(bad),"random mu fails:",rnd,"of",5*n)
    for x in bad[:6]:print("   ",x)
