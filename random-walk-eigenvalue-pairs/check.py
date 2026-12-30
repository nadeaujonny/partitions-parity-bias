"""Checks for random-walk-eigenvalue-pairs.pdf.  usage: python3 check.py [N] [geng]   (numpy; geng from nauty)
1. the construction in the proof of Theorem 1 on random graphs with few links between dense parts
2. theta_k + theta_{n+1-k} <= 1 - 1/Delta for all connected graphs with 2..N vertices (exception: C5)"""
import numpy as np, subprocess, sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 8; GENG=sys.argv[2] if len(sys.argv)>2 else "geng"
rng=np.random.default_rng(7); c=0
for _ in range(10000):
    m=int(rng.integers(1,6)); z=rng.integers(2,8,m); lab=np.repeat(np.arange(m),z); n=len(lab)
    P=np.where(lab[:,None]==lab[None],rng.uniform(.5,1),rng.uniform(0,.12)); A=np.triu(rng.random((n,n))<P,1).astype(float); A+=A.T; d=A.sum(0)
    if d.min()<1: continue
    D=d.max(); th,V=np.linalg.eigh(A/np.sqrt(np.outer(d,d))); th=th[::-1]; V=V[:,::-1]; S=[]
    for v in rng.permutation(n):
        if not any(A[v,x] for x in S): S.append(v)
    T=[v for v in range(n) if v not in S]; L=np.diag(d)-A
    for k in range(1,n+1):
        e=max(1-th[k-1],0)
        if e>=1/D-1e-6: break
        q=(V[:,:k]/np.sqrt(d)[:,None])[T]; Y=np.zeros((n,k)); Y[S]=(A[np.ix_(S,T)]@q)/(d[S][:,None]*(1/D-e)); Y[T]=-q
        assert np.linalg.eigvalsh(Y.T@(L-(1+1/D-e)*np.diag(d))@Y).min()>-1e-8*max(1,(Y**2).sum()); assert np.linalg.svd(Y)[1].min()>1e-9
        c+=1
assert c>1000
print("Theorem 1: construction checked in",c,"cases")
c=0
for _ in range(10000):   # Theorem 2: random reversible chains without holding
    m=int(rng.integers(1,5)); z=rng.integers(2,6,m); lab=np.repeat(np.arange(m),z); n=len(lab)
    sup=np.triu(rng.random((n,n))<np.where(lab[:,None]==lab[None],rng.uniform(.6,1),rng.uniform(0,.08)),1)
    C=np.where(sup,np.exp(rng.normal(0,.4,(n,n))),0); C=C+C.T; pi=C.sum(0)
    if pi.min()<=0: continue
    P=C/pi[:,None]; p0=P[P>0].min(); th=np.linalg.eigvalsh(C/np.sqrt(np.outer(pi,pi)))[::-1]
    g=th>1-p0+1e-9; c+=g.sum(); assert (th+th[::-1])[g].max(initial=-9)<=1-p0+1e-8
print("Theorem 2 checked in",c,"cases")
for n in range(2,N+1):
    p=subprocess.Popen([GENG,"-cq",str(n)],stdout=subprocess.PIPE); iu=[(i,j) for j in range(1,n) for i in range(j)]; tot=0; bad=[]
    while True:
        l=p.stdout.readlines(3_000_000)
        if not l: break
        B=np.frombuffer(b"".join(l),np.uint8).reshape(len(l),-1)[:,1:-1]-63
        bits=((B[:,:,None]>>np.arange(5,-1,-1))&1).reshape(len(l),-1)[:,:len(iu)].astype(float); A=np.zeros((len(l),n,n))
        for r,(i,j) in enumerate(iu): A[:,i,j]=A[:,j,i]=bits[:,r]
        d=A.sum(1); t=np.linalg.eigvalsh(A/np.sqrt(d[:,:,None]*d[:,None,:])); s=1-1/d.max(1)-(t+t[:,::-1]).max(1)
        tot+=len(l); bad+=[l[i].decode().strip() for i in np.where(s<-1e-9)[0]]
    print(n,"vertices:",tot,"connected graphs, exceptions:",bad,flush=True)
