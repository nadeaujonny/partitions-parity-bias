"""Checks for laplacian-eigenvalue-pairs.pdf.  usage: python3 check.py [N] [geng]   (needs numpy, sympy, geng from nauty)
1. the identities of the case d = 5, symbolically;  2. the construction of Theorem 1 on random graphs;
3. mu_k + mu_{n+1-k} >= delta + 1 for all connected graphs with 2..N vertices (exception: C5)."""
import numpy as np, subprocess, sys
from sympy import symbols, expand, simplify, solve, Poly, Rational
N=int(sys.argv[1]) if len(sys.argv)>1 else 8; GENG=sys.argv[2] if len(sys.argv)>2 else "geng"
x,t,a,b,c,w=symbols("x t a b c w")
A=expand((x-5)*(x-t)*(a*x+b)+1); B=expand((x+5)*(x+4-t)*(a*x+c)-1)
h=A.subs(solve(Poly(A-B,x).coeffs(),[a,b,c],dict=True)[0])
D=40*(9-t)**2*(5+t); f=h+(73-5*t)/D*(x-t)*(x+4-t)*(25-x**2)
assert simplify(f+1-(x+5)*(x+4-t)**2*(405-17*t-(73-5*t)*x)/D)==0
assert simplify(f-1-(x-t)*(5-x)*(3368+909*x+73*x**2-749*t-146*t*x-5*t*x**2+33*t**2+5*t**2*x)/D)==0
co=Poly(expand(simplify(f*D)),x).all_coeffs()[::-1]
tr=co[0]+5*co[2]+co[3]*w+co[4]*(45-w)
assert simplify(tr/D+(5-t)*(t-2)*(94-5*t)/(2*(9-t)**2*(5+t))+(10*t**2-189*t+471)*w/D)==0
assert simplify((f+1).subs(x,4-t)-(4-t)**2*(113+76*t-5*t**2)/(10*(9-t)*(5+t)))==0
print("d = 5: identities hold")
F=lambda X,T:(X+5)*(X+4-T)**2*(405-17*T-(73-5*T)*X)/(40*(9-T)**2*(5+T))-1
for T in np.linspace(2,2.4,41):
    X=np.linspace(-5,5,4001); v=F(X,T)
    assert (v>=-1-1e-9).all() and (v[X>=4-T]>=0).all() and (v[X>=T]>=1-1e-9).all()
rng=np.random.default_rng(0); cases=0
for _ in range(3000):
    n=int(rng.integers(4,19)); A=np.zeros((n,n)); lab=rng.integers(0,rng.integers(1,5),n)   # clusters with few links
    P=np.where(lab[:,None]==lab[None],rng.uniform(.4,1),rng.uniform(0,.15)); A=np.triu(rng.random((n,n))<P,1).astype(float); A+=A.T
    d=A.sum(0); dl=d.min()
    if dl<1: continue
    L=np.diag(d)-A; m,V=np.linalg.eigh(L); S=[]
    for v in rng.permutation(n):
        if not any(A[v,s] for s in S): S.append(v)
    T=[v for v in range(n) if v not in S]
    for k in range(1,n+1):
        e=max(m[k-1],0)
        if e>=1-1e-6: break
        q=V[T,:k]; Y=np.zeros((n,k)); Y[S]=A[np.ix_(S,T)]@q/(1-e); Y[T]=-q
        assert np.linalg.eigvalsh(Y.T@(L-(dl+1-e)*np.eye(n))@Y).min()>-1e-6*max(1,(Y**2).sum()); assert np.linalg.svd(Y)[1].min()>1e-7
        cases+=1
print("Theorem 1: construction checked in",cases,"cases")
cases=0
for _ in range(6000):   # Theorem 4: cliques with a few edges changed
    c=int(rng.integers(3,7)); m=int(rng.integers(2,5)); n=c*m; A=np.kron(np.eye(m),np.ones((c,c))-np.eye(c))
    for _ in range(rng.integers(0,5)):
        i,j=rng.integers(0,n,2)
        if i!=j: A[i,j]=A[j,i]=rng.random()<.4
    d=A.sum(0); D=d.max(); l,V=np.linalg.eigh(A); l=l[::-1]; V=V[:,::-1]; S1=[]; S2=[]
    for v in rng.permutation(n):
        if d[v]==D and not any(A[v,s] for s in S1): S1.append(v)
    for v in rng.permutation(n):
        if d[v]==D-1 and not any(A[v,s] for s in S1+S2): S2.append(v)
    T=[v for v in range(n) if v not in S1+S2]; L=np.diag(d)-A
    for k in range(1,n+1):
        u=min(l[k-1],D)
        if u<=D-1+1e-6: break
        q=V[T,:k]; Y=np.zeros((n,k)); Y[S1]=A[np.ix_(S1,T)]@q/(u-D+1); Y[T]=-q
        assert np.linalg.eigvalsh(Y.T@(L-(u+1)*np.eye(n))@Y).min()>-1e-7*max(1,(Y**2).sum()); assert np.linalg.svd(Y)[1].min()>1e-8
        cases+=1
print("Theorem 4: construction checked in",cases,"cases")
cases=low=0
for _ in range(4000):   # Lemma 7: dense clusters with random links between them, so that small eigenvalues >= 1 occur
    m=int(rng.integers(2,7)); z=rng.integers(5,12,m); lab=np.repeat(np.arange(m),z); n=len(lab)
    P=np.where(lab[:,None]==lab[None],rng.uniform(.7,1),rng.uniform(0,.35)*7/n*rng.uniform(.5,3)); A=np.triu(rng.random((n,n))<P,1).astype(float); A+=A.T
    d=A.sum(0); dl=d.min()
    if dl<6: continue
    l,V=np.linalg.eigh(np.diag(d)-A)
    for e in l[(l>=1)&(l<(dl+1)/2)]:
        lo=(V[:,l<=e+1e-9]**2).sum(1); hi=(V[:,l>=dl+1-e-1e-9]**2).sum(1); cases+=1; low+=e<1.6
        assert (lo<=hi+1e-7).all() if e>=1.6 else (2*lo<=hi+1/(d+1)+1e-7).all()
assert low>100 and cases-low>100
for _ in range(3000):   # Theorem 5
    n=int(rng.integers(4,40)); lab=rng.integers(0,rng.integers(1,5),n); p=rng.uniform(.1,.9)
    A=np.triu(rng.random((n,n))<np.where(lab[:,None]==lab,p,p*rng.random()),1).astype(float); A+=A.T; d=A.sum(0)
    l=np.linalg.eigvalsh(A)[::-1]; m=np.linalg.eigvalsh(np.diag(d)-A)[::-1]; g=l>1e-9
    assert (m[g]>=d.min()*(1-1/l[g])-1e-7).all()
print("Lemma 7 checked at all vertices in",cases,"cases,",low,"of them in part 2")
for n in range(2,N+1):
    p=subprocess.Popen([GENG,"-cq",str(n)],stdout=subprocess.PIPE); iu=[(i,j) for j in range(1,n) for i in range(j)]; tot=0; bad=[]
    while True:
        l=p.stdout.readlines(3_000_000)
        if not l: break
        B=np.frombuffer(b"".join(l),np.uint8).reshape(len(l),-1)[:,1:-1]-63
        bits=((B[:,:,None]>>np.arange(5,-1,-1))&1).reshape(len(l),-1)[:,:len(iu)].astype(float); A=np.zeros((len(l),n,n))
        for r,(i,j) in enumerate(iu): A[:,i,j]=A[:,j,i]=bits[:,r]
        d=A.sum(1); L=-A; L[:,range(n),range(n)]=d; m=np.linalg.eigvalsh(L); s=(m+m[:,::-1]).min(1)-d.min(1)-1
        tot+=len(l); bad+=[l[i].decode().strip() for i in np.where(s<-1e-8)[0]]
    print(n,"vertices:",tot,"connected graphs, exceptions:",bad,flush=True)
