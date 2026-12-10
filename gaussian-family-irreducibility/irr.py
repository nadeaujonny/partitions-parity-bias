# Li? / arXiv 2612.15256 Conjecture: x(x^2+1)^m + p^k irreducible over Q for every prime p = 3 mod 4, m,k >= 1.
# Already proved there (Cor. family): gcd(m,k)=1; p^k > 2^m; gcd(m,k)=2 with m = 2 mod 4. We check EVERY remaining (p,k) for each m.
# Certificate: degree sets of factorizations mod small primes l (squarefree reductions only); if the intersection of
# subset-sum sets is {0, N}, the polynomial is irreducible over Q (monic). Otherwise factor over Z with FLINT.
import sys, time, math
from flint import fmpz_poly, nmod_poly
from math import gcd
def primes_upto(n):
    s=bytearray([1])*(n+1); s[0:2]=b'\x00\x00'
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
SMALL=primes_upto(400)[1:]   # odd small primes
def base_coeffs(m):
    # x(x^2+1)^m coefficients low->high
    c=[0]*(2*m+2)
    for j in range(m+1): c[2*j+1]=math.comb(m,j)
    return c
def certify(m,pk,maxl=40):
    N=2*m+1; c=base_coeffs(m); c[0]=pk
    poss=None; used=0
    for l in SMALL:
        if pk%l==0: continue
        P=nmod_poly([x%l for x in c],l)
        g=P.gcd(P.derivative())
        if g.degree()>0: continue
        fac=P.factor()[1]
        degs=[]; 
        for (q,e) in fac: degs+= [q.degree()]*e
        ss={0}
        for d in degs: ss|={s+d for s in ss}
        poss= ss if poss is None else poss&ss
        used+=1
        if poss=={0,N}: return True,used
        if used>=maxl: break
    # fallback: exact factorization over Z
    F=fmpz_poly(c); fl=F.factor()[1]
    return (len(fl)==1 and fl[0][1]==1), -1
M=int(sys.argv[1]); Mmax=int(sys.argv[2]); budget=float(sys.argv[3])
t0=time.time(); P=None
for m in range(M,Mmax+1):
    tm=time.time(); cases=0; cert=0; full=0; bad=[]
    kmax=int(m*math.log(2)/math.log(3))
    for k in range(2,kmax+1):
        g=gcd(m,k)
        if g==1 or (g==2 and m%4==2): continue
        pmax=int(2**(m/k))+1
        while pmax**k>2**m: pmax-=1
        for p in primes_upto(pmax):
            if p%4!=3 or p**k>2**m: continue
            cases+=1
            ok,how=certify(m,p**k)
            if how==-1: full+=1
            else: cert+=1
            if not ok: bad.append((p,k))
    print(f"m={m}: open cases={cases} (mod-l certificate {cert}, full Z-factorization {full}) reducible={bad}  [{time.time()-tm:.1f}s]",flush=True)
    if time.time()-t0>budget: print("budget reached after m =",m); break
