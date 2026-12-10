# Independent check: GF(3^n) as F3[x]/(f) with tuple elements, direct exponentiation, N(b) for a=1.
import sys
from collections import Counter
def run(n,f,k):
    q=3**n
    def mul(a,b):
        r=[0]*(2*n-1)
        for i in range(n):
            if a[i]:
                for j in range(n):
                    if b[j]: r[i+j]=(r[i+j]+a[i]*b[j])%3
        for t in range(2*n-2,n-1,-1):
            c=r[t]
            if c:
                r[t]=0
                for i in range(n): r[t-n+i]=(r[t-n+i]-c*f[i])%3
        return tuple(r[:n])
    def pw(a,e):
        res=tuple([1]+[0]*(n-1))
        while e:
            if e&1: res=mul(res,a)
            a=mul(a,a); e>>=1
        return res
    d=(q-1)//2+3**k+1
    els=[tuple((v//3**i)%3 for i in range(n)) for v in range(q)]
    one=tuple([1]+[0]*(n-1))
    C=Counter()
    for x in els:
        x1=tuple(((x[0]+1)%3,)+x[1:])
        a=pw(x1,d); b=pw(x,d)
        C[tuple((a[i]-b[i])%3 for i in range(n))]+=1
    spec=Counter(C.get(b,0) for b in els)
    return d,max(spec),dict(sorted(spec.items()))
prims={int(l.split()[0]):list(map(int,l.split()[1:])) for l in open('prim.txt')}
for n in (3,5):
    for k in range(n):
        print(n,k,run(n,prims[n],k))
# n=7 with a different (non-primitive-dependent) modulus: any irreducible works for brute force; reuse prim
for k in (1,2,4):
    print(7,k,run(7,prims[7],k))
