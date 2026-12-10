# find a primitive polynomial of degree n over F3 (monic, coeffs low->high); x has order 3^n-1 => primitive (and irreducible)
import sys, random
from sympy import factorint
def mulmod(a,b,f,n):
    r=[0]*(2*n-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                if y: r[i+j]=(r[i+j]+x*y)%3
    for k in range(2*n-2,n-1,-1):
        c=r[k]
        if c:
            r[k]=0
            for i in range(n): r[k-n+i]=(r[k-n+i]-c*f[i])%3
    return r[:n]
def powx(e,f,n):
    res=[1]+[0]*(n-1); b=[0,1]+[0]*(n-2) if n>1 else [0]
    while e:
        if e&1: res=mulmod(res,b,f,n)
        b=mulmod(b,b,f,n); e>>=1
    return res
def primitive(f,n):
    q=3**n-1; one=[1]+[0]*(n-1)
    if powx(q,f,n)!=one: return False
    return all(powx(q//r,f,n)!=one for r in factorint(q))
for n in range(3,20,2):
    rnd=random.Random(n)
    for f0 in ([1,2]+[0]*(n-2),[2,1]+[0]*(n-2)):   # try x^n+2x+1, x^n+x+2 first
        if primitive(f0,n): f=f0; break
    else:
        while True:
            f=[rnd.randrange(3) for _ in range(n)]
            if f[0] and primitive(f,n): break
    print(n,' '.join(map(str,f)))
