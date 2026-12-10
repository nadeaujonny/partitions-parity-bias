# Brute force A^n_{V_{n,S}}(t,q) from the paper's definitions (arXiv 2612.10295, Sec. 1).
import itertools, sys
from collections import defaultdict
def brute(n,S):
    S=sorted(S); k=len(S); g={j+1:S[j] for j in range(k)}   # x U y  iff y<=k and x>=s_y
    U=lambda x,y: (y in g) and x>=g[y]
    A=defaultdict(int)
    for p in itertools.permutations(range(1,n+1)):
        des=[i+1 for i in range(n-1) if U(p[i],p[i+1])]
        inv=sum(1 for i in range(n) for j in range(i+1,n) if p[i]>p[j] and not U(p[i],p[j]))
        A[(len(des),sum(des)+inv)]+=1
    return A
def qint(m):  # [m]_q as coefficient list
    return [1]*m if m>0 else []
def pmul(a,b):
    if not a or not b: return []
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b):
    r=[0]*max(len(a),len(b))
    for i,x in enumerate(a): r[i]+=x
    for i,x in enumerate(b): r[i]+=x
    return r
def rec(n,S):
    S=set(S); A={0:[1]}  # j=1
    for j in range(2,n+1):
        e=j-len([s for s in S if 2<=s<=j])
        B={}
        for d in range(0,j-e+1):
            t1=pmul(qint(d+e),A.get(d,[]))
            t2=pmul([0]*(d+e-1)+[1],pmul(qint(j-d-e+1),A.get(d-1,[]))) if d>=1 else []
            v=padd(t1,t2)
            if any(v): B[d]=v
        A=B
    out={}
    for d,p in A.items():
        for i,c in enumerate(p):
            if c: out[(d,i)]=c
    return out
bad=0; cnt=0
for n in range(1,8):
    for r in range(0,n):
        for S in itertools.combinations(range(2,n+1),r):
            b=brute(n,S); c=rec(n,S); cnt+=1
            if dict(b)!=c: bad+=1; print('DIFF',n,S) if bad<5 else None
print('pairs (n,S) checked:',cnt,' mismatches:',bad)
