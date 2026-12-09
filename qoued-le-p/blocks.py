import sys
from cand import S, srt
def addblock(start):
    def f(mu,r):
        s=start(mu,r); return srt(tuple(x+1 if s<=i<s+r else x for i,x in enumerate(mu)))
    return f
C={
 'add1 [r,2r)': addblock(lambda mu,r:r),
 'add1 last r': addblock(lambda mu,r:len(mu)-r),
 'add1 [2r, 3r) or pad': None,
 'add r to mu_2r': lambda mu,r: srt(tuple(x+r if (r and i==2*r-1) else x for i,x in enumerate(mu))),
 'add r to mu_1': lambda mu,r: srt(tuple(x+r if i==0 else x for i,x in enumerate(mu))),
 'append 1^r': lambda mu,r: srt(mu+(1,)*r),
 'append r': lambda mu,r: srt(mu+((r,) if r else ())),
 'append (r) to head as part of size 2? ': lambda mu,r: srt(mu+(2,)*(r//2)+(1,)*(r%2)),
}
def pad(mu,r):
    m=list(mu)+[0]*r
    for i in range(2*r,3*r): m[i]+=1
    return srt(tuple(x for x in m if x))
C['add1 [2r, 3r) or pad']=pad
M=int(sys.argv[1])
for name,f in C.items():
    bad=None
    for m in range(1,M+1):
        seen={}
        for mu,r in S(m):
            nu=f(mu,r); assert sum(nu)==m
            if nu in seen: bad=(m,seen[nu],(mu,r),nu); break
            seen[nu]=(mu,r)
        if bad: break
    print(name,'first collision:',bad)
