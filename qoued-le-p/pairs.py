import sys
from cand import S, srt
def mk(pairf):
    def f(mu,r):
        out=list(mu[2*r:])
        for i in range(r):
            out+=list(pairf(mu[2*i],mu[2*i+1]))
        return srt(tuple(x for x in out if x>0))
    return f
C={
 'x-y+1,y,y': mk(lambda x,y:(x-y+1,y,y)),
 'x+1,y (r=0 id)': mk(lambda x,y:(x+1,y)),
 'y,y,1+(x-y)split?': mk(lambda x,y:(y,y)+((x-y,1) if x>y else (1,))),
 'x,y,1': mk(lambda x,y:(x,y,1)),
}
M=int(sys.argv[1])
for name,f in C.items():
    bad=None
    for m in range(1,M+1):
        seen={}
        for mu,r in S(m):
            nu=f(mu,r); assert sum(nu)==m,(name,mu,r,nu)
            if nu in seen: bad=(m,seen[nu],(mu,r),nu); break
            seen[nu]=(mu,r)
        if bad: break
    print(name,'first collision:',bad)
