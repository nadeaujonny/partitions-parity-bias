import sys
from conj import Sp
from cand import srt
def add_to_value(val_fn, amt_fn):
    def f(rho,r):
        v=val_fn(rho,r); l=list(rho); i=l.index(v); l[i]+=amt_fn(rho,r); return srt(tuple(l))
    return f
F={
 'add r to max': add_to_value(lambda rho,r: rho[0], lambda rho,r:r),
 'add r to part 2r or 2r+1': add_to_value(lambda rho,r: 2*r if rho[0]==2*r else 2*r+1, lambda rho,r:r),
 'add r to min': add_to_value(lambda rho,r: rho[-1], lambda rho,r:r),
 'add1 first r': lambda rho,r: srt(tuple(x+1 if i<r else x for i,x in enumerate(rho))),
 'add1 to r largest distinct values': None,
 'insert r': lambda rho,r: srt(rho+(r,)),
}
def distinct_top(rho,r):
    vals=sorted(set(rho),reverse=True)
    l=list(rho)
    k=0
    for v in vals[:r]:
        i=l.index(v); l[i]+=1; k+=1
    if k<r: l[0]+=r-k
    return srt(tuple(l))
F['add1 to r largest distinct values']=distinct_top
M=int(sys.argv[1])
cache={m:[x for x in Sp(m) if x[1]>=1] for m in range(1,M+1)}
for name,f in F.items():
    bad=None
    for m in range(1,M+1):
        seen={}
        for rho,r in cache[m]:
            nu=f(rho,r)
            assert sum(nu)==m
            if nu in seen: bad=(m,seen[nu],(rho,r),nu); break
            seen[nu]=(rho,r)
        if bad: break
    print(name, bad)
