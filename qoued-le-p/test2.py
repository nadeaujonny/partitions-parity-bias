import sys
from cand import S, srt, parts
F={
 'add1_odd_pos': lambda mu,r: srt(tuple(x+1 if (i<2*r and i%2==0) else x for i,x in enumerate(mu))),
 'add1_even_pos': lambda mu,r: srt(tuple(x+1 if (i<2*r and i%2==1) else x for i,x in enumerate(mu))),
 'x-y+1,y,y': lambda mu,r: srt(tuple(z for i in range(r) for z in (mu[2*i]-mu[2*i+1]+1,mu[2*i+1],mu[2*i+1]))+mu[2*r:]),
 'insert r': lambda mu,r: srt(mu+(r,)),
 'append 1^r': lambda mu,r: srt(mu+(1,)*r),
 'add1 first r': lambda mu,r: srt(tuple(x+1 if i<r else x for i,x in enumerate(mu))),
}
for name,f in F.items():
    res=[]
    for m in range(1,int(sys.argv[1])+1):
        seen={}; bad=None
        for mu,r in S(m):
            if r==0: continue
            nu=f(mu,r)
            if nu in seen: bad=(seen[nu],(mu,r),nu); break
            seen[nu]=(mu,r)
        if bad: res.append((m,bad)); break
        strict_hit=sum(1 for nu in seen if len(set(nu))==len(nu))
        free=sum(1 for nu in parts(m) if nu not in seen)
        nstrict=sum(1 for mu,r in S(m) if r==0)
        res.append((m,strict_hit,free-nstrict))
    print(name, res[-3:] if not isinstance(res[-1][1],tuple) else res[-1])
