import sys
from functools import lru_cache
def parts(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for k in range(min(n,maxp),0,-1):
        for rest in parts(n-k,k): yield (k,)+rest
def S(m):
    out=[]
    for r in range(0,m+1):
        for mu in parts(m-r):
            if len(mu)<2*r: continue
            tail=mu[2*r:]
            if all(tail[i]>tail[i+1] for i in range(len(tail)-1)): out.append((mu,r))
    return out
def srt(x): return tuple(sorted(x,reverse=True))
C={
 'insert_r': lambda mu,r: srt(mu+((r,) if r else ())),
 'add1_first_r': lambda mu,r: srt(tuple(x+1 if i<r else x for i,x in enumerate(mu))),
 'add_r_first': lambda mu,r: srt((mu[0]+r,)+mu[1:]) if mu else (r,),
 'add1_even_pos': lambda mu,r: srt(tuple(x+1 if (i<2*r and i%2==1) else x for i,x in enumerate(mu))),
 'add1_odd_pos': lambda mu,r: srt(tuple(x+1 if (i<2*r and i%2==0) else x for i,x in enumerate(mu))),
}
if __name__=="__main__":
  for name,f in C.items():
     bad=None
     for m in range(1,int(sys.argv[1])+1):
         seen={}
         for mu,r in S(m):
             nu=f(mu,r); assert sum(nu)==m
             if nu in seen: bad=(m,seen[nu],(mu,r),nu); break
             seen[nu]=(mu,r)
         if bad: break
     print(name, 'first collision:', bad)
