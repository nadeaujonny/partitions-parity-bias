from cand import parts
from collections import Counter
def w(mu):
    c=Counter(mu); rep=[v for v in c if c[v]>=2]; return min(rep) if rep else None
def valid(mu,r):
    if r==0: return len(set(mu))==len(mu)
    if len(mu)<2*r: return False
    ww=w(mu); return ww is None or mu[2*r-1]<=ww
def V(nu):
    out=[]
    for r in sorted(set(nu)):
        mu=list(nu); mu.remove(r); mu=tuple(mu)
        if valid(mu,r): out.append(r)
    return out
if __name__=='__main__':
  for m in (10,14,18,22):
    dist=Counter(); strict_with=0
    for nu in parts(m):
        v=V(nu); dist[len(v)]+=1
        if len(set(nu))==len(nu) and v: strict_with+=1
    print(m, sorted(dist.items()), 'strict nu with V nonempty:',strict_with)
  for nu in parts(10):
    v=V(nu)
    if len(v)>=2: print(nu,v)
