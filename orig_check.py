# Independent check in the ORIGINAL language (no halving in the enumeration): even n.
import sys
from phi import phi, partitions
def is_Qou_ed(p):   # odd parts (>=3, unrestricted) all above even parts (distinct, >=2); pure allowed (Convention BW); no part 1
    if not p or min(p)<2: return False
    odd=[x for x in p if x%2]; ev=[x for x in p if x%2==0]
    if len(set(ev))!=len(ev): return False
    return (not odd) or (not ev) or min(odd)>max(ev)
def is_Qeu_od(p):   # even parts (unrestricted) all above odd parts (distinct, >=3)
    if not p or min(p)<2: return False
    odd=[x for x in p if x%2]; ev=[x for x in p if x%2==0]
    if len(set(odd))!=len(odd): return False
    return (not odd) or (not ev) or min(ev)>max(odd)
def to_pair(p):     # Q^ou_ed -> (mu, r)
    odd=sorted([x for x in p if x%2],reverse=True); ev=sorted([x for x in p if x%2==0],reverse=True)
    return tuple([x//2 for x in odd]+[x//2 for x in ev]), len(odd)//2
def from_pair(ka,t):  # (kappa,t) -> partition with even parts above distinct odd parts
    l=len(ka); return tuple([2*x for x in ka[:l-2*t]]+[2*x+1 for x in ka[l-2*t:]])
if __name__!="__main__": N=0
else: N=int(sys.argv[1])
for n in range(2,N+1,2):
    src=[p for p in partitions(n) if is_Qou_ed(p)]; tgt=set(p for p in partitions(n) if is_Qeu_od(p))
    seen=set()
    for p in src:
        mu,r=to_pair(p); (ka,t),c=phi(mu,r); q=from_pair(ka,t)
        assert sum(q)==n and q in tgt and q not in seen, (p,q,c)
        seen.add(q)
    print(n,len(src),len(tgt),'all-2s missed:',(2,)*(n//2) not in seen)
