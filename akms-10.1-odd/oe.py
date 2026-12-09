from functools import lru_cache
def parts_ge2(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for k in range(min(n,maxp),1,-1):
        for r in parts_ge2(n-k,k): yield (k,)+r
def is_oe(l):  # odd unrestricted above, even distinct
    ev=[x for x in l if x%2==0]; od=[x for x in l if x%2]
    return len(set(ev))==len(ev) and (not ev or not od or min(od)>max(ev))
def is_eo(l):
    ev=[x for x in l if x%2==0]; od=[x for x in l if x%2]
    return len(set(od))==len(od) and (not ev or not od or min(ev)>max(od))
if __name__=='__main__':
  for n in range(9,62,2):
    L=list(parts_ge2(n))
    oe=sum(map(is_oe,L)); eo=sum(map(is_eo,L)); allodd=sum(all(x%2 for x in l) for l in L)
    print(n, oe, allodd, oe-allodd, eo, oe-allodd-eo)
