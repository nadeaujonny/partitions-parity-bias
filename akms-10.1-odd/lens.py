import sys
from akms import phi, allodd
from oe import parts_ge2, is_oe, is_eo
from collections import Counter
N=int(sys.argv[1]); Ls=set(map(int,sys.argv[2:]))
for n in range(9,N+1,2):
    L=[l for l in parts_ge2(n) if len(l) in Ls or len(l)==min(Ls)-1]
    img=set(phi(l)[0] for l in L if is_eo(l))
    bad=Counter(len(l) for l in L if is_eo(l) and allodd(phi(l)[0]))
    sp=Counter((sum(x%2 for x in m),sum(x%2==0 for x in m)) for m in L if len(m) in Ls and is_oe(m) and not allodd(m) and m not in img)
    print(n,'bad',dict(bad),'spare',dict(sorted(sp.items())))
