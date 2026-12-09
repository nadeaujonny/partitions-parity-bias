from odd_model import partitions, tau
from collections import defaultdict
for m in range(8,26):
    D=defaultdict(int)
    for j in range(m+1):
        for mu in partitions(m-j):
            l,t=len(mu),tau(mu); h=l-t
            if t<l and l>=2*j+2 and h<=2*j+1 and t<=2*j+1: D[l]+=1
            if t<l and h>=2*j+2 and t>=2*j+2: D[l]-=1
            if t==l and l==2*j+1: D[l]-=1
    print(2*m+1, sum(D.values()), {l:D[l] for l in sorted(D) if D[l]})
