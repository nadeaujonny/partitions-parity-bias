from odd_model import partitions, tau
from collections import defaultdict
import sys
for m in map(int,sys.argv[1:]):
    P=defaultdict(int);N1=defaultdict(int);N2=defaultdict(int)
    for j in range(m+1):
        for mu in partitions(m-j):
            l,t=len(mu),tau(mu); h=l-t
            if t<l and l>=2*j+2 and h<=2*j+1 and t<=2*j+1: P[(l,j)]+=1
            if t<l and h>=2*j+2 and t>=2*j+2: N1[(l,j)]+=1
            if t==l and l==2*j+1: N2[(l,j)]+=1
    print('n=',2*m+1)
    for l in range(1,16):
        row=[(k[1],'P',v) for k,v in P.items() if k[0]==l]+[(k[1],'N1',v) for k,v in N1.items() if k[0]==l]+[(k[1],'N2',v) for k,v in N2.items() if k[0]==l]
        if row: print('  l=',l,sorted(row))
