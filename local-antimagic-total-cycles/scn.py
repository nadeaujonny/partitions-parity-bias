from sweep2 import run
import sys
out=open('sCn.txt','a')
ns=[3,4,5,7,8,9,11,12,13,15,16]
for s in range(2,7):
    for n in ns:
        if s*n>80: continue
        run([(n,)]*s,out)
