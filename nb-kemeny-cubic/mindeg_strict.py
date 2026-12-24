"""The window lemma for 5 <= delta <= 10 with rho replaced by (1-1/500) rho: long segments have a definite saving (used for the O(n^2) error term)."""
from mindeg_proof import prove,F,Stat
import sys,time
P={5:(8,2),6:(7,0),7:(8,0),8:(9,0),9:(10,0),10:(11,1)}
for d in map(int,sys.argv[1:] or P):
    r,t=P[d];rho=F(d-2,d*(d-1));c=[min(F(1),F(i+1,t+1),F(r-i,t+1)) for i in range(r)];T=time.time()
    print(d,prove(d,r+1,c,rho*sum(c)*F(499,500)),round(time.time()-T),'s',flush=True)
