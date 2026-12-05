# Convention (A) ratios of AKMS Prop 10.5 vs. the asymptotic formulas of Theorem 1.5
from c103 import sep
import math
N=10001
A,B=sep(N,True,False,True,1); ouA=B                      # p^{ou,(A)}_{ed}: needs an even part
A,B=sep(N,False,True,False,1); edA=B                     # p^{ed,(A)}_{ou}: needs an odd part
A,B=sep(N,False,False,True,2); qeuA=B                    # q^{eu,(A)}_{od}: needs an odd part
A,B=sep(N,True,True,False,2); qod=[A[i]+B[i] for i in range(N+1)]   # q^{od}_{eu}: lower block may be empty
s2,c=math.sqrt(2),3**0.75
for n in (400,401,2000,2001,10000,10001):
    r1=edA[n]/ouA[n]; p1=s2*c/math.pi*n**0.75
    r2=qod[n]/qeuA[n]; p2=(c/(2*s2*math.pi)*n**0.75) if n%2 else (3**1.25/(4*s2*math.pi**2)*n**1.25)
    print(n,' ratio1 %.2f pred %.2f (%.3f)'%(r1,p1,r1/p1),'  ratio2 %.2f pred %.2f (%.3f)'%(r2,p2,r2/p2))
