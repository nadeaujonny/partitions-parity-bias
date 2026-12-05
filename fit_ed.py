from c103 import sep
import math, numpy as np
N=40000
A,B=sep(N,False,True,False,1); edA=B
X=lambda n: math.exp(math.pi*math.sqrt(n/3))
ns=[10000,15000,20000,25000,30000,35000,40000]
for k in (2,3,4):
    M=np.array([[n**(-j/4) for j in range(k)] for n in ns]); y=np.array([edA[n]*4*math.sqrt(2)*math.sqrt(n)/X(n) for n in ns])
    print('k=%d fit coeffs'%k, np.linalg.lstsq(M,y,rcond=None)[0])
print('raw at 40000:', edA[40000]*4*math.sqrt(2)*math.sqrt(40000)/X(40000))
