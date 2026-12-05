from c103 import sep, qfun
import math
N=40000
A,B=sep(N,True,False,True,1); ou_ed=[A[i]+B[i] for i in range(N+1)]
Q=qfun(N); ouA=[ou_ed[n]-Q[n] for n in range(N+1)]
A,B=sep(N,False,False,True,2); qeuA=B
X=lambda n: math.exp(math.pi*math.sqrt(n/3))
def fit(f, ns):   # least squares a + b n^-1/2 + c n^-1
    import numpy as np
    M=np.array([[1,n**-0.5,1/n] for n in ns]); y=np.array([f(n) for n in ns])
    return np.linalg.lstsq(M,y,rcond=None)[0][0]
ns=[10000,15000,20000,25000,30000,35000,40000]
print('p^{ou,A}_ed : fit %.5f  predicted pi/(8*3^.75)=%.5f'%(fit(lambda n: ouA[n]*n**1.25/X(n),ns), math.pi/(8*3**0.75)))
print('q^{eu,A}_od odd : fit %.5f  predicted pi/6=%.5f'%(fit(lambda n: qeuA[n-1]*(n-1)**1.5/X(n-1),ns), math.pi/6))
print('q^{eu,A}_od even: fit %.5f  predicted pi^2/(3 sqrt3)=%.5f'%(fit(lambda n: qeuA[n]*n**2/X(n),ns), math.pi**2/(3*math.sqrt(3))))
