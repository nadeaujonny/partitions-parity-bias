# (a) check Q^{eu,(A)}_od(q) = (2 - sigma(-q) + (-q;-q)_inf)/(2(1+q)(q^2;q^2)) - 1/(q^2;q^2)   [BCN's F^eu_od formula]
# (b) real-axis expansions H_odd ~ 2z, H_even ~ 8z^2, H := (q^2;q^2) Q^{eu,(A)}_od
from c103 import sep
import mpmath as mp
N=120
A,B=sep(N,False,False,True,2); qeuA=B
def mul(a,b):
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j]+=x*b[j]
    return c
def inv(a):
    b=[0]*(N+1); b[0]=1/a[0] if a[0]!=1 else 1
    for n in range(1,N+1): b[n]=-sum(a[k]*b[n-k] for k in range(1,n+1))/a[0]
    return b
one=[1]+[0]*N
# sigma(q)=sum q^{T_n}/(-q;q)_n
sig=[0]*(N+1); den=one[:]; n=0
while n*(n+1)//2<=N:
    if n>0:
        f=[0]*(N+1); f[0]=1; f[n]=1; den=mul(den,f)
    t=[0]*(N+1); t[n*(n+1)//2]=1
    s=mul(t,inv(den)); sig=[sig[i]+s[i] for i in range(N+1)]
    n+=1
sigm=[sig[i]*(-1)**i for i in range(N+1)]            # sigma(-q)
mqq=one[:]                                          # (-q;-q)_inf = prod (1-(-q)^k)
for k in range(1,N+1):
    f=[0]*(N+1); f[0]=1; f[k]=-((-1)**k); mqq=mul(mqq,f)
q2=one[:]
for k in range(2,N+1,2):
    f=[0]*(N+1); f[0]=1; f[k]=-1; q2=mul(q2,f)
num=[2*one[i]-sigm[i]+mqq[i] for i in range(N+1)]
onepq=one[:]; onepq[1]=1
QA=mul(num,inv(mul([2*x for x in onepq],q2)))
QA=[QA[i]-inv(q2)[i] for i in range(N+1)]
print('sigma formula for Q^{eu,A}_od ok n<=120:', all(abs(QA[i]-qeuA[i])<1e-6 for i in range(N+1)))
mp.mp.dps=30
def Hy(z,y):
    q=mp.e**(-z); s=mp.mpf(0); prod_q2=mp.mpf(1); prod_odd=mp.mpf(1); r=1
    while True:
        prod_q2*= (1-q**(2*r))
        term=y*q**(2*r+1)*prod_q2*prod_odd
        s+=term
        if abs(q**(2*r+1))<mp.mpf(10)**-25 or (r>50 and abs(term)<mp.mpf(10)**-28): break
        prod_odd*=(1+y*q**(2*r+1)); r+=1
    return s
for z in ['0.01','0.001','0.0001']:
    z=mp.mpf(z); Hp=Hy(z,1); Hm=Hy(z,-1)
    print('z=',z,' H_odd/z=',mp.nstr((Hp-Hm)/2/z,10),'  H_even/z^2=',mp.nstr((Hp+Hm)/2/z**2,10))

A,B=sep(N,False,False,True,1); peu_od=[A[i]+B[i] for i in range(N+1)]   # p^eu_od BW (unitary)
F=mul([one[i]-sigm[i]/2+mqq[i]/2 for i in range(N+1)],inv(q2))
print('BCN F^eu_od formula vs p^eu_od:', [ (round(F[i],6),peu_od[i]) for i in range(12)])
A,B=sep(N,False,False,True,2); qBW=[A[i]+B[i] for i in range(N+1)]
print('p^eu_od(n) = qBW(n)+qBW(n-1)?', all(peu_od[n]==qBW[n]+(qBW[n-1] if n else 0) for n in range(N+1)))
print('qBW - qA == partitions into even parts?', [qBW[n]-qeuA[n] for n in range(12)])
