"""Relaxation time 1/(1-lambda_2) of barbells: expansion, comparison with eigenvalues, best barbell for n<=300."""
import numpy as np, sympy as sp
from scipy.optimize import brentq
def tau(a,b,N):
    # frequency equation; phi in (0,pi), theta=1-cos(phi); f_j=cos(phi j+psi) on the path 0..N+1
    l=N+1
    def F(p):
        t=1-np.cos(p);Q=lambda x:x+(x-1)**2/(1-t*(x-1))-1
        return p*l+np.arctan(Q(a)*np.tan(p/2))+np.arctan(Q(b)*np.tan(p/2))-np.pi
    hi=min(np.pi/l,np.arccos(1-min(1.99,.999999/max(a-1,b-1,.51))))
    return 1/(1-np.cos(brentq(F,1e-9,hi,xtol=1e-15,rtol=1e-14)))
def direct(x,y,N):
    v=x+y+N;M=np.zeros((v,v));M[:x,:x]=1;M[x:x+y,x:x+y]=1;p=[0]+list(range(x+y,v))+[x]
    for i in range(len(p)-1):M[p[i],p[i+1]]=M[p[i+1],p[i]]=1
    np.fill_diagonal(M,0);d=M.sum(1);w=np.sort(np.linalg.eigvalsh(M/np.sqrt(np.outer(d,d))));return 1/(1-w[-2])
if __name__=="__main__":
    print('largest relative difference to eigenvalue computation:',max(abs(tau(*t)/direct(*t)-1) for t in [(3,3,1),(4,6,3),(7,7,8),(20,21,22),(5,5,0),(9,4,30)]))
    n,z,D=sp.symbols('n z D');l=n/3+z+1;s=sp.Rational(2,3)*n-z
    print('main part:',sp.collect(sp.expand(l*(s**2-2*s)/8+l**2/6-sp.Rational(3,8)*l*D**2),n))
    import mpmath as mp
    mp.mp.dps=60
    def tm(a,b,N):
        F=lambda p:p*(N+1)+sum(mp.atan((x+mp.mpf(x-1)**2/(1-(1-mp.cos(p))*(x-1))-1)*mp.tan(p/2)) for x in (a,b))-mp.pi
        return 1/(1-mp.cos(mp.findroot(F,mp.acos(1-1/mp.mpf(tau(a,b,N))))))
    for v in (3000,30001,300002):
        k=-(-v//3);r=[]
        for a,b in ((k,k),(k-1,k-1),(k+1,k+1),(k,k-1),(k+1,k)):
            N=v-a-b;zz=mp.mpf(3*N-v)/3;r.append(float((tm(a,b,N)-mp.mpf(v)**3/54-mp.mpf(v)**2/54)/v+zz*zz/8+5*zz/36+mp.mpf((a-b)**2)/8))
        print(v,'constant c in the n-term for five barbells (38/135 = %.6f):'%(38/135),np.round(r,6))
    bad=[]
    for v in range(6,301):
        L=sorted(((tau(a,b,v-a-b),a,b) for a in range(3,v) for b in range(3,a+1) if v-a-b>=0 and a<=v/2+3),reverse=True)
        c=[(direct(1,1,v-2),1,1)]+[(direct(a,1,v-a-1),a,1) for a in range(3,v-1)] if v<40 else []
        L=sorted(L+c,reverse=True)
        k=-(-v//3)
        if L[0][1:]!=(k,k): bad.append((v,L[:2]))
    print('6<=n<=300, best barbell differs from a=b=ceil(n/3):',bad)
