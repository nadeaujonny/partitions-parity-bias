"""Exact checks for the hand proof with delta >= 11 (N=delta+1, H=1-1/delta, rho=(delta-2)/(delta(delta-1)))."""
from fractions import Fraction as F
def T(H,N,p,m):
    if p==0: return F(0)
    c=1+F(1,N-p); return H*c/(N-m*c)
def check(d,full=True):
    N=d+1;H=1-F(1,d);rho=F(d-2,d*(d-1));s=lambda i:i*(N-i);bad=[]
    # window lemma: N cuts, smallest m>=3
    worst=F(0)
    for m in range(3,2*N+1):
        if 3*m<=N: v=max(F(1,m)+T(H,N,p,m)+T(H,N,d-p,m) for p in range(N))
        else:
            pre=[F(0)]
            for i in range(1,N): pre.append(pre[-1]+F(1,max(m,s(i)-m)))
            v=max(F(1,m)+pre[p]+pre[d-p] for p in range(N))
        worst=max(worst,v)
    worst=max(worst,F(1,2))
    if worst>rho*N: bad.append(('window',float(worst)))
    if H*(1+F(2,N))/(N-4)+F(1,3*N)>rho*F(N+2,2)-F(1,4): bad.append('prefix2')
    if F(1,2)+H/N**2+2*H*F(N+2,N*N*(N-2))+F(1,3*N)>rho*F(N+2,2): bad.append('prefix1')
    for L in (d+1,d+2):
        if F(1,2)+2*H/(2*d+2-L-4)>rho*L: bad.append(('22',L))
        if F(3,4)+2*H/(2*d+2-L-3)>rho*L: bad.append(('12',L))
    if 1-F(2,d)+(2-F(2,d))/(d-2)>rho*(d+2): bad.append('11')
    return bad,float(worst),float(rho*N)
if __name__=="__main__":
    print({d:check(d) for d in range(7,20)})
    print('delta 11..150 all fine:',all(not check(d)[0] for d in range(11,151)))
