# Injection Phi: S(m) -> T(m), halved model of Q^ou_ed(2m) -> Q^eu_od(2m)  (Convention BW, no parts equal to 1)
import sys
def partitions(n, mx=None):
    if mx is None or mx>n: mx=n
    if n==0: yield (); return
    for k in range(mx,0,-1):
        for p in partitions(n-k,k): yield (k,)+p
def T_len(mu):          # length of the maximal strictly decreasing suffix
    l=len(mu); t=1 if l else 0
    while t<l and mu[l-t-1]>mu[l-t]: t+=1
    return t
def in_S(mu,r):
    l=len(mu)
    if l<2*r: return False
    return all(mu[i]>mu[i+1] for i in range(2*r,l-1))
def in_T(ka,t):
    l=len(ka)
    if l<2*t: return False
    if t==0: return True
    if not all(ka[i]>ka[i+1] for i in range(l-2*t,l-1)): return False
    return l==2*t or ka[l-2*t-1]>ka[l-2*t]
def phi(mu,r):
    l=len(mu); T=T_len(mu)
    if T==l: return (mu,r),'a'                      # mu strictly decreasing
    if l-T>=2:
        if l%2==0 and T%2==0 and 2*r==l:           # (b4)
            d=mu[0]-mu[1]
            return ((mu[1],)+mu[1:]+(1,)*(d+r),0),'b4'
        y=(l-T+1)//2                                # (b1)
        return ((mu[0]+y,)+mu[1:], r-y),'b1'
    if r<=l//2-1: return (mu,r),'b2'               # l-T==1
    return (mu+(1,)*r,0),'b3'
def S_set(m):
    return [(mu,r) for r in range(0,m+1) for mu in partitions(m-r) if in_S(mu,r)]
def T_set(m):
    return [(ka,t) for t in range(0,m+1) for ka in partitions(m-t) if in_T(ka,t)]
if __name__=='__main__':
    M=int(sys.argv[1])
    for m in range(0,M+1):
        S=S_set(m); Tt=set(T_set(m)); img={}; cases={}
        for (mu,r) in S:
            (ka,t),c=phi(mu,r); cases[c]=cases.get(c,0)+1
            assert sum(ka)+t==m, (mu,r,ka,t)
            assert tuple(sorted(ka,reverse=True))==ka and (not ka or ka[-1]>=1), (mu,r,ka)
            assert (ka,t) in Tt, ('not in T',mu,r,ka,t,c)
            assert (ka,t) not in img, ('collision',mu,r,img[(ka,t)],ka,t)
            img[(ka,t)]=(mu,r)
        miss=((1,)*m,0) not in img
        print(m,len(S),len(Tt),len(Tt)-len(S),cases,'(1^m) missed' if miss else '(1^m) HIT')
