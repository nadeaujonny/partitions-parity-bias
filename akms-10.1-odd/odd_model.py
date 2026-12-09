from collections import defaultdict
def partitions(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for k in range(min(n,maxp),0,-1):
        for r in partitions(n-k,k): yield (k,)+r
def tau(mu):
    l=len(mu); j=1 if l else 0
    while j<l and mu[l-j-1]>mu[l-j]: j+=1
    return j
def Sp(m):  # Q^oe,(A)(2m+1)
    return [(mu,r) for r in range(m+1) for mu in partitions(m-r) if len(mu)>=2*r+2 and len(mu)-2*r-1<=tau(mu)]
def Tp(m):
    return [(k,t) for t in range(m+1) for k in partitions(m-t) if len(k)>=2*t+1 and min(2*t+2,len(k))<=tau(k)]
if __name__=='__main__':
    for m in range(4,23):
        S,T=Sp(m),Tp(m)
        P=defaultdict(int);N1=defaultdict(int);N2=defaultdict(int)
        for j in range(m+1):
            for mu in partitions(m-j):
                l,t=len(mu),tau(mu)
                if t<l and l>=2*j+2 and l-2*j-1<=t<=2*j+1: P[j]+=1
                if t<l and 2*j+2<=t<=l-2*j-2: N1[j]+=1
                if t==l and l==2*j+1: N2[j]+=1
        assert len(S)-len(T)==sum(P.values())-sum(N1.values())-sum(N2.values())
        print(2*m+1,len(S),len(T),len(S)-len(T),' P',dict(P),' N1',dict(N1),' N2',dict(N2))
