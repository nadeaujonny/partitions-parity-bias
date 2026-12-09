# Du-Singh arXiv:2611.40580, Sec 6: for k>=2, compare M_e(k,n), M_o(k,n), P_e(k,n), P_o(k,n).
# M: parity of #{1<=j<=largest part : m_j < k};  P: parity of #{parts != k}.
import sys
from collections import defaultdict
def parts(n,maxp=None):
    if maxp is None: maxp=n
    if n==0: yield (); return
    for a in range(min(n,maxp),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def stats(n,k):
    Me=Mo=Pe=Po=0
    for la in parts(n):
        if not la: Me+=1; Pe+=1; continue
        L=la[0]; m=defaultdict(int)
        for x in la: m[x]+=1
        M=sum(1 for j in range(1,L+1) if m[j]<k)
        P=sum(1 for x in la if x!=k)
        if M%2==0: Me+=1
        else: Mo+=1
        if P%2==0: Pe+=1
        else: Po+=1
    return Me,Mo,Pe,Po
k=int(sys.argv[1])
for n in range(1,int(sys.argv[2])+1):
    Me,Mo,Pe,Po=stats(n,k)
    d={'Me':Me,'Mo':Mo,'Pe':Pe,'Po':Po}
    order=' > '.join(sorted(d,key=lambda x:-d[x]))
    print(n,d,order)
