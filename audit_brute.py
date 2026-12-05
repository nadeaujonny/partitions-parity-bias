# Independent audit: count everything straight from definitions (no DP reused).
def parts(n, mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for a in range(min(n,mx),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def fam(la):
    o=[x for x in la if x%2]; e=[x for x in la if x%2==0]
    odd_above = (not o) or (not e) or min(o)>max(e)
    even_above= (not o) or (not e) or min(e)>max(o)
    od=len(set(o))==len(o); ed=len(set(e))==len(e)
    return dict(od_eu=odd_above and od, ou_ed=odd_above and ed, ou_eu=odd_above, ed_ou=even_above and ed, oddp=not e)
N=36
C={k:[0]*(N+1) for k in ['od_eu','ou_ed','ou_eu','ed_ou','oddp','p']}
for n in range(N+1):
    for la in parts(n):
        C['p'][n]+=1
        for k,v in fam(la).items(): C[k][n]+=v
# BCN printed series (Section 4), n=0..18
bcn={'od_eu':[1,1,1,1,3,2,4,3,7,6,10,8,16,13,22,18,34,27,46],
     'ou_ed':[1,1,2,2,3,4,6,6,9,10,14,16,21,23,31,34,44,49,62],
     'ou_eu':[1,1,2,2,4,4,7,7,12,12,19,19,30,30,45,45,67,67,97],
     'ed_ou':[1,1,2,3,4,5,8,10,13,16,22,26,34,41,52,62,78,91,113]}
for k,v in bcn.items(): print(k,'matches BCN series n<=18:', C[k][:19]==v)
p=C['p']; q=C['oddp']; P=lambda j: p[j] if j>=0 else 0; Q=lambda j: q[j] if j>=0 else 0
T=lambda k:k*(k+1)//2
L51=all(C['od_eu'][n]==sum(P((n-k*k)//2) for k in range(n+1) if k*k<=n and (n-k*k)%2==0) for n in range(N+1))
L52=all(q[n]==sum(P((n-T(k))//2) for k in range(n+1) if T(k)<=n and (n-T(k))%2==0) for n in range(N+1))
L61=all(C['ou_eu'][n]==sum(p[s] for s in range(n//2+1)) for n in range(N+1))
mid=[sum(Q(n-j*(j+1)) for j in range(n+1)) for n in range(N+1)]
L42=all(mid[n]<=C['ed_ou'][n] for n in range(N+1))
print('Lemma 5.1:',L51,' Lemma 5.2 (Gauss):',L52,' Lemma 6.1:',L61,' Lemma 4.2:',L42)
print('Thm1.3 p^od_eu<=q fails:',[n for n in range(1,N+1) if C['od_eu'][n]>q[n]])
print('(8) fails:',[n for n in range(1,N+1) if not C['od_eu'][n]<C['ou_ed'][n]])
print('Thm1.4 p^ou_eu<=mid fails:',[n for n in range(1,N+1) if C['ou_eu'][n]>mid[n]])
print('(9) fails:',[n for n in range(1,N+1) if not C['ou_eu'][n]<C['ed_ou'][n]])
print('p(25),p(26),p(56),p(57):',p[25],p[26])
