# Conjecture 10.3 of arXiv:2611.38934: exact counts, brute-force validation, lemma bounds, ratio conditions.
import sys
from fractions import Fraction as Fr
def sep(N, upper_odd, upper_distinct, lower_distinct, minpart):
    A=[0]*(N+1); A[0]=1; B=[0]*(N+1)
    for s in range(N,minpart-1,-1):
        if (s%2==1)==upper_odd:
            if upper_distinct:
                for i in range(N,s-1,-1): A[i]+=A[i-s]
            else:
                for i in range(s,N+1): A[i]+=A[i-s]
        else:
            if lower_distinct:
                for i in range(N,s-1,-1): B[i]+=A[i-s]+B[i-s]
            else:
                C=[A[i]+B[i] for i in range(N+1)]; D=[0]*(N+1)
                for i in range(s,N+1): D[i]=C[i-s]+D[i-s]
                for i in range(N+1): B[i]+=D[i]
    return A,B
def pfun(N):
    p=[0]*(N+1); p[0]=1
    for s in range(1,N+1):
        for i in range(s,N+1): p[i]+=p[i-s]
    return p
def qfun(N):   # partitions into distinct parts = into odd parts
    q=[0]*(N+1); q[0]=1
    for s in range(1,N+1):
        for i in range(N,s-1,-1): q[i]+=q[i-s]
    return q
def brute(n):
    from phi import partitions
    r=dict(qod_eu=0,qeu_od_A=0,ped_ou=0,pou_ed=0)
    for la in partitions(n):
        odd=[x for x in la if x%2]; ev=[x for x in la if x%2==0]
        od_dist=len(set(odd))==len(odd); ev_dist=len(set(ev))==len(ev)
        odd_above=(not odd) or (not ev) or min(odd)>max(ev)
        ev_above=(not odd) or (not ev) or min(ev)>max(odd)
        no1=min(la)>=2
        if no1 and od_dist and odd_above: r['qod_eu']+=1                 # Q^od_eu (same in both conventions)
        if no1 and od_dist and ev_above and odd: r['qeu_od_A']+=1         # Q^eu_od, Convention A: needs an odd part
        if ev_dist and ev_above: r['ped_ou']+=1                           # P^ed_ou, BW
        if ev_dist and odd_above: r['pou_ed']+=1                          # P^ou_ed, BW
    return r
if __name__=='__main__':
    N=int(sys.argv[1]); NB=int(sys.argv[2]) if len(sys.argv)>2 else 30
    A,B=sep(N,True,True,False,2); qod_eu=[A[i]+B[i] for i in range(N+1)]
    A,B=sep(N,False,False,True,2); qeu_od_A=B
    A,B=sep(N,False,True,False,1); ped_ou=[A[i]+B[i] for i in range(N+1)]
    A,B=sep(N,True,False,True,1); pou_ed=[A[i]+B[i] for i in range(N+1)]
    p=pfun(N+2); Q=qfun(N+2)
    P=lambda j: p[j] if j>=0 else 0
    Qf=lambda j: Q[j] if j>=0 else 0
    for n in range(1,NB+1):
        b=brute(n); assert (b['qod_eu'],b['qeu_od_A'],b['ped_ou'],b['pou_ed'])==(qod_eu[n],qeu_od_A[n],ped_ou[n],pou_ed[n]),(n,b)
    print('brute-force agreement for n <=',NB)
    bad1=[n for n in range(2,N+1,2) if not qod_eu[n]>5*qeu_od_A[n]]
    bad2=[n for n in range(1,N+1) if not ped_ou[n]>2*pou_ed[n]]
    print('10.3(i) fails at even n:',bad1); print('10.3(ii) fails at n:',bad2)
    # lemma bounds
    for m in range(1,N//2+1):
        assert qeu_od_A[2*m] <= P(m-1)+P(m-2)-P(m-5)-P(m-6), m
        assert qod_eu[2*m] >= p[m]
    for n in range(1,N+1):
        lo=sum(Qf(n-j*(j+1)) for j in range(0,200) if n-j*(j+1)>=0)
        assert ped_ou[n] >= lo, n
        assert pou_ed[n] <= Q[n+1]+Q[n]-Qf(n-1)+Qf(n-3), n
    print('lemma bounds hold up to',N)
    # monotone ratios (sanity) and thresholds
    assert all(p[n]*p[n]>p[n-1]*p[n+1] for n in range(26,N+1))
    assert all(Q[n]*Q[n]>=Q[n-1]*Q[n+1] for n in range(33,N+1))
    for N1 in (2400,2500,2595):
        rho=Fr(p[N1],p[N1-1]); print('p ratio',N1,float(rho),'10(1-rho^-4)=',float(10*(1-1/rho**4)))
    for N2 in (1000,2000,5000):
        rho=Fr(Q[N2],Q[N2-1]); lhs=sum(1/rho**(j*(j+1)) for j in range(0,7)); rhs=2*(rho+2-1/rho)
        print('Q ratio',N2,float(rho),'lhs',float(lhs),'rhs',float(rhs), lhs>rhs)
