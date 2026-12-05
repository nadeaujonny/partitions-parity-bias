# (9): p^ou_eu(n) < p^ed_ou(n) via  p^ou_eu(n)=sum_{s<=m} p(m-s)  <=  sum_{a,b} p((n-T_a-2T_b)/2) = sum_j q(n-j(j+1)) <= p^ed_ou(n)
import sys, math
from c103 import sep, pfun, qfun
N=int(sys.argv[1]) if len(sys.argv)>1 else 4000
P=pfun(N); Q=qfun(N)
A,B=sep(N,True,False,False,1); ou_eu=[A[i]+B[i] for i in range(N+1)]
A,B=sep(N,False,True,False,1); ed_ou=[A[i]+B[i] for i in range(N+1)]
Qf=lambda x: Q[x] if x>=0 else 0
lowC=[sum(Qf(n-j*(j+1)) for j in range(0,int(n**.5)+2)) for n in range(N+1)]
print('Lemma C bound <= p^ed_ou all n<=N:', all(lowC[n]<=ed_ou[n] for n in range(N+1)))
print('p^ou_eu = sum p(j), j<=n/2:', all(ou_eu[n]==sum(P[j] for j in range(n//2+1)) for n in range(N+1)))
fail=[n for n in range(1,N+1) if not ou_eu[n]<=lowC[n]]
print('p^ou_eu <= sum_j q(n-j(j+1)) fails at', fail[:40], 'last', fail[-1] if fail else None)
print('(9) itself fails at', [n for n in range(1,N+1) if not ou_eu[n]<ed_ou[n]])
# lattice lemma: for X=2J+e, N_e(X)=#{(a,b): T_a+2T_b<=X, T_a = e mod 2} >= J+1 ; except (e=0,J=2)
T=[k*(k+1)//2 for k in range(0,4*int(math.sqrt(N))+10)]
XMAX=2*N
cnt=[[0]*(XMAX+2) for _ in (0,1)]
for Ta in T:
    for Tb in T:
        v=Ta+2*Tb
        if v<=XMAX: cnt[Ta%2][v]+=1
bad=[]
for e in (0,1):
    c=0
    for X in range(0,XMAX+1):
        c+=cnt[e][X]
        if X%2==e:
            J=(X-e)//2
            if c<J+1: bad.append((e,J))
print('lattice lemma failures (e,J) for X<=%d:'%XMAX, bad)
# analytic threshold: (pi*sqrt2/8)(X+1/4) - (sqrt2/4)sqrt(X+1/4) - 2 sqrt X - 1 >= X/2 + 1
f=lambda X: (math.pi*math.sqrt(2)/8)*(X+0.25)-(math.sqrt(2)/4)*math.sqrt(X+0.25)-2*math.sqrt(X)-1-(X/2+1)
X0=next(X for X in range(1,10**6) if all(f(Y)>=0 for Y in (X,X+1,X+10,X+1000,X+10**5)))
print('analytic bound valid from X >=',X0, ' f increasing check:', all(f(X+1)>=f(X) for X in range(X0,X0+20000)))
# even-n bottleneck: p(M)-p(M-1) <= p(M-4)-p(M-6)   (pair source 2 -> target 3 using target j=8 (t=6))
bb=[M for M in range(6,N) if P[M]-P[M-1] > P[M-4]-P[M-6]]
print('bottleneck p(M)+p(M-6)<=p(M-1)+p(M-4) fails at M=', bb)
y=lambda j: P[j]/P[j-1]
j0=next(j for j in range(26,N) if y(j)**5<=y(j)+1)
print('first j with r_j^5 <= r_j+1:', j0, 'r=%.4f'%y(j0))
