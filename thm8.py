# Checks for: p^od_eu(n) <= po(n) (partitions into odd parts) for odd n and even n >= 30,
# hence p^od_eu(n) < p^ou_ed(n) for all n >= 5   (Ballantine-Welch inequality (8)).
import sys
from c103 import sep, pfun, qfun
N=int(sys.argv[1]) if len(sys.argv)>1 else 4000
P=pfun(N); po=qfun(N)          # po = partitions into odd parts = distinct parts
A,B=sep(N,True,True,False,1); od_eu=[A[i]+B[i] for i in range(N+1)]   # brute-validated DP from c103
A,B=sep(N,True,False,True,1); ou_ed=[A[i]+B[i] for i in range(N+1)]
pp=lambda j: P[j] if j>=0 else 0
# Lemma 1 (Andrews): p^od_eu(n) = sum_{k>=0, k = n mod 2} p((n-k^2)/2)
L1=all(od_eu[n]==sum(pp((n-k*k)//2) for k in range(0,int(n**.5)+2) if k*k<=n and (n-k*k)%2==0) for n in range(N+1))
# Lemma 2 (Gauss): po(n) = sum_{k>=0, T_k = n mod 2} p((n-T_k)/2)
L2=all(po[n]==sum(pp((n-k*(k+1)//2)//2) for k in range(0,2*int(n**.5)+3) if k*(k+1)//2<=n and (n-k*(k+1)//2)%2==0) for n in range(N+1))
# Lemma 3: offset lists
def offs(par):
    s=[];t=[]
    i=0
    while len(s)<500:
        k=2*i+par; s.append((k*k-par)//2); i+=1
    k=0
    while len(t)<500:
        T=k*(k+1)//2
        if T%2==par: t.append((T-par)//2)
        k+=1
    return s,t
se,te=offs(0); so,to=offs(1)
L3=[i for i in range(500) if te[i]>se[i]]==[1] and all(to[i]<=so[i] for i in range(500))
f1=lambda r:4*r*r+r; f2=lambda r:4*r*r+7*r+3; g1=lambda r:4*r*r+3*r; g2=lambda r:4*r*r+5*r+1
L3b=all(te[2*r]==f1(r) and te[2*r+1]==f2(r) and to[2*r]==g1(r) and to[2*r+1]==g2(r) for r in range(250))
# Lemma 4: p(M)+p(M-6) <= p(M-1)+p(M-3) for 13<=M<=30 (computation) ; log-concavity handles M>=31
L4=all(P[M]+P[M-6]<=P[M-1]+P[M-3] for M in range(13,31))
r26=P[26]/P[25]; L4b = r26**5 <= r26**2+r26+1
LC=all(P[j]*P[j]>P[j-1]*P[j+1] for j in range(26,N))   # DeSalvo-Pak, sanity only
# Theorem
odd_ok=all(od_eu[n]<=po[n] for n in range(1,N+1,2))
even_ok=all(od_eu[n]<=po[n] for n in range(30,N+1,2))
fails=[n for n in range(1,N+1) if od_eu[n]>po[n]]
incl=all(po[n]<=ou_ed[n] for n in range(N+1))
strict=[n for n in range(1,N+1) if not od_eu[n]<ou_ed[n]]
print('Lemma1 (Andrews GF) ok:',L1,' Lemma2 (Gauss) ok:',L2)
print('Lemma3 offsets ok:',L3,L3b,' first even s,t:',se[:6],te[:6],' odd:',so[:6],to[:6])
print('Lemma4 small M ok:',L4,' r26=%.4f, r26^5<=r26^2+r26+1:'%r26,L4b,' LC holds 26..N:',LC)
print('p^od_eu<=po: odd n all:',odd_ok,' even n>=30:',even_ok,' fails at',fails)
print('po<=p^ou_ed all n:',incl,' (8) fails only at',strict)
