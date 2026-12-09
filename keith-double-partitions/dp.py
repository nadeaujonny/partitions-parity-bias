# Keith, arXiv 2612.09320, Sec. 5: double partitions with rough parts distinct vs rough parts odd.
# D(n) = [q^n] prod_i (1 + p(i) q^i),   O(n) = [q^n] prod_{i odd} (1 - q^i)^(-p(i)).
import sys
N=int(sys.argv[1])
p=[0]*(N+1); p[0]=1
for s in range(1,N+1):
    for i in range(s,N+1): p[i]+=p[i-s]
D=[0]*(N+1); D[0]=1
for i in range(1,N+1):
    pi=p[i]
    for n in range(N,i-1,-1): D[n]+=pi*D[n-i]
# Euler transform for O
c=[0]*(N+1)
for d in range(1,N+1,2):
    v=d*p[d]
    for k in range(d,N+1,d): c[k]+=v
O=[0]*(N+1); O[0]=1
for n in range(1,N+1):
    O[n]=sum(c[k]*O[n-k] for k in range(1,n+1))//n
sign=[ (1 if D[n]>O[n] else (-1 if D[n]<O[n] else 0)) for n in range(N+1)]
changes=[n for n in range(2,N+1) if sign[n]!=sign[n-1]]
print('sign changes of D-O at n =',changes[:20], ' last sign:',sign[N])
import math
for n in (10,100,500,1000,1126,1127,1500,2000,N):
    if n<=N: print(n, 'log10 D=%.2f log10 O=%.2f  log10(O/D)=%.3f'%(math.log10(D[n]),math.log10(O[n]),math.log10(O[n])-math.log10(D[n])))
