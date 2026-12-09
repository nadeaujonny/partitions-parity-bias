# Exact D(n), O(n) for n <= N; report sign pattern; save log10 values.
import sys, math, json
N=int(sys.argv[1])
p=[0]*(N+1); p[0]=1
for s in range(1,N+1):
    for i in range(s,N+1): p[i]+=p[i-s]
D=[0]*(N+1); D[0]=1
for i in range(1,N+1):
    pi=p[i]
    for n in range(N,i-1,-1): D[n]+=pi*D[n-i]
c=[0]*(N+1)
for d in range(1,N+1,2):
    v=d*p[d]
    for k in range(d,N+1,d): c[k]+=v
O=[0]*(N+1); O[0]=1
for n in range(1,N+1):
    O[n]=sum(c[k]*O[n-k] for k in range(1,n+1))//n
sg=lambda n: (D[n]>O[n])-(D[n]<O[n])
print('n: D, O for n<=12:',[(n,D[n],O[n]) for n in range(13)])
print('n with D==O:',[n for n in range(N+1) if D[n]==O[n]])
print('n with D<O and n<1126:',[n for n in range(1126) if D[n]<O[n]][:20])
print('n>=1126 with D>=O:',[n for n in range(1126,N+1) if D[n]>=O[n]][:20])
print('monotone D:',all(D[n+1]>=D[n] for n in range(N)),' monotone O:',all(O[n+1]>=O[n] for n in range(N)))
lg=lambda x: math.log10(x)
json.dump({'N':N,'logD':[lg(D[n]) if D[n] else None for n in range(N+1)],'logO':[lg(O[n]) for n in range(N+1)]},open('exact_logs.json','w'))
print('N=',N,'log10 O/D at N: %.2f'%(lg(O[N])-lg(D[N])))
