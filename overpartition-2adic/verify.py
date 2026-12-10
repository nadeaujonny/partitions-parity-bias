"""Checks for overpartition-2adic (run from this folder after `gcc -O3 -o mbar mbar.c`, `gcc -O3 -o m64 m64.c -lm`).
1. The identity  sum Mbar(n) q^n = phi(-q) * sum_lambda 4^{#part sizes} q^|lambda|  for n <= 40 (exact integers).
2. m64 (the mod-64 formula) against brute force (mbar) for 60 random n <= 300000 and all n = 2^j, j <= 18.
3. The table for Question 1 of arXiv:2612.14686 from m64_powers_of_2.txt."""
import random, subprocess, numpy as np
from itertools import count
N=40
A=[0]*(N+1);A[0]=1
for k in range(1,N+1):
    for n in range(N,k-1,-1): A[n]+=3*A[n-k]
for k in range(1,N+1,2):
    for n in range(N,k-1,-1): A[n]-=A[n-k]
def parts(n,maxp=None):
    if maxp is None: maxp=n
    if n==0: yield []; return
    for p in range(min(n,maxp),0,-1):
        for rest in parts(n-p,p): yield [p]+rest
W=[sum(4**len(set(l)) for l in parts(m)) for m in range(N+1)]
B=[sum((-1)**k*W[n-k*k]*(1 if k==0 else 2) for k in range(0,int(n**0.5)+1)) for n in range(N+1)]
print('1. identity holds for n <= 40:', A==B)
subprocess.run(['./mbar','300000','m300k.bin'],check=True)
a=np.fromfile('m300k.bin',dtype=np.uint64)
Ns=sorted(random.Random(1).sample(range(1,300001),60))+[2**j for j in range(1,19)]
out=subprocess.run(['./m64','0']+[str(x) for x in Ns],capture_output=True,text=True).stdout.split()
bad=sum(int(a[int(out[3*i])])%64!=int(out[3*i+1]) for i in range(len(Ns)))
print('2. m64 vs brute force:',len(Ns),'values,',bad,'mismatches')
R={}
for l in open('m64_powers_of_2.txt'):
    Nv,r,p2=map(int,l.split()); R[Nv.bit_length()-1]=(r,p2)
mx=max(R)
for k,mod in ((1,8),(2,16),(3,32),(4,64)):
    P=2**k; f=[n for n in range(2,mx-P+1) if R[n][0]!=R[n+P][0] and (R[n][0]-R[n+P][0])%mod]
    print(f'3. k={k}: Mbar(2^(n+{P})) = Mbar(2^n) mod {mod}, tested n = 2..{mx-P}; fails at n = {f}')
pred={2:2,3:1,0:0,1:1}
cm=[((R[n][0]-2*(n%2==0)-4*(n+1)-16*R[n][1])%32)//8 for n in range(2,mx+1)]
print('   Conjecture con:q1 (c(2^n) mod 4) holds for n = 2..%d:'%mx, all(cm[n-2]==pred[n%4] for n in range(2,mx+1)))
print('   delta(2^n) mod 4, n = 2..%d:'%mx, [R[n][1]%4 for n in range(2,mx+1)])
