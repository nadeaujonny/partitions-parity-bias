"""Rigorous-in-floating-point verification that O(n) > D(n) for all n > NEXACT (with safety margins).
D(n) = [q^n] prod_i (1 + p(i) q^i);  O(n) = [q^n] prod_{i odd} (1-q^i)^{-p(i)}.
Facts used:
 (M) D and O are nondecreasing (checked exactly for n<=12000; proofs in notes).
 (U) For t>0: log D(n) <= n t + sum_{i<=L} log(1+p(i)e^{-it}) + T(t,L), where with f(x)=c sqrt(x)-t x,
     X=(c/t)^2, T(t,L) = [int_L^X f + max_{x>=L} f]^+  +  6/t + 2   (uses p(i) <= e^{c sqrt i}).
 (L) For odd sizes s>=3 with multiplicities m_s, sum s m_s <= n:
     O(n) >= prod_s C(m_s+p(s)-1, m_s)  (fill with copies of (1)).
     log C(m+P-1,m) >= max( m log P - log(m!) , (P-1) log(m+1) - log((P-1)!) ), with log k! <= k log k - k + 1 + 0.5 log k.
 (C) For n >= NBIG: log O(n) >= (floor(n/s)) log 2 with s odd, floor(sqrt s) = ceil(log2 n)+4 (p(s) >= 2^{floor(sqrt s)-1});
     log D(n) <= alpha n^{3/4} + beta n^{1/4} + 2.
"""
import math, sys
L=3000
p=[0]*(L+1); p[0]=1
for s in range(1,L+1):
    for i in range(s,L+1): p[i]+=p[i-s]
c=math.pi*math.sqrt(2/3)
assert all(p[i] < math.exp(c*math.sqrt(i)) for i in range(1,L+1))
logp=[None]+[math.log(p[i]) for i in range(1,L+1)]
def logfact_up(k): return 0.0 if k<=1 else k*math.log(k)-k+1+0.5*math.log(k)
def T(t):
    X=(c/t)**2
    tail=0.0
    if L<X:
        F=lambda x: (2/3)*c*x**1.5 - t*x*x/2
        mx = c*c/(4*t) if L < c*c/(4*t*t) else c*math.sqrt(L)-t*L
        tail = (F(X)-F(L)) + max(mx,0.0)
    return tail + 6/t + 2
def logDup_t(n,t):
    s=0.0
    for i in range(1,L+1):
        x=logp[i]-i*t
        s+= x+math.log1p(math.exp(-x)) if x>0 else math.log1p(math.exp(x))
    return n*t+s+T(t)
def logDup(n):
    lo,hi=1e-7,3.0
    f=lambda t: logDup_t(n,t)
    for _ in range(70):
        a=lo+(hi-lo)*0.382; b=lo+(hi-lo)*0.618
        if f(a)<f(b): hi=b
        else: lo=a
    return f((lo+hi)/2)
def logC_low(m,i):
    P=p[i]
    a=m*logp[i]-logfact_up(m)
    b=(P-1)*math.log(m+1)-logfact_up(P-1) if P<10**12 else -1e300
    return max(a,b,0.0)
def occ(t,n):
    ms={}
    for s in range(3,L+1,2):
        e=math.exp(-s*t)
        if logp[s]-s*t < -50: 
            if s*t>c*math.sqrt(s)+60: break
            continue
        x=math.exp(logp[s]-s*t)/(-math.expm1(-s*t))
        if x>=1: ms[s]=int(x)
    return ms
def logOlow(n):
    lo,hi=1e-8,5.0
    for _ in range(80):
        mid=math.sqrt(lo*hi)
        ms=occ(mid,n)
        if sum(s*m for s,m in ms.items())<=n: hi=mid
        else: lo=mid
    ms=occ(hi,n)
    assert sum(s*m for s,m in ms.items())<=n
    return sum(logC_low(m,s) for s,m in ms.items())
alpha=(4/3)*(c**4/2)**0.25; beta=(c*c/4+6)*(2/c**4)**0.25
def closed_ok(n):
    k=math.ceil(math.log2(n))+4
    s=k*k if (k*k)%2==1 else k*k+1          # floor(sqrt s)=k, s odd
    # p(s) >= 2^{k-1} >= 8n > floor(n/s)+1, so log C >= floor(n/s) log 2
    lowO=(n//s)*math.log(2)
    upD=alpha*n**0.75+beta*n**0.25+2
    return lowO-upD
if __name__=="__main__":
    NEXACT=int(sys.argv[1]); NBIG=float(sys.argv[2])
    # closed form region: check h(n)>0 at NBIG (monotone for log n > 8, see notes)
    print('closed form margin at NBIG=%.3g: %.1f nats'%(NBIG,closed_ok(int(NBIG))))
    a=NEXACT; blocks=0; worst=1e300
    while a<NBIG:
        lo=logOlow(a)
        # largest b with logDup(b) < lo - safety, by doubling then bisection
        safety=1.0+1e-9*abs(lo)
        b=a+1
        if logDup(b) >= lo-safety: print('FAIL at',a,lo,logDup(b)); break
        step=1
        while logDup(a+2*step) < lo-safety and a+2*step<NBIG*2: step*=2
        lo_b,hi_b=a+step,a+2*step
        while hi_b-lo_b>1:
            mid=(lo_b+hi_b)//2
            if logDup(mid)<lo-safety: lo_b=mid
            else: hi_b=mid
        worst=min(worst,lo-logDup(lo_b))
        blocks+=1
        if blocks%20==0 or blocks<6: print('block',blocks,'[%d, %d]'%(a,lo_b),'margin %.1f'%(lo-logDup(lo_b)))
        a=lo_b+1
    print('done: blocks',blocks,'reached',a,'worst block margin %.2f nats'%worst)
