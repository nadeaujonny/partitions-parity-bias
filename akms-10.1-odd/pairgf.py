"""Per-length generating functions for |S'(m)| - |T'(m)| (odd case, Convention A).
Classes (level j, partitions of m-j): P_j, N1_j (non-strict, by head h / strict tail tau), N2_j (strict, 2j+1 parts).
G(h,tau) = q^{T_tau + h tau} (1-q^h) / (q)_{h+tau}. Checks: total equals brute force; per-pair (2i+1, 2i+2) sums are >= 0."""
D=160
def mul(a,b):
    c=[0]*(D+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:D+1-i]):
                if y: c[i+j]+=x*y
    return c
def inv_qpoch(l):  # 1/(q)_l
    s=[1]+[0]*D
    for k in range(1,l+1):
        for n in range(k,D+1): s[n]+=s[n-k]
    return s
T=lambda t:t*(t+1)//2
def shift(a,k):
    return ([0]*k+a)[:D+1] if k<=D else [0]*(D+1)
def G(h,t):
    base=inv_qpoch(h+t); e=T(t)+h*t
    return [x-y for x,y in zip(shift(base,e),shift(base,e+h))]
def per_len(l):
    tot=[0]*(D+1)
    for j in range(0,D):
        if 2*j+1>l and 2*j+2>l: break
        for h in range(1,l):
            t=l-h
            sgn=0
            if l>=2*j+2 and h<=2*j+1 and t<=2*j+1: sgn=1
            if h>=2*j+2 and t>=2*j+2: sgn=-1
            if sgn: tot=[a+sgn*b for a,b in zip(tot,shift(G(h,t),j))]
        if l==2*j+1:
            tot=[a-b for a,b in zip(tot,shift(inv_qpoch(l),T(l)+j))]
    return tot
if __name__=='__main__':
    L={l:per_len(l) for l in range(1,19)}
    total=[sum(L[l][m] for l in L) for m in range(D+1)]
    print('total m=8..25:',total[8:26])
    for i in range(1,9):
        pr=[a+b for a,b in zip(L[2*i+1],L[2*i+2])]
        neg=[m for m in range(D+1) if pr[m]<0]
        print('pair',2*i+1,2*i+2,'first coeffs',pr[:30],'negative at',neg[:10])
    print('l=1,2:',[a+b for a,b in zip(L[1],L[2])][:20])
