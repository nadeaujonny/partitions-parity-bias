# Per-t comparison of S(m) (model of Q^ou_ed(2m), BW) with P(m) by tail decomposition.
N=120
def mul_inv_qk(a,k):  # a / (q;q)_k
    a=a[:]
    for i in range(1,k+1):
        for n in range(i,N+1): a[n]+=a[n-i]
    return a
def series_P_t(t):
    tot=[0]*(N+1)
    for j in range(1,N//t+1):
        a=[0]*(N+1); a[j*t]=1; a=mul_inv_qk(a,j-1)
        tot=[x+y for x,y in zip(tot,a)]
    return tot
def series_S_t(t):  # t=0 means empty tail (head parts >=1): exponent r + 2r*1
    h=max(t,1); tot=[0]*(N+1)
    for r in range(1,N+1):
        e=r+2*r*h
        if e>N: break
        a=[0]*(N+1); a[e]=1; a=mul_inv_qk(a,2*r)
        tot=[x+y for x,y in zip(tot,a)]
    return tot
for t in range(1,8):
    P=series_P_t(t); S=series_S_t(t)
    d=[P[n]-S[n] for n in range(N+1)]
    neg=[n for n in range(N+1) if d[n]<0]
    print(t,'neg at',neg[:10], 'S/P at N:', S[N],P[N])
S0=series_S_t(0); P1=series_P_t(1); S1=series_S_t(1)
print('S_empty', S0[:20]); print('P_1', P1[:20]); print('S_1',S1[:20])
