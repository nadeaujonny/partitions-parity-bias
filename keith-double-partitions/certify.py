"""Interval-arithmetic certification of the block chain found by verify.py.
Re-derives the blocks with floats (verify.py), then checks every inequality with mpmath interval
arithmetic (mpmath.iv, 40 digits): for each block [a,b], upper(logD_bound(b)) < lower(logO_bound(a)),
and the closed-form inequality at n = 10^17.  Exact integers are used for p(k), occupancies and n.
"""
import math, sys
from mpmath import iv, mpf
iv.dps = 40
import verify as V          # float version: same bounds, used only to choose t, occupancies and block ends
L, p, c_f = V.L, V.p, V.c
C = iv.pi*iv.sqrt(iv.mpf(2)/3)

def T_iv(t):
    X = (C/t)**2
    tail = iv.mpf(0)
    Lf = iv.mpf(L)
    Xu = float(X.b); Xl = float(X.a)
    if L < Xl:
        F = lambda x: (iv.mpf(2)/3)*C*x**iv.mpf(1.5) - t*x*x/2
        xstar = C*C/(4*t*t)
        mx = C*C/(4*t) if L < float(xstar.a) else C*iv.sqrt(Lf)-t*Lf
        tail = (F(X)-F(Lf)) + mx
    elif L <= Xu:
        raise ValueError('L too close to X; choose another t')
    return tail + 6/t + 2

def logD_up_iv(n, t):
    t = iv.mpf(t)
    s = iv.mpf(0)
    for i in range(1, L+1):
        s += iv.log(1 + p[i]*iv.exp(-i*t))
    return n*t + s + T_iv(t)

def logfact_up_iv(k):
    if k <= 1: return iv.mpf(0)
    k = iv.mpf(k); return k*iv.log(k) - k + 1 + iv.log(k)/2

def logO_low_iv(n):
    # choose occupancies as in verify.logOlow (floats), certify sum s*m_s <= n exactly
    lo, hi = 1e-8, 5.0
    for _ in range(80):
        mid = math.sqrt(lo*hi)
        ms = V.occ(mid, n)
        if sum(s*m for s, m in ms.items()) <= n: hi = mid
        else: lo = mid
    ms = V.occ(hi, n)
    assert sum(s*m for s, m in ms.items()) <= n
    tot = iv.mpf(0)
    for s, m in ms.items():
        P = p[s]
        a = m*iv.log(P) - logfact_up_iv(m)
        b = (P-1)*iv.log(m+1) - logfact_up_iv(P-1) if P < 10**12 else None
        best = a
        if b is not None and float(b.a) > float(a.a): best = b
        if float(best.a) > 0: tot += best      # each factor C(...) >= 1 anyway
    return tot

def best_t(n):
    lo, hi = 1e-7, 3.0
    f = lambda t: V.logDup_t(n, t)
    for _ in range(70):
        a = lo+(hi-lo)*0.382; b = lo+(hi-lo)*0.618
        if f(a) < f(b): hi = b
        else: lo = a
    return (lo+hi)/2

if __name__ == '__main__':
    blocks = []
    a = 12000
    while a < 1e17:
        lo = V.logOlow(a); safety = 1.0+1e-9*abs(lo)
        step = 1
        while V.logDup(a+2*step) < lo-safety and a+2*step < 2e17: step *= 2
        lb, hb = a+step, a+2*step
        while hb-lb > 1:
            mid = (lb+hb)//2
            if V.logDup(mid) < lo-safety: lb = mid
            else: hb = mid
        blocks.append((a, lb)); a = lb+1
    print('blocks:', len(blocks), 'last end', blocks[-1][1])
    worst = None
    for (a, b) in blocks:
        t = best_t(b)
        # make t a short decimal so the interval input is exact-ish
        t = float('%.6g' % t)
        U = logD_up_iv(b, t); Lo = logO_low_iv(a)
        ok = float(U.b) < float(Lo.a)
        gap = float(Lo.a) - float(U.b)
        worst = gap if worst is None else min(worst, gap)
        if not ok: print('FAIL', a, b, U, Lo); sys.exit(1)
    print('all %d blocks certified with interval arithmetic; smallest certified gap %.3f nats (> log 2 = 0.693: %s)' % (len(blocks), worst, worst > math.log(2)))
    # closed form at 1e17: g(n) = (n/((log2 n+5)^2+1) - 1) log 2  vs  alpha n^{3/4} + beta n^{1/4} + 2
    n = iv.mpf(10)**17
    alpha = (iv.mpf(4)/3)*(C**4/2)**(iv.mpf(1)/4); beta = (C*C/4+6)*(2/C**4)**(iv.mpf(1)/4)
    g = (n/((iv.log(n)/iv.log(2)+5)**2+1) - 1)*iv.log(2)
    d = alpha*n**(iv.mpf(3)/4) + beta*n**(iv.mpf(1)/4) + 2
    print('closed form at 1e17: lower(g) - upper(D bound) = %.4g > 0: %s' % (float(g.a)-float(d.b), float(g.a) > float(d.b)))
