"""Independent checks for compute.py.

1. Brute force over all partitions of n <= 40 (k = 1..6): the definitions of a_k(n), b_k(n)
   agree with the generating functions in compute.py.
2. The identity  A_k(q) = 2 T_k(-q^k) - T_k(-q),  T_k(z) = sum_L (2;q^k)_L z^L / (q;q)_L,
   holds as formal power series through q^600 (k = 1..8), with exact integers.
3. For odd k >= 3 the injection phi: E_k(n-k) -> E_k(n) of README (distinct odd parts, part k
   forbidden) is well defined and injective for k+2 <= n < 70, k in {3,5,7,9,11,13}.
"""
from collections import Counter
from compute import a_series, b_series


def partitions(n, maxp=None):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for a in range(min(n, maxp), 0, -1):
        for r in partitions(n - a, a):
            yield (a,) + r


def brute(n, k):
    a = b = 0
    for lam in partitions(n):
        m = Counter(lam)
        L = lam[0] if lam else 0
        M = sum(1 for j in range(1, L + 1) if m[j] < k)
        P = sum(1 for x in lam if x != k)
        a += (-1) ** M
        b += (-1) ** P
    return a, b


def check1():
    for k in range(1, 7):
        A, B = a_series(k, 40), b_series(k, 40)
        for n in range(41):
            assert brute(n, k) == (A[n], B[n]), (k, n)
    print("check 1 ok: brute force n<=40, k=1..6")


def T_series(k, zsign_exp, N):
    """T_k(z) with z = -q^e, as an exact power series to q^N."""
    e = zsign_exp
    res = [0] * (N + 1); res[0] = 1
    X = [0] * (N + 1); X[0] = 1                 # (2;q^k)_L / (q;q)_L
    L = 0
    while e * (L + 1) <= N:
        L += 1
        # X *= (1 - 2 q^{k(L-1)}) / (1 - q^L)
        sh = k * (L - 1)
        newX = X[:]
        for t in range(N, sh - 1, -1):
            newX[t] -= 2 * X[t - sh]
        for t in range(L, N + 1):
            newX[t] += newX[t - L]
        X = newX
        s = (-1) ** L
        for t in range(0, N + 1 - e * L):
            if X[t]:
                res[t + e * L] += s * X[t]
    return res


def check2(N=600):
    for k in range(1, 9):
        A = a_series(k, N)
        T1, Tk = T_series(k, 1, N), T_series(k, k, N)
        assert all(A[n] == 2 * Tk[n] - T1[n] for n in range(N + 1)), k
    print("check 2 ok: A_k = 2T_k(-q^k) - T_k(-q) through q^%d, k=1..8" % N)


def dop(n, maxp, forb):
    if n == 0:
        yield ()
        return
    p = min(maxp, n)
    if p % 2 == 0:
        p -= 1
    while p >= 1:
        if p != forb:
            for r in dop(n - p, p - 2, forb):
                yield (p,) + r
        p -= 2


def phi(lam, k):
    if 1 not in lam:
        return tuple(sorted((lam[0] + k - 1,) + lam[1:] + (1,), reverse=True))
    rest = tuple(x for x in lam[1:] if x != 1)
    return tuple(sorted((lam[0] + k + 1,) + rest, reverse=True))


def check3():
    for k in (3, 5, 7, 9, 11, 13):
        for n in range(k + 2, 70):
            src = list(dop(n - k, n, k))
            tgt = set(dop(n, n, k))
            imgs = [phi(l, k) for l in src]
            assert all(m in tgt for m in imgs) and len(set(imgs)) == len(imgs), (k, n)
    print("check 3 ok: injection phi valid for odd k<=13, k+2<=n<70")


if __name__ == '__main__':
    check1(); check2(); check3()
