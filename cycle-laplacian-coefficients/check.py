"""Exact checks for cycle-laplacian-coefficients.pdf (standard library only, about 15 s)."""
from fractions import Fraction as Fr
from math import comb
import random

def parts(n, k, m=None):
    m = n if m is None else m
    if k == 0:
        if n == 0: yield ()
        return
    for a in range(min(m, n - k + 1), 0, -1):
        if a * k < n: break
        for r in parts(n - a, k - 1, a): yield (a,) + r

def g(a, b): return Fr(2 * b, a) if a >= b else 4 - Fr(2 * a, b)
def alpha(s, i):
    m = len(s)
    return (1 + sum(g(s[i], s[j]) for j in range(m) if j != i)) / Fr(m * (2 * m - 1))
def psi(t, i, a):
    s = t[:i] + t[i + 1:] + (a, t[i] - a); m = len(s)
    return Fr(a * (t[i] - a), t[i]) * (alpha(s, m - 2) + alpha(s, m - 1))
def bound(n, k): return Fr(n * n - k * k, (k + 1) * (2 * k + 1))

def coeffs(L):
    """|coefficients| of the characteristic polynomial, e_0..e_n (Faddeev-LeVerrier, exact)"""
    n = len(L); M = [[int(i == j) for j in range(n)] for i in range(n)]; c = [Fr(1)]
    for k in range(1, n + 1):
        A = [[sum(L[i][l] * M[l][j] for l in range(n) if L[i][l]) for j in range(n)] for i in range(n)]
        ck = -Fr(sum(A[i][i] for i in range(n)), k); c.append(ck)
        M = [[A[i][j] + (ck if i == j else 0) for j in range(n)] for i in range(n)]
    return [abs(x) for x in c]
def laplacian(n, w):
    L = [[0] * n for _ in range(n)]
    for (u, v), x in w.items(): L[u][v] -= x; L[v][u] -= x; L[u][u] += x; L[v][v] += x
    return L

c = 0
for n in range(2, 23):
    for m in range(2, n + 1):
        for s in parts(n, m):
            al = [alpha(s, i) for i in range(m)]; c += 1
            assert sum(al) == 1 and min(al) > 0
print("weights positive with sum 1:", c, "partitions")

c = 0
for n in range(2, 19):
    for k in range(1, n):
        for t in parts(n, k):
            c += 1; tot = 0
            for i in range(k):
                v = [psi(t, i, a) for a in range(1, t[i])]; tot += sum(v)
                h = v[: t[i] // 2]
                assert v == v[::-1] and all(x < y for x, y in zip(h, h[1:]))
            assert tot == bound(n, k)
print("sum over a path constant, terms increasing towards the middle:", c, "partitions")

for n in range(3, 12):
    e = coeffs(laplacian(n, {tuple(sorted((i, (i + 1) % n))): 1 for i in range(n)}))
    for k in range(1, n + 1): assert e[n - k] == Fr(n, k) * comb(n + k - 1, 2 * k - 1)
    for k in range(1, n): assert 2 * e[n - k - 1] == bound(n, k) * e[n - k]
print("cycle: closed form and equality, n = 3..11")

rnd = random.Random(5); c = ties = 0
for _ in range(6000):
    n = rnd.randint(3, 8); w = {}; o = list(range(n))
    for _ in range(rnd.randint(1, 3)):              # cycles and doubled trees, then extra edges
        rnd.shuffle(o)
        es = [(o[i], o[(i + 1) % n]) for i in range(n)] if rnd.random() < .5 else \
             [(o[i], o[rnd.randrange(i)]) for i in range(1, n)] * 2
        for u, v in es: w[min(u, v), max(u, v)] = w.get((min(u, v), max(u, v)), 0) + 1
    for _ in range(rnd.randint(0, 2)):
        e = tuple(sorted(rnd.sample(range(n), 2))); w[e] = w.get(e, 0) + 1
    lam = min(sum(x for (u, v), x in w.items() if ((m >> u) ^ (m >> v)) & 1) for m in range(1, 2 ** (n - 1)))
    e = coeffs(laplacian(n, w))
    for k in range(1, n):
        c += 1; q = lam * e[n - k - 1] / (bound(n, k) * e[n - k])
        assert q <= 1; ties += q == 1
print("theorem on 6000 random multigraphs:", c, "inequalities,", ties, "equalities, no violation")
