"""Checks for isoperimetric-profile.pdf (numpy). Each random graph is compared with its own exact profile."""
import itertools
import numpy as np
rg = np.random.default_rng(3)
def lap(n, E, w):
    L = np.zeros((n, n))
    for (u, v), y in zip(E, w): L[u, v] -= y; L[v, u] -= y; L[u, u] += y; L[v, v] += y
    return L
def path(c): return lap(len(c) + 1, [(i, i + 1) for i in range(len(c))], c)
def kf(L): return len(L) * (1 / np.linalg.eigvalsh(L)[1:]).sum()
def resistances(L): P = np.linalg.pinv(L); d = np.diag(P); return d[:, None] + d[None] - 2 * P
eps = 1e-6; used = [0, 0]
for t in range(4000):                                              # Theorem 1, Corollary 2
    n = int(rg.integers(3, 8)); E = list(itertools.combinations(range(n), 2))
    w = rg.exponential(size=len(E)) ** rg.choice([1, 4]) * (rg.random(len(E)) < rg.choice([.5, 1])) + 1e-4
    if t % 4 == 0: w = np.ones(len(E)) * .3 + .7 * w
    M = np.array([[(k >> u ^ k >> v) & 1 for u, v in E] for k in range(1, 2 ** n - 1)]); cu = M @ w
    sz = np.array([bin(k).count("1") for k in range(1, 2 ** n - 1)])
    c = np.array([cu[(sz == s) | (sz == n - s)].min() for s in range(1, n)]); L = lap(n, E, w); mu = np.linalg.eigvalsh(L)
    assert mu[1] >= np.linalg.eigvalsh(path(c))[1] * (1 - eps)
    assert resistances(L).max() <= (1 / c).sum() * (1 + eps)
    s = np.arange(1, n); sigma = (cu * n / (sz * (n - sz))).min(); phi = (cu / np.minimum(sz, n - sz)).min()
    assert mu[1] >= 2 * sigma / n * (1 - eps) and kf(L) <= n * (n - 1) / sigma * (1 + eps) and kf(L) <= (n - 1) ** 2 / phi * (1 + eps)
    # (3), (4) with the best admissible profile below c
    F = (s * (n - s) / c)[: n // 2]; up = np.maximum.accumulate(F); down = np.maximum.accumulate(F[::-1])[::-1]
    m = np.minimum(s, n - s) - 1
    assert kf(L) <= up[m].sum() * (1 + eps) and kf(L) <= (n - 1) * down[0] * (1 + eps)
print("Theorem 1 and Corollary 2: 4000 random graphs")
for n in range(2, 30):                                             # the extremal path
    i = np.arange(1, n); c = i * (n - i) / n; L = path(c); k = np.arange(n)
    assert np.allclose(np.linalg.eigvalsh(L), k * (k + 1) / n) and np.isclose(kf(L), n * (n - 1)) and np.isclose(resistances(L)[0, -1], 2 * (1 / i).sum())
    star = lap(n, [(0, j) for j in range(1, n)], np.ones(n - 1)); assert np.isclose(kf(star), (n - 1) ** 2)
print("path with weights i(n-i)/n: eigenvalues k(k+1)/n")
for t in range(3000):                                              # Theorem 3, reversible chains with loops
    n = int(rg.integers(2, 8)); W = rg.exponential(size=(n, n)) ** rg.choice([1, 3, 6]); W = np.triu(W); W = W + np.triu(W, 1).T; W /= W.sum(); pi = W.sum(1)
    nu = np.sort(np.linalg.eigvalsh(np.eye(n) - W / np.sqrt(np.outer(pi, pi)))); sg = h = 9e9
    for k in range(1, 2 ** (n - 1)):
        S = np.array([(k >> j) & 1 for j in range(n)], bool); q = W[S][:, ~S].sum(); a = pi[S].sum(); sg = min(sg, q / (a * (1 - a))); h = min(h, q / min(a, 1 - a))
    assert h < sg * (1 + eps) and sg <= 2 * h * (1 + eps) and all(nu[k] >= k * sg / (n - 1) * (1 - 1e-7) - 1e-12 for k in range(1, n))
for k, q in ((1, 5), (2, 4), (3, 3), (5, 2)):
    centre = 30. * (np.arange(k) - (k - 1) / 2 + (0 if k % 2 == 0 else .5)); l = np.sort((centre[:, None] + 1e-4 * np.arange(q)).ravel())
    C = np.exp(-abs(l[:, None] - l[None]) / 2); print(f"k = {k}, n = {k*q+1}: nu_(k+1) (n-1)/(k sigma) = {k*q/k/np.sort(np.linalg.eigvalsh(C))[::-1][k-1]:.5f}")
print("Theorem 3: 3000 chains and the examples")
for n in (10, 40, 160, 640): i = np.arange(1, n); print("expansion path", n, round(n * np.linalg.eigvalsh(path(np.minimum(i, n - i).astype(float)))[1], 5))
