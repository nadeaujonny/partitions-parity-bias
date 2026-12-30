"""Checks for "Spectral bipartiteness of graphs that map to an odd cycle" (numpy)."""
import numpy as np
rng = np.random.default_rng(3); pi = np.pi; w = [0, 0]
def values(A): l = np.linalg.eigvalsh(A); return l[0] + l[-1], np.linalg.eigvalsh(A + np.diag(A.sum(0)))[0]
def blow(z, k):
    c = np.repeat(np.arange(k), z); d = (c[:, None] - c[None, :]) % k; return ((d == 1) | (d == k - 1)).astype(float)
for _ in range(20000):
    k = int(rng.choice([3, 5, 7, 9, 11])); z = rng.integers(1, 7, size=k) if rng.random() < .7 else np.full(k, rng.integers(1, 5))
    if rng.random() < .1: z = z + rng.integers(0, 20, size=k)
    n = z.sum(); A = blow(z, k); R = np.triu(rng.random((n, n)) < rng.choice([1, 1, .9, .6]), 1); A *= R | R.T
    B = 4 * n * np.sin(pi / 2 / k) ** 2 / k
    for i, x in enumerate(values(A)): w[i] = max(w[i], x / B); assert x <= B * (1 + 1e-9)
print('20000 random graphs, largest quotient value / bound:', np.round(w, 9))
for k in (3, 5, 7, 9, 21):
    for t in (1, 2, 5):
        for x in values(blow(np.full(k, t), k)): assert abs(x - 4 * t * np.sin(pi / 2 / k) ** 2) < 1e-9
print('equality for balanced blow-ups: ok')
# the circle: large cycles with class sizes sigma(i/k)/k
def mu(s):
    k = len(s); L = np.zeros((k, k)); c = s * np.roll(s, -1)
    for i in range(k):
        j = (i + 1) % k; L[i, i] += c[i]; L[j, j] += c[i]; L[i, j] -= c[i]; L[j, i] -= c[i]
    r = 1 / np.sqrt(s); return np.linalg.eigvalsh(L * np.outer(r, r))[1:3]
k = 600; x = np.arange(k) / k
for eps in (0, .3, .6, .9):
    s = 1 - eps * np.cos(2 * pi * x); s /= s.sum(); print('eps', eps, 'mu k^3 / 4 pi^2 =', np.round(mu(s) * k ** 3 / (4 * pi ** 2), 5))
big = 0
for _ in range(1500):
    k = 200; x = np.arange(k) / k; h = sum(rng.normal() * rng.random() * 2 / j * np.cos(2 * pi * j * x + 7 * rng.random()) for j in range(1, 5))
    s = np.exp(h); s /= s.sum(); big = max(big, mu(s)[0] * k ** 3 / (4 * pi ** 2))
print('1500 random densities, largest mu k^3 / 4 pi^2:', round(big, 5)); assert big < 1.001
