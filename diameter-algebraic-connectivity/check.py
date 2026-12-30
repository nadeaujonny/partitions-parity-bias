"""Checks for "The largest algebraic connectivity of a graph with given diameter" (numpy, scipy, networkx)."""
import numpy as np, networkx as nx
from scipy.optimize import minimize
rng = np.random.default_rng(7); pi = np.pi
def mu(s):
    k = len(s); c = s[:-1] * s[1:]; M = np.zeros((k, k)); i = np.arange(k - 1)
    M[i, i] += c; M[i + 1, i + 1] += c; M[i, i + 1] -= c; M[i + 1, i] -= c
    r = 1 / np.sqrt(s); w, V = np.linalg.eigh(M * np.outer(r, r)); return w[1], V[:, 1] * r
# lower bound, exact chain
for D in range(1, 201):
    s = np.sin(np.arange(1, D + 2) * pi / (D + 2)) ** 2
    assert abs(s.sum() - (D + 2) / 2) < 1e-10 and abs(mu(s)[0] - 2 * np.sin(pi / (D + 2)) ** 2) < 1e-12
def chain(sizes, clique=True):
    b = np.r_[0, np.cumsum(sizes)]; G = nx.empty_graph(int(b[-1])); B = [range(b[i], b[i + 1]) for i in range(len(sizes))]
    for i, X in enumerate(B):
        if clique: G.add_edges_from((x, y) for x in X for y in X if x < y)
        if i: G.add_edges_from((x, y) for x in B[i - 1] for y in X)
    return G
for D in (3, 5, 8, 12):
    s = np.sin(np.arange(1, D + 2) * pi / (D + 2)) ** 2; z = np.maximum(2, np.rint(s * 100)).astype(int); G = chain(z)
    m = np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray().astype(float))[1]; n = z.sum()
    assert nx.diameter(G) == D and abs(m - n * mu(z / n)[0]) < 1e-7
    print('graph: D =', D, 'n =', n, 'mu2/n =', round(m / n, 6), 'formula', round(4 * np.sin(pi / (D + 2)) ** 2 / (D + 2), 6))
# U
t = np.linspace(0, 2 * pi, 200001)
def U(M):
    lo = np.zeros_like(M); hi = np.full_like(M, 2 * pi)
    for _ in range(80):
        a = (lo + hi) / 2; b = (a - np.sin(a)) / (2 * pi) < M; lo = np.where(b, a, lo); hi = np.where(b, hi, a)
    return 1 - np.cos(lo)
# random s: dual lemma, numerator, rough lemma, mu < 4 pi^2 / D^3
big = 0
for _ in range(20000):
    D = int(rng.integers(1, 40)); s = np.exp(rng.normal(size=D + 1) * rng.random() * 3)
    if rng.random() < .5: s *= np.sin(np.arange(1, D + 2) * pi / (D + 2)) ** (3 * rng.random())
    s /= s.sum(); m = mu(s)[0]; big = max(big, m * D ** 3); c = s[:-1] * s[1:]
    for u in (rng.normal(size=D), U(np.cumsum(s)[:-1])):
        N = (np.diff(np.r_[0, u, 0]) ** 2 / s).sum(); assert m * (u ** 2 / c).sum() <= N * (1 + 1e-8)
    assert N <= 4 * pi ** 2 + 1e-9
    T = np.cumsum(s)
    for j in range(1, D + 1):
        if T[j] <= .5: assert m <= 432 * T[j] / j ** 3 + 1e-12
assert big < 4 * pi ** 2
print('20000 random sequences: Lemmas hold; largest mu D^3', round(big, 3))
# corollary: q <= S mu(s) for blown-up odd cycles with trees and random deletions
def layers(G, v):
    d = nx.single_source_shortest_path_length(G, v); return np.bincount(list(d.values()))
cnt = 0
for _ in range(1500):
    k = 2 * int(rng.integers(3, 12)) + 1; z = rng.integers(1, 6, size=k); b = np.r_[0, np.cumsum(z)]; G = nx.empty_graph(int(b[-1])); q0 = .5 + rng.random() / 2
    for i in range(k):
        for x in range(b[i], b[i + 1]):
            for y in range(b[(i + 1) % k], b[(i + 1) % k + 1]):
                if rng.random() < q0: G.add_edge(x, y)
    A = nx.to_numpy_array(G); q = np.linalg.eigvalsh(A + np.diag(A.sum(0)))[0]; r = (k - 3) // 2
    for v in rng.integers(0, len(G), size=5):
        L = layers(G, int(v))
        if len(L) <= r: assert q < 1e-8; continue
        w = np.r_[L[:r + 1], L[:r][::-1]].astype(float); S = w.sum(); assert S <= 2 * len(G); assert q <= S * mu(w / S)[0] + 1e-9; cnt += 1
print('corollary checked in', cnt, 'cases')
# table
def obj(z):
    e = np.exp(z - z.max()); s = e / e.sum(); m, f = mu(s); d = np.diff(f) ** 2; g = np.zeros(len(s))
    g[:-1] += s[1:] * d; g[1:] += s[:-1] * d; g -= m * f ** 2; return -m * len(s) ** 3, -(s * g - s * (s @ g)) * len(s) ** 3
for D in (2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 80):
    x = (np.arange(D + 1) + .5) / (D + 1); best = 0
    for a in range(4):
        z = np.log(np.sin(pi * x) ** 2) * [1, .5, 0, 1.5][a] + rng.normal(size=D + 1) * .1
        best = max(best, -minimize(obj, z, jac=True, method='BFGS', options=dict(maxiter=5000, gtol=1e-9)).fun / (D + 1) ** 3)
    print('D =', D, 'a(D) =', round(best, 6), 'D^3 a(D) =', round(best * D ** 3, 3)); assert best * D ** 3 < 4 * pi ** 2
