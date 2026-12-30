"""Tests for the note cut-sign-change.pdf (numpy, networkx). Written with Claude (Anthropic)."""
import itertools
import numpy as np, networkx as nx
rng = np.random.default_rng(1230); E = 1e-8
ev = lambda M: np.linalg.eigvalsh(M)[::-1]
cnt = dict.fromkeys(["lap odd", "lap even", "adj odd", "adj even", "all odd", "sums", "block"], 0)
def test(A):
    d = np.abs(A).sum(1); l = ev(A); mu = ev(np.diag(d) - A); s, r = mu + mu[::-1], l + l[::-1]; dl, D = d.min(), d.max()
    if dl % 2: assert (s >= dl + 1 - E).all(); cnt["lap odd"] += 1
    else: h = mu[::-1] < dl / 2 - 1e-6; assert (s[h] >= dl + 1 - E).all(); cnt["lap even"] += h.sum()
    if D % 2: assert (np.abs(r) <= D - 1 + E).all(); cnt["adj odd"] += 1
    else: h = l > D / 2 + 1e-6; assert (r[h] <= D - 1 + E).all(); cnt["adj even"] += h.sum()
    if (d % 2 == 1).all():
        assert (mu >= l + 1 - E).all(); t = ev(A / np.sqrt(np.outer(d, d))); assert (t + t[::-1] <= 1 - 1 / D + E).all(); cnt["all odd"] += 1
    n = len(A)
    if n < 9:
        for m in (2, 3, 4, 5):
            for I in itertools.combinations_with_replacement(range(1, n + 1), m):
                J = [i - 1 for i in I]
                if sum(I) == (m - 1) * n + 1: assert l[J].sum() <= m * (D // m) + E; cnt["sums"] += 1
                if sum(I) == n + m - 1: assert mu[J].sum() >= m * -(-(m - 1) * dl // m) - E
for G in nx.graph_atlas_g()[1:]: test(nx.to_numpy_array(G))                       # all graphs with at most 7 vertices
for _ in range(6000):                                                            # random graphs, some with signs, some with odd degrees
    n = int(rng.integers(3, 15)); A = np.triu(rng.random((n, n)) < rng.random(), 1) * 1.
    if rng.random() < .4: A = A * rng.choice([-1, 1], size=(n, n))
    A += A.T
    if rng.random() < .5:                                                        # join the vertices of even degree in pairs
        ev_ = [v for v in range(n) if np.abs(A[v]).sum() % 2 == 0]
        for u, v in zip(ev_[::2], ev_[1::2]): A[u, v] = A[v, u] = 0 if A[u, v] else 1
    test(A)
for _ in range(6000):                                                            # Lemma 6
    p, q = rng.integers(1, 6, 2); n = p + q; X = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)); M = (X + X.conj().T) * np.exp(rng.normal())
    M[:p, :p] /= 3; M[p:, p:] /= 3; M[:p, :p] += np.eye(p) * rng.normal() * 3
    a, b = ev(M[:p, :p])[-1], ev(M[p:, p:])[-1]; w = ev(M); h = w[::-1] < min(a, b)
    assert ((w + w[::-1])[h] >= a + b - 1e-7).all(); cnt["block"] += h.sum()
for n in range(2, 13):                                                           # equality for complete graphs
    l = ev(np.ones((n, n)) - np.eye(n))
    for m in range(2, n + 1):
        if n % m == 0: assert abs(l[0] + (m - 1) * l[-1] - m * ((n - 1) // m)) < E and m * -(-(m - 1) * (n - 1) // m) == (m - 1) * n
print("all tests passed", {k: int(v) for k, v in cnt.items()})
