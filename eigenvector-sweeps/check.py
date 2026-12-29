"""Tests for eigenvector-sweeps.pdf (numpy, networkx): the lemmas on random graphs, and the example for the second eigenvector."""
import numpy as np, networkx as nx
rg = np.random.default_rng(0)
def eig(G):
    A = nx.to_numpy_array(G); d = A.sum(1); w, U = np.linalg.eigh(np.eye(len(d)) - A / np.sqrt(np.outer(d, d)))
    return A, d, w, U / np.sqrt(d)[:, None]
def sweep(A, d, f):
    """smallest conductance of a threshold cut"""
    o = np.argsort(f, kind="stable"); M = d.sum(); inside = np.zeros(len(d), bool); cut = vol = 0; best = 9.
    for a, b in zip(o, o[1:]):
        cut += d[a] - 2 * A[a, inside].sum(); inside[a] = True; vol += d[a]
        if f[b] - f[a] > 1e-9: best = min(best, cut / min(vol, M - vol))
    return best
for q in (10, 20, 40, 80):                                                     # Proposition 2
    G = nx.disjoint_union(nx.complete_graph(q), nx.complete_graph(q)); nx.add_path(G, range(2 * q, 4 * q)); G.add_edges_from([(0, 2 * q), (q, 2 * q)])
    A, d, w, f = eig(G); n = 4 * q; opt = 1 / (q * q - q + 1)
    print(f"n = {n}: second eigenvector {sweep(A, d, f[:, 1]) / opt:.2f} x optimum (n/16 = {n / 16}), all eigenvectors {min(sweep(A, d, f[:, i]) for i in range(1, n)) / opt:.3f} x")
def random_graph():
    H = nx.Graph()
    for _ in range(rg.integers(2, 6)):
        s = int(rg.integers(3, 40)); t = rg.integers(4)
        H = nx.disjoint_union(H, [nx.complete_graph(s), nx.path_graph(s), nx.star_graph(s - 1), nx.gnp_random_graph(s, rg.uniform(.2, .9), seed=int(rg.integers(1e9)))][t])
    C = [list(c) for c in nx.connected_components(H)]
    for a, b in zip(C, C[1:]): H.add_edge(int(rg.choice(a)), int(rg.choice(b)))
    for _ in range(rg.integers(4)):
        u, v = map(int, rg.integers(0, len(H), 2))
        if u != v: H.add_edge(u, v)
    return H
conc = block = 0
for _ in range(1500):
    A, d, w, f = eig(random_graph()); n = len(d); M = d.sum(); lam = w[rg.integers(1, min(n, 8))] * (1 + 1e-7); I = [i for i in range(1, n) if w[i] <= lam]
    F = f[:, I]; rho = (F ** 2).sum(1); size = np.sqrt(rho); e = np.array([(A[v][:, None] * (F - F[v]) ** 2).sum() for v in range(n)])
    for t in size: assert e[size > t].sum() <= 2 * lam * (d * rho)[size > t].sum() + 1e-9            # inequality (3)
    conc = max(conc, max((t * d[size >= t].sum() / n for t in size if t > lam), default=0))            # Lemma 4
    for i in I[:3]:
        g = f[:, i]; a, b = np.sort(rg.choice(g, 2)); r = np.clip(g, a, b)
        assert (A * (r[:, None] - r[None]) ** 2).sum() / 2 <= w[i] * (d * g * r).sum() + 1e-9          # step 3
        o = np.argsort(g, kind="stable"); up = np.cumsum(d[o]); down = np.cumsum(d[o[::-1]]); X = rg.uniform(0, .45) * M
        a, mu, b = g[o[np.searchsorted(up, X)]], g[o[np.searchsorted(up, M / 2)]], g[o[::-1][np.searchsorted(down, X)]]
        if b > a: r = np.clip(g, a, b) - mu; block = max(block, (d * r * r).sum() * sweep(A, d, g) ** 1.5 * X ** .5 / (n * (A * (r[:, None] - r[None]) ** 2).sum() / 2))   # Lemma 5
print(f"1500 random graphs: no violation; largest t vol(|F| > t) / n = {conc:.3f}; largest constant in the block lemma {block:.3f}")
