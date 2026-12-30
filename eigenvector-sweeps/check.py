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
for q in (10, 20, 40, 80):                                                     # Proposition 3
    G = nx.disjoint_union(nx.complete_graph(q), nx.complete_graph(q)); nx.add_path(G, range(2 * q, 4 * q)); G.add_edges_from([(0, 2 * q), (q, 2 * q)])
    A, d, w, f = eig(G); n = 4 * q; opt = 1 / (q * q - q + 1)
    print(f"n = {n}: second eigenvector {sweep(A, d, f[:, 1]) / opt:.2f} x optimum (n/16 = {n / 16}), all eigenvectors {min(sweep(A, d, f[:, i]) for i in range(1, n)) / opt:.3f} x")
for q, C in ((3, 8), (3, 10), (3, 12)):                                       # Theorem 2
    l, x = 4 * C * q * q, C * q * q * q; Q = int(np.ceil(np.sqrt(2 * l) * q)); G = nx.disjoint_union(nx.empty_graph(l * q), nx.complete_graph(Q))
    G.add_edges_from((i * q + a, i * q + q + b) for i in range(l - 1) for a in range(q) for b in range(q)); G.add_edge(x, l * q)
    A, d, w, f = eig(G); n = len(d); opt = 1 / min(d[:l * q].sum(), d[l * q:].sum()); R = [sweep(A, d, f[:, i]) / opt for i in range(1, n)]
    print(f"bridge graph q = {q}, C = {C}, n = {n}: best threshold cut of all eigenvectors {min(R):.2f} x the bridge cut (q^2 = {q * q})")
def reduced(q, C):
    """the graph of Theorem 2 with equal vertices put together: smallest relative depth of f(K) in the range of f on A', over all eigenfunctions that are constant on the classes"""
    from scipy.linalg import eigh
    l, p = 4 * C * q * q, C * q * q; Q = int(np.ceil(np.sqrt(2 * l) * q)); k = np.r_[np.full(l, q), 1, Q - 1, 1].astype(float); k[p] -= 1; W = np.zeros((l + 3, l + 3)); x, K, c = l, l + 1, l + 2
    for i in range(l - 1): W[i, i + 1] = k[i] * k[i + 1]
    W[x, p - 1] = W[x, p + 1] = q; W[x, c] = 1; W[K, c] = Q - 1; W = W + W.T; W[K, K] = (Q - 1) * (Q - 2); d = W.sum(1)
    w, U = np.linalg.eigh(np.eye(l + 3) - W / np.sqrt(np.outer(d, d))); f = U / np.sqrt(d)[:, None]; out = []
    for i in range(1, l + 3):
        if abs(w[i] - 1) < 1e-9: continue
        a, b = f[:l, i].min(), f[:l, i].max(); u, v = sorted((f[K, i], f[c, i])); out.append(min(v - a, b - u) / (b - a))
    return min(out)
for q, C in ((4, 8), (4, 10), (6, 12), (8, 12)): print(f"bridge graph q = {q}, C = {C}: margin {reduced(q, C):+.4f} (positive: no eigenfunction separates the clique)")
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
conc = block = lone = 0
for _ in range(1500):
    A, d, w, f = eig(random_graph()); n = len(d); M = d.sum(); lam = w[rg.integers(1, min(n, 8))] * (1 + 1e-7); I = [i for i in range(1, n) if w[i] <= lam]
    F = f[:, I]; rho = (F ** 2).sum(1); size = np.sqrt(rho); e = np.array([(A[v][:, None] * (F - F[v]) ** 2).sum() for v in range(n)])
    for t in size: assert e[size > t].sum() <= 2 * lam * (d * rho)[size > t].sum() + 1e-9            # inequality (3)
    conc = max(conc, max((t * d[size >= t].sum() / n for t in size if t > lam), default=0))            # Lemma 5
    for i in I[:3]:
        g = f[:, i]; lone = max(lone, (d * abs(g)).sum() ** 2 * sweep(A, d, g) ** 3 / (n * w[i]) ** 2)   # Lemma 7
        a, b = np.sort(rg.choice(g, 2)); r = np.clip(g, a, b)
        assert (A * (r[:, None] - r[None]) ** 2).sum() / 2 <= w[i] * (d * g * r).sum() + 1e-9          # step 3
        o = np.argsort(g, kind="stable"); m = d * rg.choice([0, .3, 1, 2], n); up = np.cumsum(m[o])[:-1]; W = np.minimum(up, m.sum() - up); step = np.diff(g[o]); h = sweep(A, d, g)
        for x in rg.uniform(.01, .5, 4) * m.sum():
            G = np.where((W >= x) & (W < 2 * x), step, 0); r = np.empty(n); r[o] = np.r_[0, np.cumsum(G)]
            if G.sum() > 1e-6: block = max(block, G.sum() ** 2 * (h * x) ** 1.5 / (n * (A * (r[:, None] - r[None]) ** 2).sum() / 2))   # Lemma 6
print(f"1500 random graphs: no violation; largest t vol(|F| > t) / n = {conc:.3f}; largest constant in the block lemma {block:.3f}; largest N^2 h^3 / (n lambda)^2 = {lone:.3f}")
