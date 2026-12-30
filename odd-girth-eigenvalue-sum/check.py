"""Checks for "Graphs without short odd cycles are almost symmetric".
1. The test-vector lemma on random graphs of large odd girth:
     (l1 + ln) * m(K) * h^3 <= 125 |U| m(U),  and the sharper form (l1 + ln) m(K) sum_j 1/(sigma_j tau_j) <= 1.
   For the signless Laplacian: qn |K| h^3 <= 125 |U|^2.
2. The ratio (l1 + ln) g^3 / n on random graphs, blown-up odd cycles and mixtures.
Usage: python3 check.py            (needs numpy, networkx)"""
import numpy as np, networkx as nx
rng = np.random.default_rng(5); E = 1e-9

def odd_girth(G):
    best = np.inf
    for v in G:
        d = nx.single_source_shortest_path_length(G, v)
        for a, b in G.edges:
            if a in d and d[a] == d[b]: best = min(best, 2 * d[a] + 1)
    return best

def random_graph():
    """blow-up of an odd cycle with random class sizes and random density, random trees and bipartite pieces attached"""
    g = 2 * int(rng.integers(3, 14)) + 1
    s = rng.integers(1, 7, size=g); c = np.r_[0, np.cumsum(s)]; G = nx.empty_graph(int(c[-1])); q = rng.random() * .7 + .3
    for i in range(g):
        for a in range(c[i], c[i + 1]):
            for b in range(c[(i + 1) % g], c[(i + 1) % g + 1]):
                if rng.random() < q: G.add_edge(int(a), int(b))
    if rng.random() < .5:                       # a complete bipartite graph on a path
        n = len(G); a, b, L = (int(x) for x in rng.integers(1, 9, size=3))
        H = nx.disjoint_union(nx.path_graph(L), nx.complete_bipartite_graph(a, b)); H.add_edge(L - 1, L)
        G = nx.disjoint_union(G, H); G.add_edge(int(rng.integers(n)), n)
    for _ in range(int(rng.integers(0, 10))):   # leaves
        n = len(G); G.add_edge(int(rng.integers(n)), n)
    G = G.subgraph(max(nx.connected_components(G), key=len)).copy()
    return nx.convert_node_labels_to_integers(G)

tests = graphs = 0; worst = worst2 = 0; ratio = ratioq = 0
while graphs < 1500:
    G = random_graph(); g = odd_girth(G)
    if g == np.inf: continue
    graphs += 1; n = len(G); r = int(g - 3) // 2
    w, X = np.linalg.eigh(nx.to_numpy_array(G)); l, b = w[-1], w[0]; p = np.abs(X[:, -1]); s = l + b
    M = nx.to_numpy_array(G); qn = np.linalg.eigvalsh(M + np.diag(M.sum(0)))[0]; ratioq = max(ratioq, qn * g ** 3 / n)
    ratio = max(ratio, s * g ** 3 / n)
    D = np.asarray(nx.floyd_warshall_numpy(G))
    for _ in range(20):
        v = int(rng.integers(n)); h = int(rng.integers(1, r + 1)); rho = int(rng.integers(0, r - h + 1))
        K = np.flatnonzero((D[v] <= rho) & (rng.random(n) < rng.random()))
        if len(K) == 0: K = np.array([v])
        d = D[K].min(0); U = d <= h; m = p ** 2
        L = [d == j for j in range(h + 1)]; S = [x.sum() for x in L]; T = [m[x].sum() for x in L]
        assert s * m[K].sum() * h ** 3 <= 125 * U.sum() * m[U].sum() + E
        assert qn * len(K) * h ** 3 <= 125 * U.sum() ** 2 + E
        worst = max(worst, s * m[K].sum() * h ** 3 / (U.sum() * m[U].sum()))
        c = [np.sqrt(S[j] * S[j + 1] * T[j] * T[j + 1]) for j in range(h)]
        if min(c) > 1e-14:
            q = s * m[K].sum() * sum(1 / x for x in c); assert q <= 1 + 1e-7; worst2 = max(worst2, q)
        tests += 1
print(graphs, 'graphs,', tests, 'tests of the lemma, no violation; largest constant seen', round(worst, 3), '(allowed 125), sharper form', round(worst2, 3), '(allowed 1)')
print('largest (l1 + ln) g^3 / n on these graphs:', round(ratio, 3), 'and qn g^3 / n:', round(ratioq, 3), ' (odd cycle: below pi^2 = 9.870)')
