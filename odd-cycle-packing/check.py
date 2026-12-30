"""Checks for "Packing odd cycles in graphs without short odd cycles" (numpy, scipy, networkx).
Weighted form: node weights P, capacity P_u P_v of an edge. Claims (odd girth >= K, S = sum P):
  fractional odd-cycle cover <= S^2 / K^2 for K = 5, 7;  = minimum cut version if there is no odd-K5 minor (tested on planar graphs)."""
import itertools, numpy as np, networkx as nx
from scipy.optimize import linprog
rng = np.random.default_rng(11)
def shortest_odd(G, rho):
    """a shortest odd closed walk for the edge lengths rho"""
    B = nx.Graph()
    for (u, v), r in rho.items(): B.add_edge((u, 0), (v, 1), weight=r + 1e-12); B.add_edge((u, 1), (v, 0), weight=r + 1e-12)
    best = (9e9, None)
    for v in G:
        if (v, 0) in B:
            try: d, p = nx.single_source_dijkstra(B, (v, 0), (v, 1))
            except nx.NetworkXNoPath: continue
            if d < best[0]: best = (d, p)
    return best
def odd_girth(G): return round(shortest_odd(G, {e: 1. for e in G.edges})[0]) if not nx.is_bipartite(G) else 9999
def cover(G, P):
    E = list(G.edges); ix = {frozenset(e): i for i, e in enumerate(E)}; c = np.array([P[u] * P[v] for u, v in E]); rows = []
    rho = {e: 0. for e in E}
    while True:
        new = 0
        for _ in range(8):                       # several violated walks per round
            q = dict(rho)
            if _: q = {e: r + rng.random() * 1e-3 for e, r in rho.items()}
            p = shortest_odd(G, q)[1]
            row = np.zeros(len(E))
            for a, b in zip(p, p[1:]): row[ix[frozenset((a[0], b[0]))]] += 1
            if row @ np.array([rho[e] for e in E]) < 1 - 1e-9: rows.append(-row); new = 1
        if not new: return c @ np.array([rho[e] for e in E])
        x = linprog(c, A_ub=np.array(rows), b_ub=-np.ones(len(rows)), bounds=(0, 1)).x; rho = dict(zip(E, x))
def mincut(G, P):
    V = list(G); best = 9e9
    for s in itertools.product((0, 1), repeat=len(V) - 1):
        c = dict(zip(V, (0,) + s)); best = min(best, sum(P[u] * P[v] for u, v in G.edges if c[u] == c[v]))
    return best
def circ(p, S): return nx.Graph([(i, (i + s) % p) for i in range(p) for s in S])
named = {'Petersen': nx.petersen_graph(), 'Wagner': circ(8, (3, 4)), 'Groetzsch': nx.mycielski_graph(4), 'C5': nx.cycle_graph(5), 'dodecahedron': nx.dodecahedral_graph(),
         'Andrasfai 11': circ(11, (4, 5)), 'C7': nx.cycle_graph(7), 'Moebius 12': circ(12, (5, 6)), 'K_{19/8}': circ(19, (8, 9)), 'C9': nx.cycle_graph(9)}
# folded 7-cube
Q = nx.Graph([(x, x ^ (1 << i)) for x in range(64) for i in range(6)] + [(x, x ^ 63) for x in range(64)]); named['folded 7-cube'] = Q
worst = {}
for name, G in named.items():
    K = odd_girth(G); T = 3 if len(G) > 30 else 12; b = 0
    for t in range(T):
        P = dict(zip(G, np.ones(len(G)) if t == 0 else rng.random(len(G)) ** rng.choice([1, 3, 6]))); S = sum(P.values()); x = cover(G, P) * K * K / S ** 2
        b = max(b, x)
        if K in (5, 7): assert x <= 1 + 1e-7, (name, x)
    print(name, 'odd girth', K, 'largest cover * K^2 / S^2 =', round(b, 4))
def rand(n, K):
    G = nx.empty_graph(n); E = list(itertools.combinations(range(n), 2)); rng.shuffle(E)
    for u, v in E[:int(len(E) * rng.random()) + 5]:
        G.add_edge(int(u), int(v))
        if odd_girth(G) < K: G.remove_edge(int(u), int(v))
    return G
cnt = 0; b = {5: 0, 7: 0}
for _ in range(150):
    K = int(rng.choice([5, 7])); G = rand(int(rng.integers(K + 1, 13)), K)
    if nx.is_bipartite(G): continue
    P = dict(zip(G, rng.random(len(G)) ** rng.choice([.3, 1, 3]))); x = cover(G, P) * K * K / sum(P.values()) ** 2; b[K] = max(b[K], x); assert x <= 1 + 1e-7; cnt += 1
    if nx.check_planarity(G)[0]: assert abs(mincut(G, P) - cover(G, P)) < 1e-7      # Guenin
print(cnt, 'random weighted graphs, largest quotients', b)
