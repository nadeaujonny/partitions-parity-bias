"""Checks for the theorem on lambda-edge-connected graphs in resistance-edge-connectivity.pdf. Needs networkx and numpy.
1. The steps of the proof of the interval inequality, at random rational points (exact arithmetic).
2. R <= (h-1)/c on all graphs with at most 7 vertices, c = c(edge-connectivity).
3. Edge-connectivity of the extremal chains: lambda edge-disjoint paths between consecutive vertices inside a window.
4. K, relaxation time and hitting time of the extremal families."""
from fractions import Fraction as Q
import random, numpy as np, networkx as nx
from connectivity_lib import resistance, stats
def c_of(lam):
    seq = [l for l in range(1, lam+1) for _ in range(l)]; return sum(seq[:lam])
print("c =", [c_of(l) for l in range(1, 11)])

def isotonic(v):
    """blocks of the isotonic regression (pool adjacent violators): list of [start, length, mean]"""
    B = []
    for i, t in enumerate(v):
        B.append([i, 1, t])
        while len(B) > 1 and B[-2][2] >= B[-1][2]:
            s, n, m = B.pop(); s0, n0, m0 = B.pop(); B.append([s0, n0+n, (n0*m0+n*m)/(n0+n)])
    return B
pos = lambda t: t if t > 0 else Q(0)
random.seed(5); cnt = 0
for _ in range(3000):
    M = random.randint(2, 11); q = random.randint(1, 5); mode = random.random()
    x = [Q(0)]
    for _ in range(M): x.append(x[-1] + (Q(0) if random.random() < mode*.7 else Q(random.randint(0, 40), random.choice((8, 10, 12)))))
    zeta = [x[a]-Q(a, 2) for a in range(M+1)]; B = isotonic(zeta); z = [None]*(M+1)
    for s, n, m in B:
        for a in range(s, s+n): z[a] = m
        assert all(sum(zeta[s:s+k]) >= k*m for k in range(1, n+1))                       # prefix means of a block
    assert all(z[a] <= z[a+1] for a in range(M)) and z[M] >= zeta[M] and z[0] <= zeta[0]
    for i in range(len(B)):
        for j in range(i+1, len(B)):                                                      # inequality for two blocks
            A, C = B[i], B[j]; u = C[2]-A[2]
            lhs = sum(pos(2*q-(x[b]-x[a])**2/u) for a in range(A[0], A[0]+A[1]) for b in range(C[0], C[0]+C[1]))
            rhs = sum(pos(Q(2*q-2*(b-a))) for a in range(A[0], A[0]+A[1]) for b in range(C[0], C[0]+C[1]))
            assert lhs <= rhs; cnt += 1
    tot = sum(pos(2*q*(z[b]-z[a])-(x[b]-x[a])**2) for a in range(M+1) for b in range(a+1, M+1))
    assert tot <= Q(q*(q*q-1), 3)*(z[M]-z[0])                                             # sum over all pairs
print("proof steps tested at 3000 random configurations,", cnt, "pairs of blocks")

best = {}
for G in nx.graph_atlas_g():
    h = G.number_of_nodes()
    if h < 2 or not nx.is_connected(G): continue
    lam = nx.edge_connectivity(G); r = resistance(nx.to_numpy_array(G)).max()*c_of(lam)/(h-1); n, m = best.get(lam, (0, 0)); best[lam] = (n+1, max(m, r))
    assert r <= 1+1e-9
print("graphs with 2 to 7 vertices: {edge-connectivity: (number, largest c*R/(h-1))}", {k: (n, round(m, 4)) for k, (n, m) in sorted(best.items())})

# extremal chains: edges i -> i+l for the listed pairs (residue i mod p, length l)
chains = {1: (1, [(0, 1)]), 2: (2, [(0, 1), (1, 1), (0, 2)]), 3: (1, [(0, 1), (0, 2)]),
          4: (3, [(i, l) for i in range(3) for l in (1, 2)]+[(0, 3)]),
          5: (4, [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3)]),
          6: (1, [(0, 1), (0, 2), (0, 3)])}
potential = {5: lambda i: 4*(i//4)+(0, 1.5, 1.5, 3)[i % 4]}
for lam, (p, S) in chains.items():
    f = potential.get(lam, lambda i: i); P = max(p, 1)
    energy = sum((f(i+l)-f(i))**2 for i, l in S); net = [sum((f(i+l)-f(i))*((i % p == t)-((i+l) % p == t)) for i, l in S) for t in range(p)]
    w = 9; flows = []
    for i in range(w+1, w+1+p):
        G = nx.Graph(); G.add_edges_from((a, a+l) for a in range(i-w, i+w+2) for t, l in S if a % p == t and a+l <= i+w+1)
        nx.set_edge_attributes(G, 1, "capacity"); flows.append(nx.maximum_flow_value(G, i, i+1))
    print("lambda", lam, "period", p, "energy per vertex", energy/p, "= c:", energy == c_of(lam)*p, "net currents", net, "edge-disjoint paths between consecutive vertices", flows)
    assert min(flows) >= lam and energy == c_of(lam)*p and not any(net)

def family(a, L, b, lam):
    """K_a and K_b joined by L chain vertices; the chain continues into the cliques"""
    p, S = chains[lam]; n = a+L+b; A = np.zeros((n, n)); A[:a, :a] = 1; A[n-b:, n-b:] = 1
    for i in range(n):
        for t, l in S:
            if i % p == t and i+l < n and i+l >= a and i < n-b: A[i, i+l] = A[i+l, i] = 1
    np.fill_diagonal(A, 0); return A
for lam in chains: assert nx.edge_connectivity(nx.from_numpy_array(family(12, 30, 12, lam))) == lam
for n in (600, 1800):
    for lam in chains:
        L = n//3; a = (n-L)//2; c = c_of(lam); K, t, _ = stats(family(a, L, n-L-a, lam)); H = stats(family(n-L-9, L, 9, lam))[2]
        print(n, "lambda", lam, "ratios to n^3/(54c), n^3/(54c), 4n^3/(27c):", *(round(q, 4) for q in (K*54*c/n**3, t*54*c/n**3, H*27*c/4/n**3)))

for lam, (p, S) in chains.items():                           # the graphs in the proof of Theorem 2
    for h in (60, 61, 62, 63, 120):
        G = nx.Graph(); G.add_nodes_from(range(h)); G.add_edges_from((i, i+l) for i in range(h) for t, l in S if i % p == t and i+l < h)
        for B in (range(20), range(h-20, h)): G.add_edges_from((i, j) for i in B for j in B if i < j)
        assert nx.edge_connectivity(G) == lam; R = resistance(nx.to_numpy_array(G, nodelist=range(h))).max()
        assert R <= (h-1)/c_of(lam); 
    print("lambda", lam, "h", h, "largest resistance", round(R, 4), "h/c - R =", round(h/c_of(lam)-R, 4))

# lambda = 7: period 8, consecutive gaps of the potential 1, 0, 2, 0, 1, 2, 0, 2; energy 20 per vertex (the bound has 18)
gaps = (1, 0, 2, 0, 1, 2, 0, 2); S7 = [(i, l) for i in range(8) for l in (1, 2, 3)]+[(0, 4), (1, 4), (3, 4), (6, 4)]
pot = [0]
for i in range(200): pot.append(pot[-1]+gaps[i % 8])
print("lambda 7: energy per vertex", sum((pot[i+l]-pot[i])**2 for i, l in S7)/8, "net currents", [sum((pot[i+l]-pot[i])*((i % 8 == t)-((i+l) % 8 == t)) for i, l in S7) for t in range(8)])
G = nx.Graph(); G.add_edges_from((i, i+l) for i in range(96) for t, l in S7 if i % 8 == t and i+l < 96)
for B in (range(20), range(76, 96)): G.add_edges_from((i, j) for i in B for j in B if i < j)
print("lambda 7, order 96: edge-connectivity", nx.edge_connectivity(G))
