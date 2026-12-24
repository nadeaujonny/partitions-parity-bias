"""Checks for the theorem on 3-edge-connected graphs in kemeny-barbell.pdf.
1. Exact proof of the local inequality F >= 0 (rational arithmetic): on each of the 8 regions F is a quadratic
   polynomial; its homogenised matrix is positive semidefinite (all pivots > 0; on the main region after the shift to 1).
2. R <= (h+3)/5 on all 3-edge-connected graphs with at most 7 vertices.
3. The extremal graphs (two cliques joined by the square of a path): K, relaxation time, hitting time.
4. Prefix cuts and edge-connectivity of the analogous graphs for 4 and 6 (conjecture only)."""
from fractions import Fraction as Q
import itertools, random, numpy as np, networkx as nx
def lin(*c): return [Q(x) for x in c]                       # linear form in (1, u-1, v-1, x-1, w-1, z-1)
one = lin(1,0,0,0,0,0)
g = [[Q(1) if j in (0, k) else Q(0) for j in range(6)] for k in range(1, 6)]; u, v, x, w, z = g
add = lambda *fs: [sum(t) for t in zip(*fs)]
mul = lambda c, f: [Q(c)*a for a in f]
sub = lambda f, *gs: add(f, *[mul(-1, h) for h in gs])
def prod(c, p, q): return [[Q(c)*(p[i]*q[j]+p[j]*q[i])/2 for j in range(6)] for i in range(6)]
def total(ms): return [[sum(m[i][j] for m in ms) for j in range(6)] for i in range(6)]
H = Q(1, 2); S = Q(7, 10)
def h(win, r, l, sign):                                      # the function h on a window, r and l say which positive parts are active
    a, b, c, d = win; A, B, C, D = (sub(t, one) for t in win)
    t = [prod(H, A, A), prod(H, A, B), prod(-H, C, D), prod(-H, D, D), prod(S, B, B), prod(-S, C, C)]
    if r: t.append(prod(H, c, sub(d, a, b)))
    if l: t.append(prod(-H, b, sub(a, c, d)))
    return [[[sign*e for e in row] for row in m] for m in t]
def pivots(M):
    M = [r[:] for r in M]; out = []
    for k in range(len(M)):
        p = M[k][k]; out.append(p)
        if p <= 0: return out
        for i in range(k+1, len(M)):
            f = M[i][k]/p
            for j in range(len(M)): M[i][j] -= f*M[k][j]
    return out
forms = {}
for a, b, c, d in itertools.product((0, 1), repeat=4):       # a: w>u+v, b: v>w+z, c: u>x+w, d: z>v+x
    if a+b > 1 or a+c > 1 or b+d > 1: continue                # impossible for nonnegative gaps (up to boundaries)
    X = sub(x, one); L = sub(add(v, x), mul(2, one)); R = sub(add(x, w), mul(2, one))
    t = [prod(1, X, X), prod(H, L, L), prod(H, R, R)]
    if a: t.append(prod(-1, x, sub(w, u, v)))
    if b: t.append(prod(-1, x, sub(v, w, z)))
    M = total(t + h((u, v, x, w), a, c, 1) + h((v, x, w, z), d, b, -1)); forms[a, b, c, d] = M
    if not (a or b or c or d):
        assert all(e == 0 for e in M[0]); P = pivots([r[1:] for r in M[1:]])
    else: P = pivots(M)
    print("region", (a, b, c, d), "pivots", [str(round(float(p), 4)) for p in P], "OK" if min(P) > 0 else "FAIL"); assert min(P) > 0
pos = lambda t: max(t, 0)
def hh(a, b, c, d):
    A, B, C, D = a-1, b-1, c-1, d-1
    return H*(A*A+A*B-C*D-D*D)+S*(B*B-C*C)+H*c*pos(d-a-b)-H*b*pos(a-c-d)
def F(a, b, c, d, e): return (c-1)**2+H*(b+c-2)**2+H*(c+d-2)**2-c*pos(d-a-b)-c*pos(b-d-e)+hh(a, b, c, d)-hh(b, c, d, e)
random.seed(1)
for _ in range(20000):                                       # the matrices really are F, and F >= 0
    p = [Q(random.choice((0, 1, 2, 3, 5, 8, 13)), random.choice((1, 2, 3, 4))) for _ in range(5)]
    r = (int(p[3] > p[0]+p[1]), int(p[1] > p[3]+p[4]), int(p[0] > p[2]+p[3]), int(p[4] > p[1]+p[2]))
    y = [Q(1)]+[t-1 for t in p]; M = forms[r]; val = sum(M[i][j]*y[i]*y[j] for i in range(6) for j in range(6))
    assert val == F(*p) >= 0
    # sum of the three shortest intervals of consecutive gaps that contain the middle gap
    a, b, c, d, e = p; three = sorted([c, b+c, c+d, a+b+c, b+c+d, c+d+e])[:3]
    assert sum(three) == 3*c+b+d-pos(d-a-b)-pos(b-d-e)
print("identity and sign tested at 20000 rational points")

from connectivity_lib import resistance, stats
best = 0; cnt = 0
for G in nx.graph_atlas_g():
    n = G.number_of_nodes()
    if n >= 4 and nx.is_connected(G) and nx.edge_connectivity(G) >= 3:
        cnt += 1; best = max(best, 5*resistance(nx.to_numpy_array(G)).max()/(n+3))
print(cnt, "3-edge-connected graphs with at most 7 vertices, largest 5R/(h+3) =", round(best, 4))

def power(a, N, b, lam):
    """two cliques joined by N path vertices; edges p_i p_j with j-i <= r, plus some of length r+1; prefix cuts have lam edges"""
    r = 1
    while (r+1)*(r+2)//2 <= lam: r += 1
    s = lam-r*(r+1)//2; n = a+N+b; A = np.zeros((n, n)); A[:a, :a] = 1; A[n-b:, n-b:] = 1
    for i in range(n):
        for l in range(1, r+2):
            j = i+l
            if j < n and j >= a and i < n-b and (l <= r or i % (r+1) < s): A[i, j] = A[j, i] = 1
    np.fill_diagonal(A, 0); return A
c = {1: 1, 2: 3, 3: 5, 4: 8, 6: 14}
for lam in c:
    A = power(12, 30, 12, lam); print("lambda", lam, "edge-connectivity of the graph with 54 vertices:", nx.edge_connectivity(nx.from_numpy_array(A)))
for n in (600, 1200, 1800):
    for lam in (3, 4, 6):
        N = n//3; a = (n-N)//2; K, t, _ = stats(power(a, N, n-N-a, lam)); hit = stats(power(n-N-8, N, 8, lam))[2]
        print(n, "lambda", lam, "ratios to the leading terms:", *(round(q, 4) for q in (K*54*c[lam]/n**3, t*54*c[lam]/n**3, hit*27*c[lam]/4/n**3)))

# 5. Edge-connectivity 5: period-4 pattern with potentials 0, 3/2, 3/2, 3 (then + 4)
S5 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4), (3, 5), (3, 6))
pot = lambda i: 4*(i//4) + (0, 1.5, 1.5, 3)[i % 4]
print("lambda 5: energy per period", sum((pot(j)-pot(i))**2 for i, j in S5), "(16/44 resistance per 4 vertices), net current at the vertices",
      [sum((pot(j)-pot(i))*((i % 4 == t)-(j % 4 == t)) for i, j in S5) for t in range(4)],
      "edges over the 4 gaps", [sum(sum(q % 4 == t for q in range(i, j)) for i, j in S5) for t in range(4)])
def five(a, L, b):
    n = a+4*L+b; A = np.zeros((n, n)); A[:a, :a] = 1; A[n-b:, n-b:] = 1
    for k in range(-2, L+2):
        for i, j in S5:
            p, q = a+4*k+i, a+4*k+j
            if q >= a and p < n-b and p >= 0 and q < n: A[p, q] = A[q, p] = 1
    np.fill_diagonal(A, 0); return A
print("lambda 5, order 56: edge-connectivity", nx.edge_connectivity(nx.from_numpy_array(five(12, 8, 12))))
for n in (600, 1200, 1800):
    L = n//12; a = (n-4*L)//2; K, t, _ = stats(five(a, L, n-4*L-a))
    print(n, "lambda 5 ratios to the leading terms:", round(K*54*11/n**3, 4), round(t*54*11/n**3, 4))
