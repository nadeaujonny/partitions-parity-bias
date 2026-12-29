"""Checks for the sharpness example (exact) and for the theorems on monotone functions (numpy, scipy)."""
import itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog

def cut(g, S): return sum(w for (u, v), w in g.items() if (S >> u ^ S >> v) & 1)
def side(tree, e):
    S = {e[1]}; grow = True
    while grow:
        grow = False
        for a, b in tree:
            if (a, b) != e and (a in S) != (b in S): S |= {a, b}; grow = True
    return sum(1 << i for i in S)
def trace(G, H): return sum(cut(H, side(G, e)) / w for e, w in G.items())       # tr(L_G^+ L_H) for a tree G
for eps in (Fr(1, 3), Fr(1, 10), Fr(1, 100), Fr(1, 1000)):
    for n in range(3, 12):
        G = {(k - 1, k): eps ** (k - 1) for k in range(1, n)}
        H = {(0, 1): Fr(1), **{(k - 2, k): eps ** (k - 1) for k in range(2, n)}}
        for S in range(1, 2 ** n - 1): assert 1 - eps <= cut(H, S) / cut(G, S) <= 1 / (1 - eps)
        a, b = trace(G, H), trace(H, G)
        assert a == n - 1 + (n - 2) * eps and b >= a
        if n == 3: assert a == b == 2 + eps
    print(f"eps = {eps}: all cuts, n = 3..11; n = 11: mean / (2(alpha - 1)) = {float((a + b - 20) / 10 / (2 * eps / (1 - eps))):.4f}")

rg = np.random.default_rng(1)
def setup(n):
    E = list(itertools.combinations(range(n), 2))
    return E, np.array([[(k >> u ^ k >> v) & 1 for u, v in E] for k in range(1, 2 ** (n - 1))], float)
def lap(n, E, w):
    L = np.zeros((n, n))
    for (u, v), y in zip(E, w): L[u, v] -= y; L[v, u] -= y; L[u, u] += y; L[v, v] += y
    return L
mu = lambda L: np.linalg.eigvalsh(L)[1:]
for s in (-3, -1, -.1):                                          # powers s < 0
    e = 1e-3; P = [(0, 1), (1, 2), (0, 2)]
    assert (mu(lap(3, P, [1 - e, 1 - e, e])) ** s).sum() < (mu(lap(3, P, [1, 1, 0])) ** s).sum()
for s, m in ((1.5, 40), (2, 10), (3, 6)):                          # powers s > 1
    E = [(a, 2 + i) for a in (0, 1) for i in range(m)]
    assert (mu(lap(m + 2, E, [1 / m] * (2 * m))) ** s).sum() < 2 ** s
print("counterexamples for s < 0 and s > 1")

d1 = {"1/(1-exp(-x))": lambda x: 1 / (1 - np.exp(-x)), "1/(1-exp(-x)/2)": lambda x: 1 / (1 - .5 * np.exp(-x)), "x^(-.3)": lambda x: x ** -.3,
      "1/(x+1-exp(-3x))": lambda x: 1 / (x + 1 - np.exp(-3 * x)), "1+exp(-x)": lambda x: 1 + np.exp(-x), "control exp(-x)": lambda x: np.exp(-x)}
fs = {"log(e^x-1)": lambda x: x + np.log(-np.expm1(-x)), "log(e^x-1/2)": lambda x: x + np.log(1 - .5 * np.exp(-x)), "x^.7": lambda x: x ** .7, "x+1-exp(-x)": lambda x: x - np.expm1(-x)}
bad = dict.fromkeys(d1, 0); low = dict.fromkeys(fs, 9.)
for t in range(1500):
    n = int(rg.integers(3, 7)); E, M = setup(n); g = rg.exponential(size=len(E)) ** rg.choice([1, 3]); w, U = np.linalg.eigh(lap(n, E, g))
    if t < 300:
        for k, f in d1.items():
            A = (U * np.r_[0, f(w[1:])]) @ U.T; d = np.array([A[u, u] + A[v, v] - 2 * A[u, v] for u, v in E])
            bad[k] += linprog(np.ones(len(M)), A_eq=M.T, b_eq=d / d.max(), bounds=(0, None), method="highs").status != 0
    h = linprog(-rg.exponential(size=len(E)) ** 2, A_ub=M, b_ub=M @ g, bounds=(0, None), method="highs").x      # extreme H below G
    h = .999 * h / max(1, (M @ h / (M @ g)).max()) + .001 * g
    for k, f in fs.items(): low[k] = min(low[k], f(w[1:]).sum() - f(mu(lap(n, E, h))).sum())
print("not an l1-metric, of 300:", bad); assert all(v == 0 for k, v in bad.items() if "control" not in k) and bad["control exp(-x)"] > 0
print("smallest difference G - H:", {k: float(f"{v:.2e}") for k, v in low.items()}); assert min(low.values()) > -1e-9
