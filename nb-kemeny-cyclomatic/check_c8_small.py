#!/usr/bin/env python3
"""c = 8, n = 6..23: the winners of the full scan (c8_small.json) rebuilt as graphs. K from transition matrices; exhaustive check over ALL
graphs for n = 6, 7; annealing directly over simple graphs with n + 7 edges, min degree >= 2, for n = 8..23 (tries to beat the winners)."""
import sys, os, json, itertools, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, nbk_c5 as N, nbk_resist as R
from fractions import Fraction as F
T = json.load(open("c8_small.json")); w = 0
for n, (K, ker, l) in T.items():
    n = int(n); ker = [tuple(e) for e in ker]; nn, ed = N.graph(ker, l); s = {tuple(sorted(e)) for e in ed}
    assert nn == n and len(s) == len(ed) == n + 7; w = max(w, abs(N.K_direct(nn, ed) - float(F(K))))
    k = R.Ker(ker); m = n + 7; assert (k.val(l) - m) / (2 * m) == F(K)
print(f"18 winners rebuilt: exact form agrees, transition matrices agree to {w:.1e}")
def K(n, ed):
    """float K_E by the trace, vectorized; None if disconnected or min degree < 2"""
    a = np.array(ed); d = np.bincount(a.ravel(), minlength=n)
    if d.min() < 2: return None
    t = np.r_[a[:, 0], a[:, 1]]; h = np.r_[a[:, 1], a[:, 0]]; M = len(t); E = len(ed); rev = np.r_[np.arange(E, M), np.arange(E)]
    P = (h[:, None] == t[None, :]).astype(float); P[np.arange(M), rev] = 0; P /= P.sum(1, keepdims=True)
    A = np.eye(M) - P + 1 / M
    try: X = np.linalg.inv(A)
    except np.linalg.LinAlgError: return None
    v = np.trace(X) - 1; adj = {i: set() for i in range(n)}
    for x, y in ed: adj[x].add(y); adj[y].add(x)
    s = {0}; q = [0]
    while q:
        for y in adj[q.pop()]:
            if y not in s: s.add(y); q.append(y)
    return v if len(s) == n else None
for n in (6, 7):
    al = list(itertools.combinations(range(n), 2)); b = 0; c = 0
    for ed in itertools.combinations(al, n + 7):
        d = [0] * n
        for x, y in ed: d[x] += 1; d[y] += 1
        if min(d) < 2 or d != sorted(d): continue
        v = K(n, ed)
        if v is not None: c += 1; b = max(b, v)
    print(f"n = {n}: {c} graphs (degrees sorted), maximum {b:.9f}, scan {float(F(T[str(n)][0])):.9f}"); assert abs(b - float(F(T[str(n)][0]))) < 1e-7
random.seed(3); hit = []
for n in range(8, 24):
    tgt = float(F(T[str(n)][0])); best = 0; al = list(itertools.combinations(range(n), 2))
    for run in range(4):
        while True:
            o = list(range(n)); random.shuffle(o); ed = {tuple(sorted((o[i], o[(i + 1) % n]))) for i in range(n)}
            while len(ed) < n + 7: ed.add(random.choice(al))
            cur = K(n, sorted(ed))
            if cur: break
        IT = 9000
        for it in range(IT):
            t = .06 * tgt * (.01 ** (it / IT)); e2 = set(ed); r = random.random()
            x = random.choice(sorted(e2)); e2.discard(x)
            if r < .6: u = random.choice(x); z = random.randrange(n); y = tuple(sorted((u, z)))
            else: y = random.choice(al)
            if y[0] == y[1] or y in e2: continue
            e2.add(y); v = K(n, sorted(e2))
            if v and (v >= cur or random.random() < math.exp((v - cur) / t)): cur = v; ed = e2; best = max(best, v)
    assert best <= tgt + 1e-7, (n, best, tgt); hit.append(n) if best > tgt - 1e-7 else None
    print(f"n = {n}: best found {best:.6f}, scan {tgt:.6f}", flush=True)
print("annealing never beat the scan; it reached the same maximum at n =", hit)
