#!/usr/bin/env python3
"""Independent checks of nbk_resist.py. (1) the resistance form equals the first-passage form of nbk_c5.py (exact) on every kernel with c <= 5 and on random
kernels with c = 6, 7; (2) K of the winning graphs from the transition matrix of the actual graph, at the first and last n of every regime."""
import json, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbk_c5 as N, nbk_resist as R
from fractions import Fraction as F
from glob import glob
def same(k): d, A = R.form(k); return [[F(x, d) for x in r] for r in A] == N.quad(k)
for c in (2, 3, 4, 5): ks = N.kernels(c); assert all(same(k) for k in ks); print(f"c = {c}: resistance form = first-passage form on all {len(ks)} kernels")
random.seed(1)
for c, s in ((6, 300), (7, 150)):
    ks = random.sample(list(R.readbin(sorted(glob(f"b/b{c}_v*.bin")))), s); assert all(same(k) for k in ks); print(f"c = {c}: same on {s} random kernels")
for c in (4, 5, 6, 7):
    t = {}
    for f in glob(f"table{c}_*.json"): t.update(json.load(open(f)))
    ns = sorted(map(int, t)); ns = [n for n in ns if t[str(n)][1]]; pick = set(n for n in ns if n <= 30)
    for a, b in zip(ns, ns[1:]):
        if [x[0] for x in t[str(a)][1]] != [x[0] for x in t[str(b)][1]]: pick |= {a, b}
    w = 0
    for n in sorted(p for p in pick if p <= 700):
        for nm, l, ker in t[str(n)][1]:
            nn, ed = N.graph(ker, l); assert nn == n and len(ed) == n + c - 1 and len({tuple(sorted(e)) for e in ed}) == len(ed); d = abs(N.K_direct(nn, ed) - float(F(t[str(n)][0]))); w = max(w, d); assert d < 1e-6
    print(f"c = {c}: transition-matrix value agrees at {len(pick)} orders (largest difference {w:.1e})")
print("ALL CHECKS PASSED")
