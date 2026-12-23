#!/usr/bin/env python3
"""c = 8, n >= 24: recomputes the winners from three families only, checks them against transition matrices, and matches the full scan's kernels."""
import sys, os, json, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import nbk_resist as R, nbk_c5 as N, networkx as nx
from fractions import Fraction as F
c = 8; fam = {k: R.Ker(v) for k, v in R.fams(c).items() if k in ("P1,1", "P1,2", "P2,2")}
scan = {"P1,1": [(0, 0), (0, 2), (0, 7), (1, 1), (1, 3), (1, 7), (2, 2), (2, 4), (3, 3), (3, 5), (4, 4), (4, 6), (5, 5), (6, 6), (7, 7)],
 "P1,2": [(0, 0), (0, 1), (0, 2), (1, 1), (1, 3), (2, 2), (2, 4), (3, 3), (3, 7), (4, 4), (4, 6), (5, 5), (5, 7), (6, 6), (7, 8), (8, 8)],
 "P2,2": [(0, 0), (0, 1), (0, 2), (1, 1), (1, 3), (2, 2), (2, 4), (3, 3), (4, 5), (4, 6), (3, 8), (5, 5), (6, 6), (7, 7), (7, 8), (8, 9), (9, 9)]}
def g(ker):
    G = nx.MultiGraph(); G.add_edges_from(ker); return G
for k in fam: assert nx.is_isomorphic(g(fam[k].ker), g(scan[k])), k
print("the three winning kernels of the scan are P1,1  P1,2  P2,2")
tab = {}; prev = None
for n in range(24, 2001):
    r = []
    for k, d in fam.items():
        o = d.climb(n + c - 1)
        if o: r.append((o[0], k, o[1]))
    v = max(r)[0]; m = n + c - 1; tab[n] = [str((v - m) / (2 * m)), [[k, l, d2] for x, k, l in r if x == v for d2 in [fam[k].ker]]]; key = [x[0] for x in tab[n][1]]
    if key != prev: print(f"  n = {n}: K = {tab[n][0]} {key} {tab[n][1][0][1]}"); prev = key
print("hash", hashlib.sha256("|".join(f"{n}:{tab[n][0]}" for n in tab).encode()).hexdigest())
w = 0; cnt = 0
for n in list(range(24, 40)) + [100, 159, 160, 161, 200, 264, 265, 266, 267, 300, 400]:
    for k, d in fam.items():
        o = d.climb(n + c - 1)
        if not o: continue
        nn, ed = N.graph(d.ker, o[1]); assert nn == n and len({tuple(sorted(e)) for e in ed}) == len(ed) == n + c - 1
        K = N.K_direct(nn, ed); m = n + c - 1; w = max(w, abs(K - float((o[0] - m) / (2 * m)))); cnt += 1
assert w < 1e-6; print(f"transition matrices agree on {cnt} graphs (largest difference {w:.1e})")
json.dump(tab, open("table8.json", "w"), separators=(",", ":"))
