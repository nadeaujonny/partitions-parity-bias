#!/usr/bin/env python3
"""
Cubic growth of the nonbacktracking Kemeny constants: lower-bound constant 1/324 (Li-Sun-Yang have 1/648).

Family T_{s,l}: two cliques K_s with distinguished vertices x (left) and y (right), joined by a path
x = v_0, v_1, ..., v_l = y in which every interior vertex v_i (1 <= i <= l-1) carries a triangle v_i t_i u_i.
Order n = 2s + 3(l - 1), size m = s(s-1) + 4l - 3. Admissible (simple, connected, min degree 2, not a cycle).

Checks (exact rational arithmetic unless stated):
 1. crossing probability: an attempt (arc x -> v_1) reaches y before returning to x with probability 2/(l+1);
 2. waiting time: after a failed attempt (arc v_1 -> x) the expected time until the next attempt arc
    x -> v_1 is s(s-1) + 1;
 3. hence, exactly as in Li-Sun-Yang Lemma 3.4 / Prop. 3.6 / Thm 3.7:
       E T_{L->R} >= F := (l-1)(s^2 - s + 1)/2,
       K_V,hit^nb >= 2 ((s-1)^2 / (2m))^2 F,   K_E^nb >= K_V,hit^nb - 1,
    and with s ~ n/3, l ~ n/9 both are >= (1/324 + o(1)) n^3;
 4. floating-point values of K_E^nb (trace formula) for T_{s,l} and for the paper's G_{s,l} at equal n.
Run: python3 nbk_cubic.py
"""
from fractions import Fraction as F
import itertools, sys
import numpy as np

def family_T(s, l):
    E = [(a, b) for a, b in itertools.combinations(range(s), 2)] + [(a, b) for a, b in itertools.combinations(range(s, 2 * s), 2)]
    x, y = 0, s
    v = [x] + list(range(2 * s, 2 * s + l - 1)) + [y]; nxt = 2 * s + l - 1
    for i in range(l): E.append((v[i], v[i + 1]))
    for i in range(1, l):
        t, u = nxt, nxt + 1; nxt += 2; E += [(v[i], t), (t, u), (u, v[i])]
    return nxt, E, x, y, v

def family_G(s, l):   # Li-Sun-Yang G_{s,l}: chain of l four-cycles
    E = [(a, b) for a, b in itertools.combinations(range(s), 2)] + [(a, b) for a, b in itertools.combinations(range(s, 2 * s), 2)]
    x = [0] + list(range(2 * s, 2 * s + l - 1)) + [s]; nxt = 2 * s + l - 1
    for i in range(l):
        a, b = nxt, nxt + 1; nxt += 2; E += [(x[i], a), (a, x[i + 1]), (x[i], b), (b, x[i + 1])]
    return nxt, E

def adjacency(n, E):
    adj = [[] for _ in range(n)]
    for a, b in E: adj[a].append(b); adj[b].append(a)
    return adj

def solve(A, b):
    n = len(A); M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]; pv = M[c][c]; M[c] = [z / pv for z in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]; M[r] = [a - f * bb for a, bb in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]

def crossing_probability(s, l):
    """exact P(reach y before x | start on arc x -> v_1); only the bridge matters (x, y absorbing)."""
    n, E, x, y, v = family_T(s, l); adj = adjacency(n, E)
    bridge = set(v[1:-1]) | {w for i in range(1, l) for w in adj[v[i]] if w not in (v[i - 1], v[i + 1])}
    arcs = [(a, b) for a in bridge | {x} for b in adj[a] if b in bridge]
    arcs = [(a, b) for (a, b) in arcs if b not in (x, y)]
    idx = {a: i for i, a in enumerate(arcs)}; N = len(arcs)
    A = [[F(int(i == j)) for j in range(N)] for i in range(N)]; rhs = [F(0)] * N
    for (a, b), i in idx.items():
        outs = [w for w in adj[b] if w != a]
        for w in outs:
            if w == y: rhs[i] += F(1, len(outs))
            elif w != x: A[i][idx[(b, w)]] -= F(1, len(outs))
    h = solve(A, rhs)
    return h[idx[(x, v[1])]] if v[1] != y else F(1)

def waiting_time(s, l):
    """exact expected time from arc (v_1 -> x) until the walk next uses arc (x -> v_1).
    Before that the walk stays in the left clique, so only the clique and x matter."""
    n, E, x, y, v = family_T(s, l); adj = adjacency(n, E)
    L = set(range(s))
    states = [(a, b) for a in L for b in adj[a] if b in L] + [(v[1], x)]
    idx = {a: i for i, a in enumerate(states)}; N = len(states)
    A = [[F(int(i == j)) for j in range(N)] for i in range(N)]; rhs = [F(1)] * N
    for (a, b), i in idx.items():
        outs = [w for w in adj[b] if w != a]
        for w in outs:
            if (b, w) == (x, v[1]): continue          # absorbed (this step is counted by rhs = 1)
            A[i][idx[(b, w)]] -= F(1, len(outs))
    h = solve(A, rhs)
    return h[idx[(v[1], x)]]

def K_E_float(n, E):
    adj = adjacency(n, E); arcs = [(a, b) for a in range(n) for b in adj[a]]
    idx = {a: i for i, a in enumerate(arcs)}; N = len(arcs); P = np.zeros((N, N))
    for (a, b), i in idx.items():
        outs = [w for w in adj[b] if w != a]
        for w in outs: P[i, idx[(b, w)]] += 1.0 / len(outs)
    return float(np.trace(np.linalg.inv(np.eye(N) - P + 1.0 / N)) - 1)

def main():
    print("1. crossing probability (exact):")
    for l in range(1, 9):
        p = crossing_probability(4, l); assert p == F(2, l + 1), (l, p)
    print("   P(success) = 2/(l+1) for l = 1..8")
    print("2. waiting time after a failure (exact):")
    for s in range(3, 9):
        w = waiting_time(s, 3); assert w == s * (s - 1) + 1, (s, w)
    print("   E_R = s(s-1) + 1 for s = 3..8")
    print("3. lower bound: K >= 2((s-1)^2/(2m))^2 (l-1)(s^2-s+1)/2 with n = 2s + 3(l-1)")
    for n in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        best = None
        for l in range(max(2, n // 9 - 50), n // 9 + 50):
            if (n - 3 * (l - 1)) % 2: continue
            s = (n - 3 * (l - 1)) // 2; m = s * (s - 1) + 4 * l - 3
            b = 2 * F((s - 1) ** 2, 2 * m) ** 2 * F((l - 1) * (s * s - s + 1), 2)
            if best is None or b > best: best = b
        print(f"   n = {n:>8d}: bound/n^3 = {float(best / n ** 3):.6f}   (1/324 = {1/324:.6f}; paper 1/648 = {1/648:.6f})")
    print("4. K_E^nb (floating point, trace formula) at comparable orders: new family T vs paper's G")
    for s, lT, lG in ((12, 4, 4), (18, 6, 6), (24, 8, 8), (30, 10, 10)):
        nT, ET, *_ = family_T(s, lT); nG, EG = family_G(s, lG)
        kT = K_E_float(nT, ET); kG = K_E_float(nG, EG)
        print(f"   s={s:2d}: T_(s,{lT}) n={nT:3d} K={kT:9.2f} K/n^3={kT / nT ** 3:.5f} | G_(s,{lG}) n={nG:3d} K={kG:9.2f} K/n^3={kG / nG ** 3:.5f}")
    print("ALL CHECKS PASSED")

if __name__ == "__main__":
    main()
