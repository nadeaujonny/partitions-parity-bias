#!/usr/bin/env python3
"""
For every c >= 4 and every chain of k = c - 4 spacers (L: a vertex carrying a cycle; T: two vertices joined by two parallel
paths) between two cherries, the leading constant is at least (6c + 55)/12, with equality on the four cherry cycles.
Run: python3 nbk_chain_constant.py   (sympy; under a minute)

 1. Each spacer, entered from one side, is left on the far side with probability 2/3 and on the near side with probability 1/3.
 2. Spacers in series: (1 - p)/p adds up, so k spacers are crossed with probability p_k = 2/(k + 2), whatever the word in L, T.
 3. Watching the walk only when it enters one of the four long cycles gives an 8-state chain depending on p_k alone, hence the
    quadratic form of 2mK in the four long lengths. It is computed symbolically in k.
 4. Cross-check: the same 4 x 4 form from the full kernel (exact rationals), for every word in L, T with c = 4..8.
"""
import itertools, sys, os
import sympy as sp
from fractions import Fraction as F
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbk_c5 import quad
k = sp.symbols("k", nonnegative=True)
h = sp.Rational(1, 2)

# 1. spacer L: at the degree-4 vertex, arriving from the left: right 1/3, round the cycle 2/3; arriving from the cycle: left, right, round again 1/3 each
x, y = sp.symbols("x y")
s = sp.solve([x - (sp.Rational(1, 3) + sp.Rational(2, 3) * y), y - (sp.Rational(1, 3) + y / 3)], [x, y]); assert s[x] == sp.Rational(2, 3)
# spacer T: arriving at u from the left the walk must go to v; at v: out right 1/2, back to u 1/2; at u (from v): out left 1/2, back to v 1/2
s = sp.solve([x - (h + h * y), y - h * x], [x, y]); assert s[x] == sp.Rational(2, 3)
# 2. series law for two symmetric obstacles with crossing probabilities p, q: crossing = pq/(1 - (1-p)(1-q))
p, q = sp.symbols("p q"); pq = p * q / (1 - (1 - p) * (1 - q)); assert sp.simplify((1 - pq) / pq - (1 - p) / p - (1 - q) / q) == 0
P = 2 / (k + 2)      # (1-P)/P = k * (1/3)/(2/3) = k/2
assert sp.simplify((1 - P) / P - k / 2) == 0
print("1-2. both spacers cross with probability 2/3; k in series with probability 2/(k+2)")

# 3. states: (cycle i, orientation); cycles 0,1 at one centre, 2,3 at the other
S = [(i, o) for i in range(4) for o in (0, 1)]
def step(a, b):
    (i, o), (j, r) = a, b; sib = i ^ 1; v = sp.Integer(0)
    if a == b: v += h                                       # once round, the walk repeats the cycle (same direction) or leaves, 1/2 each
    if j == sib: v += h * h * h                             # leaves, then 1/2 to the sibling cycle, 1/2 per direction
    if j // 2 == i // 2: v += h * h * (1 - P) * h * h       # enters the chain and comes back: either cycle, either direction
    else: v += h * h * P * h * h                            # crosses the chain
    return v
T = sp.Matrix(8, 8, lambda a, b: step(S[a], S[b])); assert all(sp.simplify(sum(T.row(a)) - 1) == 0 for a in range(8))
A = sp.zeros(4, 4)
for a in range(8): A[S[a][0], S[a][0]] += h
for Y in range(1, 8):
    R = [a for a in range(8) if a != Y]; M = sp.eye(7) - T.extract(R, R).T
    N = DomainMatrix.from_Matrix(M).convert_to(QQ.frac_field(k)).inv().to_Matrix()[:, 0]      # state 0 is R[0]
    for z, Z in enumerate(R):
        v = sp.simplify(N[z]) / 2; A[S[Y][0], S[Z][0]] += v; A[S[Z][0], S[Y][0]] += v
A = A.applyfunc(sp.simplify); print("3. form in the four long lengths:", A.tolist())
one = sp.ones(4, 1); val = sp.factor(sp.simplify((one.T * A * one)[0] / 16)); c = sp.symbols("c")
assert sp.simplify(val.subs(k, c - 4) - (6 * c + 55) / sp.Integer(12)) == 0; print("   value at equal lengths 1/4:", val, "= (6c+55)/12")
ev = {sp.factor(e) for e in (A[0, 0] - A[0, 1], A[0, 0] + A[0, 1] - A[0, 2] - A[0, 3])}; print("   eigenvalues on sum-zero vectors:", ev)
assert A[0, 2] == A[0, 3] == A[1, 2] == A[1, 3] and A[0, 0] == A[2, 2] == A[1, 1] == A[3, 3] and A[0, 1] == A[2, 3]
assert all(sp.simplify(e.subs(k, 0)) < 0 and sp.simplify(sp.diff(e, k)) <= 0 for e in ev); print("   both negative for every k >= 0: equal lengths are optimal among the four cycles")

# 4. full kernels
def chain(word):
    ed = []; n = 0
    def new():
        nonlocal n; n += 1; return n - 1
    def cherry():
        c0 = new()
        for _ in range(2): a = new(); ed.append((a, a, 1)); ed.append((a, c0, 0))
        return c0
    cur = cherry()
    for w in word:
        if w == "L": v = new(); ed.extend([(cur, v, 0), (v, v, 0)]); cur = v
        else: u, v = new(), new(); ed.extend([(cur, u, 0), (u, v, 0), (u, v, 0)]); cur = v
    ed.append((cur, cherry(), 0)); return [(min(a, b), max(a, b)) for a, b, _ in ed], [i for i, e in enumerate(ed) if e[2]]
tot = 0
for K in range(5):
    want = A.subs(k, K)
    for word in itertools.product("LT", repeat=K):
        ker, g = chain(word); B = quad(ker); tot += 1
        assert all(F(int(want[i, j].p), int(want[i, j].q)) == B[g[i]][g[j]] for i in range(4) for j in range(4)), word
print(f"4. agrees exactly with the full kernel for all {tot} words with c = 4..8\nALL CHECKS PASSED")
