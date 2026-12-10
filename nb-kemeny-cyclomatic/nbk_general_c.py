#!/usr/bin/env python3
"""
General cyclomatic number c: leading constants (alpha = lim 2mK/m^2 along the best length profile of a kernel)
of two families, in exact arithmetic.

  cycle star S_c          : centre + c pendant cycles.  alpha = 2(4 - 7/(2c) + 2/c^2) < 8  (from the star formula)
  spaced dumbbell D_c     : two "cherries" (a centre with two pendant cycles) joined by a path whose c - 4
                            interior vertices each carry one short cycle. Only the four cherry cycles grow.
                            alpha >= (6c + 55)/12   (computed exactly here for c = 4..10; equality is the max over
                            profiles supported on the four long cycles)

So for every 4 <= c <= 10 the spaced dumbbells beat every cycle star for all large n, by a margin that grows
with c. c = 4: D_4 is the H-tree (see nbk_c4.py: the maximizer for n = 522 and every n >= 524). c = 5: D_5 is
the leading-order winner among all 1,076 kernels (nbk_c5_alpha.py; the alpha-tie with a theta-spacer kernel is
broken at second order: the continuous maxima differ by m/3 - 63/4 in favour of D_5).
Run: python3 nbk_general_c.py   (seconds)
"""
import itertools, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nbk_c3 import kernel_quadratic, sym_matrix, solve_or_none
from nbk_c4 import KernelInt

def restricted_max(ker, support):
    q, l = kernel_quadratic(ker); A = sym_matrix(q, len(ker)); best = None
    for r in range(1, len(support) + 1):
        for S in itertools.combinations(support, r):
            k = len(S)
            M = [[A[S[i]][S[j]] for j in range(k)] + [F(-1)] for i in range(k)] + [[F(1)] * k + [F(0)]]
            sol = solve_or_none(M, [F(0)] * k + [F(1)])
            if sol and all(x > 0 for x in sol[:k]) and (best is None or sol[k] > best): best = sol[k]
    return best

def dumbbell(c):
    k = c - 4
    ker = [(0, 2), (0, 3), (1, 4), (1, 5), (2, 2), (3, 3), (4, 4), (5, 5)]
    path = [0] + list(range(6, 6 + k)) + [1]
    ker += [tuple(sorted((path[i], path[i + 1]))) for i in range(len(path) - 1)] + [(v, v) for v in range(6, 6 + k)]
    return ker, [ker.index((v, v)) for v in (2, 3, 4, 5)]

def main():
    print(" c   spaced dumbbell alpha >=   (6c+55)/12   cycle star alpha      ratio")
    for c in range(4, 11):
        ker, LL = dumbbell(c); a = restricted_max(ker, LL); s = 2 * (4 - F(7, 2 * c) + F(2, c * c))
        assert a == F(6 * c + 55, 12) and a > s
        print(f"{c:2d}   {str(a):>10s} = {float(a):.4f}     {str(F(6 * c + 55, 12)):>8s}     {str(s):>8s} = {float(s):.4f}   {float(a / s):.4f}")
    # c = 5 second-order: theta-spacer kernel A vs looped-middle kernel B (= D_5); constrained continuous maxima
    KA = [(0, 6), (0, 7), (0, 7), (1, 4), (1, 5), (1, 7), (2, 2), (2, 6), (3, 3), (3, 6), (4, 4), (5, 5)]
    KB = [(0, 0), (0, 5), (0, 6), (1, 1), (1, 6), (2, 2), (2, 6), (3, 3), (3, 5), (4, 4), (4, 5)]
    poly = {}
    for name, ker in (("A", KA), ("B", KB)):
        q, l = kernel_quadratic(ker); ki = KernelInt(dict(ker=ker, quad=q, lin=l))
        ys = {m: ki.zcon(m - len(ki.red))[0] for m in (1000, 1004, 1008, 1012, 2000)}
        a = (ys[1008] - 2 * ys[1004] + ys[1000]) / 32; b = (ys[1004] - ys[1000]) / 4 - a * 2004; c0 = ys[1000] - a * 10 ** 6 - b * 1000
        assert all(ys[m] == a * m * m + b * m + c0 for m in (1012, 2000))
        poly[name] = (a, b, c0)
        print(f"c = 5, kernel {name}: constrained continuous max of 2mK = {a} m^2 + {b} m + {c0}  (m = 1000..2000)")
    print("difference B - A:", poly["B"][1] - poly["A"][1], "* m +", poly["B"][2] - poly["A"][2])

if __name__ == "__main__":
    main()
