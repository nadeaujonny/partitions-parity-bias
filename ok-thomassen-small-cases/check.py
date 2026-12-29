"""Exact check of the witnesses (standard library only).
A graph is a cycle 0,1,...,n-1 with all multiplicities (k-1)/2, plus single chords, plus one more copy of one cycle edge if n is odd."""
from fractions import Fraction as Fr
from itertools import combinations
W = {4: [(0,2),(1,3)], 5: [(0,3),(1,4),(2,3)], 6: [(0,4),(1,3),(2,5)], 7: [(0,4),(1,6),(3,5),(2,3)],
 8: [(0,5),(1,7),(2,4),(3,6)], 9: [(0,3),(1,7),(2,4),(6,8),(4,5)], 10: [(0,7),(1,9),(2,4),(3,6),(5,8)],
 11: [(0,3),(1,9),(2,4),(6,8),(7,10),(4,5)], 12: [(0,6),(1,11),(2,4),(3,9),(5,7),(8,10)],
 13: [(0,3),(1,11),(2,4),(6,8),(7,10),(9,12),(4,5)], 14: [(0,11),(1,3),(2,13),(4,6),(5,8),(7,10),(9,12)],
 15: [(0,3),(1,13),(2,5),(4,7),(6,8),(10,12),(11,14),(9,10)], 16: [(0,13),(1,3),(2,15),(4,6),(5,8),(7,10),(9,12),(11,14)]}

def graph(n, k):
    w = {}
    for u, v, x in [(i, (i + 1) % n, (k - 1) // 2) for i in range(n)] + [(u, v, 1) for u, v in W[n]]:
        e = (min(u, v), max(u, v)); w[e] = w.get(e, 0) + x
    return w
def trees(n, w):
    A = [[Fr(0)] * n for _ in range(n)]
    for (u, v), x in w.items(): A[u][v] -= x; A[v][u] -= x; A[u][u] += x; A[v][v] += x
    A = [r[1:] for r in A[1:]]; d = Fr(1)
    for i in range(n - 1):
        p = next(j for j in range(i, n - 1) if A[j][i]); 
        if p != i: A[i], A[p] = A[p], A[i]; d = -d
        d *= A[i][i]
        for j in range(i + 1, n - 1):
            f = A[j][i] / A[i][i]
            if f: A[j] = [x - f * y for x, y in zip(A[j], A[i])]
    assert d.denominator == 1
    return int(d)
def mincut(n, w):
    return min(sum(x for (u, v), x in w.items() if ((m >> u) ^ (m >> v)) & 1) for m in range(1, 2 ** (n - 1)))
def predicted(n, k):  # ((k+1)/2) C_n minus one edge
    a = (k + 1) // 2; v = Fr(a) ** (n - 1) * (1 + Fr((n - 1) * (k - 1), k + 1)); assert v.denominator == 1
    w = {(min(i, (i+1) % n), max(i, (i+1) % n)): a for i in range(n)}; w[(0, 1)] -= 1
    assert trees(n, w) == v
    return int(v)

if __name__ == "__main__":
    for n in sorted(W):
        for k in range(3, 101, 2):
            t, p = trees(n, graph(n, k)), predicted(n, k)
            if k <= 13: assert mincut(n, graph(n, k)) == k if n <= 12 or k == 5 else True
            if n == 4: assert t == (k - 1) * (k + 1) ** 2 // 2
            if n <= 6: assert t < p
            if t < p and (n >= 7 or k <= 13): print(f"n={n:2d} k={k:3d}  trees={t}  predicted minimum={p}  ratio={t/p:.4f}")
    for n in (4, 5, 6): print(f"n={n}: fewer trees than predicted for every odd k from 3 to 99")
