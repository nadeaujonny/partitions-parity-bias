"""Fu-Tang / Vandervelde bijection for Gauss's identity
   strict partitions of n  <->  pairs (k, mu), mu a partition, T_k + 2|mu| = n,
following S. Fu and D. Tang, arXiv:1803.06806 (Lemma 3.1, Theorem 2.5, Theorem 3.5),
building on S. Vandervelde, Balanced partitions, Ramanujan J. 23 (2010) 297-306.
Usage: python3 ft_bijection.py NMAX
"""
import sys
from functools import lru_cache

def strict_partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    for p in range(min(n, maxpart), 0, -1):
        for rest in strict_partitions(n - p, p - 1):
            yield (p,) + rest

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def columns_shifted(lam):
    """column lengths of the shifted Young diagram (row i starts in column i)."""
    if not lam: return []
    width = lam[0]
    c = [0] * width
    for i, part in enumerate(lam):        # row i (0-based) occupies columns i .. i+part-1
        for col in range(i, i + part):
            c[col] += 1
    return c

def iota(lam):
    """Lemma 3.1: strict lam -> (k, Delta)."""
    c = columns_shifted(lam)
    m = len(lam)
    s = [0]
    for i, ci in enumerate(c, start=1):
        s.append(s[-1] + (-1) ** i * ci)
    total = s[-1]
    ks = [k for k in range(0, m + 1) if s[k] == total]
    assert len(ks) == 1, (lam, s, ks)
    k = ks[0]
    return k, c[k:]

def a_b(delta):
    a = delta[0] - 1
    b = 1
    while b < len(delta) and delta[b] == a + b + 1:
        b += 1
    return a, b

def blocks(a, nblocks):
    """cells of blocks B_1..B_nblocks in filling order (1-based (row, col))."""
    out = []
    for i in range(1, nblocks + 1):
        if i % 2 == 1:      # horizontal: row s+1, cols 1..a+s+1, left to right, where i = 2s+1
            s = (i - 1) // 2
            out.append([(s + 1, col) for col in range(1, a + s + 2)])
        else:               # vertical: column a+s+1, rows 1..s, top to bottom, where i = 2s
            s = i // 2
            out.append([(row, a + s + 1) for row in range(1, s + 1)])
    return out

def phi(delta):
    """Theorem 2.5: Delta in S_{a,b} -> partition with |mu| = |Delta|/2."""
    a, b = a_b(delta)
    l = len(delta)
    c = [delta[0]]
    for i in range(1, l):
        c.append(delta[i] - c[-1])
    assert c[-1] == 0, (delta, c)
    B = blocks(a, l)
    cells = set()
    for i in range(l):
        assert 0 <= c[i] <= len(B[i]), (delta, c, i)
        cells.update(B[i][:c[i]])
    rows = {}
    for (r, col) in cells:
        rows[r] = rows.get(r, 0) + 1
    mu = tuple(rows[r] for r in sorted(rows))
    # check it is a Young diagram (left-justified, weakly decreasing)
    for r in sorted(rows):
        assert all((r, col) in cells for col in range(1, rows[r] + 1)), (delta, cells)
    assert list(mu) == sorted(mu, reverse=True), (delta, mu)
    assert 2 * sum(mu) == sum(delta)
    return mu

def F(lam):
    """strict lam -> (k, mu) with T_k + 2|mu| = |lam|."""
    k, delta = iota(lam)
    if not delta:
        return k, ()
    a, b = a_b(delta)
    if a == k:                      # case (1): mu has a k-Durfee rectangle
        mu = phi(delta)
    else:                           # case (2): b = 1, a <= k-1, Delta = d1=d2>=d3=d4>=...
        assert b == 1 and a <= k - 1, (lam, k, delta)
        assert all(delta[2*i] == delta[2*i+1] for i in range(len(delta) // 2)) and len(delta) % 2 == 0
        mu = tuple(delta[0::2])     # largest part a+1 <= k
    return k, mu

def main(N):
    tri = lambda k: k * (k + 1) // 2
    for n in range(0, N + 1):
        images = {}
        for lam in strict_partitions(n):
            k, mu = F(lam)
            assert tri(k) + 2 * sum(mu) == n, (lam, k, mu)
            assert (k, mu) not in images, ("not injective", lam, images[(k, mu)])
            images[(k, mu)] = lam
        target = {(k, mu) for k in range(0, n + 2) if tri(k) <= n and (n - tri(k)) % 2 == 0
                  for mu in partitions((n - tri(k)) // 2)}
        assert set(images) == target, ("not onto", n, target - set(images), set(images) - target)
        if n in (7, 10) or n == N:
            print(n, len(images), "ok")
            if n == 7:
                for (k, mu), lam in sorted(images.items()):
                    print("   ", lam, "->", (k, mu))
    print("bijection verified for all n <=", N)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 40)
