"""Checks for the notes in README.md (Keith-Sagan Thm 8.5 = Hemmer-Straub-Westrem Thm 1.3).

Run: python3 check_thm85.py   (pure Python 3, no packages; about 10 s)

Checks
 1. Lemma: under the Keith-Sagan map KS (Motzkin path -> SYT with <= 3 rows), a path with
    k U-steps and m H-steps has shape (m + mu, k, k - mu), mu = max over prefixes of (#U - #H).
 2. Reverse-order insertion of the H labels gives shape (k,k,1^m) if no H follows the last U;
    (k+1,k+1,1^(m-2)) if the path ends with H and at least two H follow the last U;
    (k+1,k,1^(m-1)) otherwise.
 3. Path identity: #{mu = max(0,k-m) mod 2} = #{tail type A}, for every n, k.
 4. Case-free form: sum of f^(n-k-l3,k,l3) over l3 = min(k,m) mod 2 is
    f^(k,k,1^m) + f^(k+1,k+1,1^(m-2)), and the other parity class is f^(k+1,k,1^(m-1)).
 5. k = 1: the gap rotation (a,b,c) -> (b,c,a), with the single exception (1,m-1,0) -> (m,0,0),
    is a bijection from the mu-class onto the tail-type-A class.
 6. k = 2, m >= 2: (Dyck word, gap vector) -> (other Dyck word, reversed gap vector) is a
    bijection from the mu-class onto the tail-type-A class.
 7. m <= 2, any k >= 2: the two sets coincide for m = 0, 1; for m = 2, identity on the overlap and
    "swap the last U with the last H" on the rest is a bijection.
 8. Peeling reduction for k <= m-1 (append H on the mu side, prepend H on the tail side).
"""
from math import factorial as F

def motzkin_paths(n):
    out = []
    def rec(w, h):
        if len(w) == n:
            if h == 0:
                out.append(''.join(w))
            return
        if h < n - len(w):
            w.append('U'); rec(w, h + 1); w.pop()
        if h > 0:
            w.append('D'); rec(w, h - 1); w.pop()
        w.append('H'); rec(w, h); w.pop()
    rec([], 0)
    return out

def rs(word):
    P = []
    for x in word:
        r = 0
        while True:
            if r == len(P):
                P.append([x]); break
            row = P[r]
            j = next((j for j, y in enumerate(row) if y > x), None)
            if j is None:
                row.append(x); break
            row[j], x = x, row[j]
            r += 1
    return P

def labels(w):
    pos = lambda c: [i + 1 for i, s in enumerate(w) if s == c]
    return pos('U'), pos('D'), pos('H')

def KS(w):
    U, D, H = labels(w)
    return rs(D + U + H)          # reading word of the (U-row, D-row) tableau, then H labels

def KSrev(w):
    U, D, H = labels(w)
    return rs(D + U + H[::-1])

def shape(P, rows=3):
    s = [len(r) for r in P]
    return tuple(s + [0] * (rows - len(s))) if rows else tuple(s)

def mu(w):
    x = b = 0
    for c in w:
        x += 1 if c == 'U' else (-1 if c == 'H' else 0)
        b = max(b, x)
    return b

def tail_type(w):
    last_u = w.rfind('U')
    h = w[last_u + 1:].count('H')
    if h == 0:
        return 'A1'
    if w[-1] == 'H' and h >= 2:
        return 'A2'
    return 'B'

def f_shape(sh):
    sh = [x for x in sh if x > 0]
    if not sh:
        return 1
    conj = [sum(1 for r in sh if r > j) for j in range(sh[0])]
    prod = 1
    for i, r in enumerate(sh):
        for j in range(r):
            prod *= (r - j - 1) + (conj[j] - i - 1) + 1
    return F(sum(sh)) // prod

def f_hook(a, b, t):          # f^(a,b,1^t), zero if not a partition
    if t < 0 or b < 1 or a < b:
        return 0
    return f_shape([a, b] + [1] * t)

def main():
    N1, N4 = 13, 40
    ok = True
    # 1-3
    for n in range(1, N1 + 1):
        paths = motzkin_paths(n)
        for w in paths:
            k, m = w.count('U'), w.count('H')
            if k == 0:
                continue
            if shape(KS(w)) != (m + mu(w), k, k - mu(w)):
                ok = False; print('lemma fails', w)
            exp = {'A1': (k, k) + (1,) * m, 'A2': (k + 1, k + 1) + (1,) * (m - 2),
                   'B': (k + 1, k) + (1,) * (m - 1)}[tail_type(w)]
            if shape(KSrev(w), 0) != exp:
                ok = False; print('tail rule fails', w)
        for k in range(1, n // 2 + 1):
            m = n - 2 * k
            P = [w for w in paths if w.count('U') == k]
            a = sum(1 for w in P if (mu(w) - max(0, k - m)) % 2 == 0)
            b = sum(1 for w in P if tail_type(w) != 'B')
            if a != b:
                ok = False; print('identity fails', n, k, a, b)
    print(f'checks 1-3 (all Motzkin paths, n <= {N1}):', 'OK' if ok else 'FAIL')
    # 4
    ok4 = True; pairs = 0
    for n in range(2, N4 + 1):
        for k in range(0, n // 2 + 1):
            m = n - 2 * k
            tot = [0, 0]
            for l3 in range(0, min(k, m) + 1):
                tot[(min(k, m) - l3) % 2] += f_shape([n - k - l3, k, l3])
            fat = lambda kk, mm: (1 if mm == 0 else 0) if kk == 0 else f_hook(kk, kk, mm)
            A = fat(k, m) + fat(k + 1, m - 2)
            B = f_hook(k + 1, k, m - 1)
            pairs += 1
            if tuple(tot) != (A, B):
                ok4 = False; print('case-free form fails', n, k, tot, A, B)
    print(f'check 4 (hook-length formula, {pairs} pairs (n,k), n <= {N4}):', 'OK' if ok4 else 'FAIL')
    # 5
    ok5 = True
    for m in range(1, 16):
        n = m + 2
        P = [w for w in motzkin_paths(n) if w.count('U') == 1]
        def gaps(w):
            u, d = w.index('U'), w.index('D')
            return (u, d - u - 1, n - d - 1)
        def path(g):
            return 'H' * g[0] + 'U' + 'H' * g[1] + 'D' + 'H' * g[2]
        L = [w for w in P if mu(w) % 2 == 0]           # mu_min = 0 for k = 1, m >= 1
        R = {w for w in P if tail_type(w) != 'B'}
        img = []
        for w in L:
            a, b, c = gaps(w)
            img.append(path((m, 0, 0)) if (a, b, c) == (1, m - 1, 0) else path((b, c, a)))
        if len(set(img)) != len(img) or set(img) != R:
            ok5 = False; print('k=1 bijection fails, m =', m)
    print('check 5 (k = 1 bijection, m <= 15):', 'OK' if ok5 else 'FAIL')
    # 6: k = 2, m >= 2: swap the Dyck word, reverse the gap vector
    def decompose(w):
        d, g = '', [0]
        for c in w:
            if c == 'H':
                g[-1] += 1
            else:
                d += c; g.append(0)
        return d, tuple(g)
    def compose(d, g):
        s = 'H' * g[0]
        for i, c in enumerate(d):
            s += c + 'H' * g[i + 1]
        return s
    other = {'UUDD': 'UDUD', 'UDUD': 'UUDD'}
    ok6 = True
    for m in range(2, 13):
        P = [w for w in motzkin_paths(m + 4) if w.count('U') == 2]
        L = [w for w in P if mu(w) % 2 == 0]
        R = {w for w in P if tail_type(w) != 'B'}
        img = []
        for w in L:
            d, g = decompose(w)
            img.append(compose(other[d], g[::-1]))
        if len(set(img)) != len(img) or set(img) != R:
            ok6 = False; print('k=2 bijection fails, m =', m)
    print('check 6 (k = 2 bijection, 2 <= m <= 12):', 'OK' if ok6 else 'FAIL')
    # 7: m = 2, k >= 2: identity on the overlap, else swap the last U with the last H
    ok7 = True
    for k in range(2, 8):
        P = [w for w in motzkin_paths(2 * k + 2) if w.count('U') == k]
        L = [w for w in P if (mu(w) - (k - 2)) % 2 == 0]
        R = {w for w in P if tail_type(w) != 'B'}
        img = []
        for w in L:
            if w in R:
                img.append(w)
            else:
                s = list(w); i, j = w.rfind('U'), w.rfind('H')
                s[i], s[j] = s[j], s[i]
                img.append(''.join(s))
        if len(set(img)) != len(img) or set(img) != R:
            ok7 = False; print('m=2 bijection fails, k =', k)
        # m = 0, 1: the sets coincide
        for mm in (0, 1):
            Q = [w for w in motzkin_paths(2 * k + mm) if w.count('U') == k]
            if {w for w in Q if (mu(w) - max(0, k - mm)) % 2 == 0} != {w for w in Q if tail_type(w) != 'B'}:
                ok7 = False; print('m =', mm, 'sets differ, k =', k)
    print('check 7 (m <= 2, 2 <= k <= 7):', 'OK' if ok7 else 'FAIL')
    # 8: peeling (k <= m-1): wH in L(k,m) iff w in L(k,m-1); Hw in R(k,m) iff w in R(k,m-1);
    #    and |L(k,m) ending in D| = |R(k,m) starting with U|
    ok8 = True
    Lm = lambda w, k, m: (mu(w) - max(0, k - m)) % 2 == 0
    Rm = lambda w: tail_type(w) != 'B'
    for n in range(4, 14):
        for k in range(1, n // 2 + 1):
            m = n - 2 * k
            if m < k + 1:
                continue
            Pm1 = [w for w in motzkin_paths(n - 1) if w.count('U') == k]
            if any(Lm(w + 'H', k, m) != Lm(w, k, m - 1) for w in Pm1):
                ok8 = False
            if any(Rm('H' + w) != Rm(w) for w in Pm1):
                ok8 = False
            P = [w for w in motzkin_paths(n) if w.count('U') == k]
            if sum(1 for w in P if Lm(w, k, m) and w[-1] == 'D') != sum(1 for w in P if Rm(w) and w[0] == 'U'):
                ok8 = False
    print('check 8 (peeling reduction, n <= 13):', 'OK' if ok8 else 'FAIL')

if __name__ == '__main__':
    main()
