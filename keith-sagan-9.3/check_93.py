"""Keith-Sagan (arXiv:2607.03293) Theorem 9.3 / Section 9.2 via the Li-Yang bijection (arXiv:1802.00959).

Run: python3 check_93.py [NMAX]   (pure Python 3; default NMAX = 45)

D(n)  : partitions of n into distinct parts lambda_1 > ... > lambda_l >= 0 (a part 0 allowed)
        in which every odd part is < 2 * (smallest part).          [Keith-Sagan D(n), ADY p_nu]
DO(n) : pairs (j, S), j >= 0, S a set of distinct odd numbers < 2j, with j + sum(S) = n.
        Generating function sum_j q^j (-xq; q^2)_j, x marking |S|.  [left side of K-S Thm 9.3]
A(n)  : partitions of n whose even parts are exactly 2, 4, ..., 2k (once each) and whose odd
        parts are <= 2k+1.  Generating function sum_k x^k q^(k^2+k) / (q; q^2)_(k+1).

Checks
 1. Li-Yang's destructive operator rho^- maps D into D (their Lemma 3.3) and lowers the size by
    2l-2 (length drops: "E" step) or 2l-1 (length kept: "O" step).
 2. The map D(n) -> DO(n): run rho^- to a single part a, record the steps 1..t;
    j = a + t, S = {2i - 1 : step i is E}.  It is a bijection with |S| = (number of parts) - 1.
 3. The map D(n) -> A(n) through the same distinct odd Ferrers graph (Li-Yang's B^1_nu):
    rows eta_1 = a + t + 1, eta_(1+r) = i_r (the E positions); the k = l - 1 even parts are
    2, ..., 2k and the odd parts are 2h - 1 for each column height h of eta minus the staircase.
    It is a bijection with k = (number of parts) - 1.
"""
import sys
from functools import lru_cache


def D_parts(n):
    out = set()
    def rec(rem, maxp, parts):
        if rem == 0:
            cands = [parts] if parts else []
            if not parts or parts[-1] > 0:
                cands.append(parts + [0])
            for p in cands:
                s = p[-1]
                if all(x % 2 == 0 or x < 2 * s for x in p):
                    out.add(tuple(p))
            return
        for x in range(min(rem, maxp), 0, -1):
            rec(rem - x, x - 1, parts + [x])
    rec(n, n, [])
    return sorted(out)


def in_D(lam):
    if len(set(lam)) != len(lam) or min(lam) < 0 or list(lam) != sorted(lam, reverse=True):
        return False
    return all(x % 2 == 0 or x < 2 * lam[-1] for x in lam)


def rho_minus(lam):
    lam = list(lam)
    if lam[-1] == 0:                                   # case i
        return tuple(x - 2 for x in lam[:-1]), 'E'
    if lam[-2] == lam[-1] + 1:                         # case ii: merge the two smallest, then -2
        merged = sorted(lam[:-2] + [lam[-2] + lam[-1]], reverse=True)
        return tuple(x - 2 for x in merged), 'E'
    new = sorted([x - 2 for x in lam[:-1]] + [lam[-1] - 1], reverse=True)   # case iii
    return tuple(new), 'O'


def steps_of(lam):
    steps, cur = [], tuple(lam)
    while len(cur) > 1:
        nxt, typ = rho_minus(cur)
        assert in_D(nxt), (lam, cur, nxt)
        drop = sum(cur) - sum(nxt)
        assert drop == (2 * len(cur) - 2 if typ == 'E' else 2 * len(cur) - 1), (cur, nxt, typ)
        steps.append(typ)
        cur = nxt
    return steps, cur[0]


def to_DO(lam):
    steps, a = steps_of(lam)
    t = len(steps)
    return a + t, tuple(sorted(2 * i - 1 for i, s in enumerate(steps, 1) if s == 'E'))


def to_eta(lam):
    """The distinct odd Ferrers graph (shape eta) that Li-Yang's bijection assigns to lam."""
    steps, a = steps_of(lam)
    t = len(steps)
    return tuple([a + t + 1] + sorted((i for i, s in enumerate(steps, 1) if s == 'E'), reverse=True))


LI_YANG_TABLE_3_4 = {   # P_nu(4,30) -> B^1_nu(4,30), from arXiv:1802.00959 Table 3.4
    (18, 6, 4, 2, 0): (15, 4, 3, 2, 1), (16, 8, 4, 2, 0): (11, 6, 3, 2, 1),
    (14, 10, 4, 2, 0): (9, 7, 3, 2, 1), (14, 8, 6, 2, 0): (9, 6, 4, 2, 1),
    (12, 10, 6, 2, 0): (7, 6, 5, 2, 1), (12, 8, 6, 4, 0): (7, 6, 4, 3, 1),
    (10, 8, 6, 4, 2): (7, 5, 4, 3, 2), (12, 6, 5, 4, 3): (11, 5, 4, 2, 1),
    (10, 8, 5, 4, 3): (9, 5, 4, 3, 1), (8, 7, 6, 5, 4): (13, 5, 3, 2, 1),
}


def to_A(lam):
    steps, a = steps_of(lam)
    t = len(steps)
    eta = [a + t + 1] + sorted((i for i, s in enumerate(steps, 1) if s == 'E'), reverse=True)
    k = len(eta) - 1
    eps = [eta[i] - (k + 1 - i) for i in range(k + 1)]          # eta minus staircase (k+1,...,1)
    assert all(eps[i] >= eps[i + 1] for i in range(k)) and eps[-1] >= 0
    cols = [sum(1 for e in eps if e > c) for c in range(eps[0])] if eps[0] > 0 else []
    return tuple(sorted([2 * i for i in range(1, k + 1)] + [2 * h - 1 for h in cols], reverse=True))


@lru_cache(None)
def count_DO(n, k):
    # pairs (j, S): S has k distinct odd parts < 2j, j + sum S = n
    total = 0
    for j in range(0, n + 1):
        total += odd_subsets(n - j, k, 2 * j - 1)
    return total


@lru_cache(None)
def odd_subsets(s, k, top):
    # k distinct odd numbers <= top summing to s
    if k == 0:
        return 1 if s == 0 else 0
    if top < 1 or s <= 0:
        return 0
    return odd_subsets(s, k, top - 2) + odd_subsets(s - top, k - 1, top - 2)


def is_A(p, k):
    ev = sorted(x for x in p if x % 2 == 0)
    return ev == [2 * i for i in range(1, k + 1)] and all(x <= 2 * k + 1 for x in p if x % 2)


@lru_cache(None)
def count_A(n, k):
    # k^2 + k from the evens, rest: odd parts <= 2k+1 (any multiplicity)
    rest = n - k * (k + 1)
    if rest < 0:
        return 0
    @lru_cache(None)
    def parts(s, top):
        if s == 0:
            return 1
        if top < 1:
            return 0
        return parts(s, top - 2) + (parts(s - top, top) if s >= top else 0)
    return parts(rest, 2 * k + 1)


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 45
    ok2 = ok3 = True
    total = 0
    for n in range(1, nmax + 1):
        Dn = D_parts(n)
        total += len(Dn)
        byk = {}
        for lam in Dn:
            byk.setdefault(len(lam) - 1, []).append(lam)
        for k, lams in byk.items():
            imgs = [to_DO(l) for l in lams]
            if any(j + sum(S) != n or len(S) != k or any(s >= 2 * j for s in S) for j, S in imgs) \
               or len(set(imgs)) != len(imgs) or len(imgs) != count_DO(n, k):
                ok2 = False; print('DO map fails', n, k)
            imgsA = [to_A(l) for l in lams]
            if any(sum(p) != n or not is_A(p, k) for p in imgsA) \
               or len(set(imgsA)) != len(imgsA) or len(imgsA) != count_A(n, k):
                ok3 = False; print('A map fails', n, k)
        for k in range(0, n + 1):                      # no (n,k) class missed on the D side
            if k not in byk and (count_DO(n, k) or count_A(n, k)):
                ok2 = ok3 = False; print('class missing', n, k)
    print(f'check 1 (rho^- stays in D, size drops 2l-2 / 2l-1): OK ({total} partitions, n <= {nmax})')
    print(f'check 2 (D(n) -> DO(n) bijection, by number of parts, n <= {nmax}):', 'OK' if ok2 else 'FAIL')
    print(f'check 3 (D(n) -> A(n) bijection, by number of parts, n <= {nmax}):', 'OK' if ok3 else 'FAIL')
    ok4 = all(to_eta(l) == e for l, e in LI_YANG_TABLE_3_4.items()) and \
        sorted(D_parts(30)).count((18, 6, 4, 2, 0)) == 1 and \
        len([l for l in D_parts(30) if len(l) == 5]) == len(LI_YANG_TABLE_3_4)
    print('check 4 (reproduces Li-Yang Table 3.4, all 10 elements of P_nu(4,30)):', 'OK' if ok4 else 'FAIL')
    print('example (Li-Yang Fig. 3.2): (10,8,5,4,3) ->', to_DO((10, 8, 5, 4, 3)), 'and', to_A((10, 8, 5, 4, 3)))


if __name__ == '__main__':
    main()
