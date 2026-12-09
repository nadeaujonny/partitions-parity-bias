"""Explicit injection proving (L1): p(M) + p(M-6) <= p(M-1) + p(M-3) for M >= 13.

(L1) is equivalent to #A(M) <= #B(M-3), where
  A(M) = partitions of M with no part 1      (count p(M) - p(M-1)),
  B(N) = partitions of N with no part 3      (count p(N) - p(N-3)).
Phi: A(M) -> B(M-3) below is injective for every M >= 13 (checked here to M = 60;
the decoding argument is in README.md).

Notation for lambda in A(M): c = m3, e = m2, beta = parts >= 4, L = max(beta).
Notation for mu in B(N): f = m2, g = m1, gamma = parts >= 4.
"""
import sys
from collections import Counter


def partitions(n, maxp=None, minp=1):
    if maxp is None:
        maxp = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxp), minp - 1, -1):
        for rest in partitions(n - k, k, minp):
            yield (k,) + rest


def mk(gamma, f, g):
    return tuple(sorted(list(gamma) + [2] * f + [1] * g, reverse=True))


def remove(beta, part, times=1):
    b = list(beta)
    for _ in range(times):
        b.remove(part)
    return b


def phi(lam):
    M = sum(lam)
    cnt = Counter(lam)
    beta = [x for x in lam if x >= 4]
    c, e = cnt[3], cnt[2]
    if c >= 1:                                                   # rule 1: g = 3c-3
        return mk(beta, e, 3 * c - 3), '1'
    if e >= 2:                                                   # rule 2: g = 1
        return mk(beta, e - 2, 1), '2'
    L = max(beta)
    if L >= 5 and L % 3:                                         # rule 3a: f <= 1, g = L-3 >= max(gamma) - 3
        return mk(remove(beta, L), e, L - 3), '3a'
    if L >= 9 and L % 3 == 0:                                    # rule 3b: f in {2,3}, g = L-7 = 2 mod 3
        return mk(remove(beta, L), e + 2, L - 7), '3b'
    if L == 6 and 5 in beta:                                     # rule 3c: f <= 1, g = 2, max(gamma) = 6
        return mk(remove(beta, 5), e, 2), '3c'
    b4, b6 = cnt[4], cnt[6]                                      # now all parts in {2,4,6}, e <= 1
    if b4 >= 4 - e:                                              # rule 3d: g = 7, f in {2,3}
        return mk(remove(beta, 4, 4 - e), 3 - e, 7), '3d'
    if b6 >= 3:                                                  # rule 3e: g = 7, f in {4,5}
        return mk(remove(beta, 6, 3), 4 + e, 7), '3e'
    return mk([M - 5 - 2 * e], e, 2), '3f'                      # rule 3f: 9 cases, 14 <= M <= 24


def check(M_lo, M_hi):
    bad, used = [], Counter()
    for M in range(M_lo, M_hi + 1):
        img = {}
        for lam in partitions(M, minp=2):
            mu, r = phi(lam)
            used[r] += 1
            if sum(mu) != M - 3 or 3 in mu:
                bad.append(('range', M, lam, mu)); continue
            if mu in img:
                bad.append(('collision', M, lam, img[mu], mu)); continue
            img[mu] = lam
    return bad, used


if __name__ == '__main__':
    hi = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    bad, used = check(13, hi)
    print(f"M = 13..{hi}: problems = {len(bad)}; rule usage = {dict(sorted(used.items()))}")
    for x in bad[:20]:
        print(x)
    f3 = sorted({lam for M in range(13, hi + 1) for lam in partitions(M, minp=2) if phi(lam)[1] == '3f'}, key=sum)
    print("rule 3f cases:", f3)
