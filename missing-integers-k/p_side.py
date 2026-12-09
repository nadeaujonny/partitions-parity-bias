"""Finite part of Theorem 2 (present parts, odd k).

(-1)^n b_k(n) = e_k(n) - e_k(n-k), where e_k(n) = # partitions of n into distinct odd parts,
none equal to k.  The proof in README covers n >= 62 for every odd k >= 3, and n < k for k >= 63.
This script lists, for odd 3 <= k <= 61 and 0 <= n <= 300, every n with (-1)^n b_k(n) <= 0,
and checks the witness construction of the README for 62 <= n <= 3000, all odd 3 <= k <= n-2.
"""
import json


def e_table(k, N):
    e = [0] * (N + 1); e[0] = 1
    for p in range(1, N + 1, 2):
        if p == k:
            continue
        for t in range(N, p - 1, -1):
            e[t] += e[t - p]
    return e


ITEMS = {0: [(), (1, 3), (5, 7), (9, 11)],
         1: [(1,), (5,), (9,), (13,)],
         2: [(1, 5), (3, 7), (9, 13), (11, 15)],
         3: [(3,), (7,), (11,), (15,)]}


def witness(n, k):
    for S in ITEMS[n % 4]:
        j4 = n - sum(S)
        assert j4 % 4 == 0
        j = j4 // 4
        top = (2 * j + 1, 2 * j - 1)
        if S and top[1] <= max(S):
            continue
        if k in S or k in top:
            continue
        return top + tuple(sorted(S, reverse=True))
    return None


def in_image_shape(mu, k):
    """Necessary condition for mu to lie in the image of phi (README)."""
    if 1 in mu:
        return len(mu) >= 2 and mu[0] - mu[1] >= k + 1
    return len(mu) == 1 or mu[0] - mu[1] >= k + 3


if __name__ == '__main__':
    exc = {}
    for k in range(3, 62, 2):
        e = e_table(k, 300)
        bad = [n for n in range(0, 301) if e[n] - (e[n - k] if n >= k else 0) <= 0]
        exc[k] = bad
        assert max(bad) < 62
    print("exceptions n (0<=n<=300) with (-1)^n b_k(n) <= 0, odd k<=61:")
    print(json.dumps(exc))
    for n in range(62, 3001):
        for k in range(3, n - 1, 2):
            mu = witness(n, k)
            assert mu is not None and sum(mu) == n and len(set(mu)) == len(mu)
            assert all(x % 2 == 1 and x != k for x in mu) and not in_image_shape(mu, k), (n, k, mu)
    print("witness construction ok for 62<=n<=3000, all odd 3<=k<=n-2")
