"""Conjugate-partition model for Bad_l (l = 2c even parts above one odd part) and the
length-(l+2) spare families, plus a first attempt at a general injection (rules 0, 1a, 1b)."""
import sys
from collections import Counter
from akms import phi, allodd
from oe import parts_ge2, is_oe, is_eo

def conj(p, length=None):
    p = [x for x in p if x > 0]
    m = max(p) if p else 0
    c = [sum(1 for x in p if x >= k) for k in range(1, m + 1)]
    if length is not None:
        assert len(c) <= length; c = c + [0] * (length - len(c))
    return c

def bad_to_sigma(lam):
    o = lam[-1]; E = lam[:-1]; d = (o - 1) // 2
    x = [(e - o - 1) // 2 for e in E]
    pi = [xi + d - 1 for xi in x] + [d - 1]
    return tuple(sorted(conj(pi), reverse=True))        # parts <= l+1

def rho_to_partition(s, t, rho):
    """rho: list of s+t nonnegative entries (weakly decreasing)."""
    z = rho[s:]; w = [r - (z[0] if t else 0) for r in rho[:s]]
    v = [2 * (t - j) + 2 * z[j] for j in range(t)]
    v1 = v[0] if t else 0
    u = [v1 + 1 + 2 * wi for wi in w]
    return tuple(sorted(u + v, reverse=True))

def target(s, t, rhoconj):
    rho = conj(list(rhoconj), s + t)
    return rho_to_partition(s, t, rho)

def psi_general(lam):
    l = len(lam) - 1; c = l // 2
    sig = Counter(bad_to_sigma(lam))
    m = sig[c + 1]; f = m % 2
    tau = Counter({k: v for k, v in sig.items() if k != c + 1})
    tau[2 * c + 2] += m // 2
    if f == 0:
        r = tau.copy(); r[c - 1] += 1
        return target(l + 1, 1, sorted(r.elements(), reverse=True)), '0'
    if tau[2 * c] >= 1:
        r = tau.copy(); r[2 * c] -= 1
        return target(l - 1, 3, sorted(r.elements(), reverse=True)), '1a'
    if tau[c - 1] == 0:
        r = tau.copy(); r[2 * c] += 1
        return target(l + 1, 1, sorted(r.elements(), reverse=True)), '1b'
    # rule 1c: tau has no part 2c and at least one part c-1.  Target: length l+1, (s,t) = (l-1, 2),
    # conjugate with parts <= 2c+1 and no part 2c-1.  Moves: 2c+2 -> (2c, 2); 2c-1 -> (c+1, c-2) (c >= 3); add one part 2.
    r = tau.copy()
    a = r[2 * c + 2]; r[2 * c + 2] = 0; r[2 * c] += a; r[2] += a
    if c >= 3:
        b = r[2 * c - 1]; r[2 * c - 1] = 0; r[c + 1] += b; r[c - 2] += b
    r[2] += 1
    return target(l - 1, 2, sorted(r.elements(), reverse=True)), '1c'

if __name__ == '__main__':
    N = int(sys.argv[1]); L = int(sys.argv[2])
    for n in range(9, N + 1, 2):
        P = list(parts_ge2(n))
        img = set(phi(p)[0] for p in P if is_eo(p))
        bad = [p for p in P if is_eo(p) and allodd(phi(p)[0]) and len(p) == L + 1]
        seen = {}; stat = Counter(); probs = []
        for b in bad:
            mu, r = psi_general(b); stat[r] += 1
            if mu is None: continue
            if not (sum(mu) == n and is_oe(mu) and not allodd(mu) and mu not in img): probs.append(('notspare', b, mu, r))
            if mu in seen: probs.append(('coll', b, seen[mu], mu))
            seen[mu] = b
        print(n, dict(stat), probs[:3])
