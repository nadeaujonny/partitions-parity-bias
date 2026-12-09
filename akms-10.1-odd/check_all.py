"""Full check of the injection Psi: Bad(n) -> Spare(n) for odd n, where
Bad = elements of Q^eu_od(n) that AKMS's phi sends to partitions into odd parts,
Spare = Q^ou,(A)_ed(n) minus phi(Q^eu_od(n)).
Together with phi this gives an injection Q^eu_od(n) -> Q^ou,(A)_ed(n), i.e. AKMS Conj 10.1 (odd case),
and a witness outside the image gives strictness."""
import sys
from akms import phi, allodd
from oe import is_oe
from pair1 import psi as psi_small
from general import psi_general

def eo_partitions(n):
    """Q^eu_od(n): parts >= 2, odd parts distinct, every even part above every odd part."""
    out = []
    def odds(rem, maxo, acc):          # distinct odd parts >= 3, decreasing
        yield acc, rem
        for o in range(min(maxo, rem), 2, -1):
            if o % 2:
                yield from odds(rem - o, o - 2, acc + [o])
    def evens(rem, maxe, mine, acc):   # even parts >= mine, nonincreasing
        if rem == 0:
            yield acc; return
        for e in range(min(maxe, rem), mine - 1, -1):
            if e % 2 == 0:
                yield from evens(rem - e, e, mine, acc + [e])
    # choose odd part set first (all odd parts below all even parts)
    def rec_odds(rem, maxo, acc):
        lo = max(acc) + 1 if acc else 2
        for E in evens(rem, rem, lo if lo % 2 == 0 else lo + 1, []):
            out.append(tuple(E + sorted(acc, reverse=True)))
        for o in range(3, rem + 1, 2):
            if (not acc or o > max(acc)) and o <= maxo:
                rec_odds(rem - o, maxo, acc + [o])
    rec_odds(n, n, [])
    return out

def Psi(lam):
    return psi_small(lam) if len(lam) <= 3 else psi_general(lam)

if __name__ == '__main__':
    N = int(sys.argv[1])
    for n in range(17, N + 1, 2):
        EO = eo_partitions(n)
        assert len(EO) == len(set(EO))
        img = {}
        for l in EO:
            mu = phi(l)[0]; assert mu not in img; img[mu] = l
        seen = {}; probs = []
        bad = [l for l in EO if allodd(phi(l)[0])]
        for b in bad:
            mu, r = Psi(b)
            if mu is None or not (sum(mu) == n and is_oe(mu) and not allodd(mu) and mu not in img):
                probs.append(('bad target', b, mu, r)); continue
            if mu in seen: probs.append(('collision', b, seen[mu], mu)); continue
            seen[mu] = b
        print(n, 'q_eo =', len(EO), ' bad =', len(bad), ' problems =', probs[:3])

def witness(n):
    """An element of Q^ou,(A)_ed(n) outside phi(Q^eu_od) and outside Psi(Bad): gives strictness."""
    if n == 23: return (7, 5, 5, 4, 2)
    if n % 8 == 1 and n >= 17: v1 = (n - 5) // 2; return (v1 + 1, v1, 4)
    if n % 8 == 3 and n >= 19: v1 = (n - 7) // 2; return (v1 + 3, v1, 4)
    if n % 8 == 5 and n >= 13: v1 = (n - 5) // 2; return (v1 + 3, v1, 2)
    if n % 8 == 7 and n >= 31: v1 = (n - 11) // 2; return (v1 + 3, v1, 8)
