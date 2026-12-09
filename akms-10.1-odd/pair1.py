"""Explicit injection for Bad elements with at most 3 parts: (n) and (e1, e2, o), e1 >= e2 > o odd.
Targets lie in Spare = Q^oe,(A)(n) minus the image of AKMS's map phi. Checked for odd n up to N."""
import sys
from akms import phi, allodd
from oe import parts_ge2, is_oe, is_eo

def psi(lam):
    n = sum(lam)
    if len(lam) == 1:
        if n % 4 == 1: return ((n+1)//2, (n-1)//2), 'n1'
        if n % 8 == 3: return ((n-1)//2, (n-3)//2, 2), 'n3'
        if n % 8 == 7 and n >= 23: v1 = (n-7)//2; return (v1+1, v1, 6), 'n7'
        return None, 'n-fail'
    e1, e2, o = lam
    y, x = (e2 - o - 1)//2, (e1 - e2)//2
    if y % 2 == 0:                                   # -> s=3, t=1, repeated middle odd part
        w = y + o; v = y + 2
        return tuple(sorted((w + 2*x, w, w, v), reverse=True)), 'F3'
    if x >= 2:                                       # -> s=1, t=3, v1 = v2 + 2
        v3 = y + 1; v2 = y + o; v1 = v2 + 2; u = y + o + 2*x - 1
        return (u, v1, v2, v3), 'F4'
    return (e1 + 1, e2, o - 1), 'F2'                 # y odd, x in {0,1}

if __name__ == '__main__':
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 61
    for n in range(9, N+1, 2):
        L = list(parts_ge2(n))
        img = set(phi(l)[0] for l in L if is_eo(l))
        bad3 = [l for l in L if is_eo(l) and allodd(phi(l)[0]) and len(l) <= 3]
        seen = {}; probs = []
        for l in bad3:
            mu, r = psi(l)
            if mu is None: probs.append(('fail', l)); continue
            ok = sum(mu) == n and is_oe(mu) and not allodd(mu) and mu not in img
            if not ok: probs.append(('not spare', l, mu, r))
            if mu in seen: probs.append(('collision', l, seen[mu], mu))
            seen[mu] = l
        if probs or n % 10 == 1: print(n, len(bad3), probs[:4])
