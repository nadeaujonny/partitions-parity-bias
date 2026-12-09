from oe import parts_ge2, is_oe, is_eo
def C(e, o):
    a, b = len(e), len(o)
    if a >= b:
        c = (a-b)//2
        odd = [x+1 for x in e[:a-c]] + [x-1 for x in e[a-c:]]
        even = [x-1 for x in o]
    else:
        c = (b-a)//2
        odd = [x+1 for x in e]
        even = [x+1 for x in o[:c]] + [x-1 for x in o[c:]]
    return odd, even
def phi(lam):
    ev = [x for x in lam if x%2==0]; od=[x for x in lam if x%2]
    k, l = len(od), len(ev)
    if l == 0:
        return tuple(sorted([od[0]+k-1]+[x-1 for x in od[1:]], reverse=True)), 'a'
    if l % 2:
        o, e = C(ev, od); return tuple(sorted(o+e, reverse=True)), 'b'
    o, e = C(ev, od[1:]); return tuple(sorted([od[0]]+o+e, reverse=True)), 'c'
def allodd(l): return all(x%2 for x in l)
if __name__=='__main__':
    for n in range(9, 52, 2):
        L = list(parts_ge2(n))
        EO = [l for l in L if is_eo(l)]
        OEA = set(l for l in L if is_oe(l) and not allodd(l))
        img = {}
        bad = []
        for l in EO:
            mu, case = phi(l)
            assert mu not in img
            img[mu] = l
            if allodd(mu): bad.append((l, case))
        spare = sorted(OEA - set(img), key=lambda x: (len(x), x))
        print(n, 'bad', len(bad), 'spare', len(spare), 'margin', len(spare)-len(bad))
        if n <= 23:
            print('   bad:', [b[0] for b in bad]); print('   spare:', spare)
