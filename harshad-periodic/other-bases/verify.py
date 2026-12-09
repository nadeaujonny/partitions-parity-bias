"""Checks run_output.txt with exact integers and prints the coverage argument.

For each stored witness: rebuild the start x, check s_b(x) = A and s_b(B*x) = B with A*B a power of b,
and run the Harshad-quotient sequence for 6 steps. Then list, for each base, every ordered pair (A, B)
allowed by the paper's Theorems 5.9 and 5.10, with the digit lower bound, to show that no other pair can
give a smaller start.
"""
import math, itertools, re

def sd(n, b):
    t = 0
    while n:
        n, r = divmod(n, b); t += r
    return t

def nd(n, b):
    c = 0
    while n:
        n //= b; c += 1
    return c

def ispow(z, b):
    while z % b == 0:
        z //= b
    return z == 1

blocks = open('run_output.txt').read().split('== ')[1:]
starts = {}
for blk in blocks:
    head, *lines = blk.strip().split('\n')
    m = re.match(r'(\S+?)(?: \(other orientation, ONLYJ0\))?: (.*)', head)
    if not m or head.startswith('perb'):
        continue
    name, args = m.group(1), [int(x) for x in m.group(2).split()]
    b, beta, K, S2 = args[:4]
    c = b**K // beta
    feas = [l for l in lines if l.startswith('feasible_length') or l.startswith('none')]
    jl = [l for l in lines if l.startswith('j ')]
    nl = [l for l in lines if l.startswith('N1 ')]
    J0 = 'ONLYJ0' in head
    if not nl:
        print(f'{name:18s} base {b:2d}: {feas[0]}  (length of N1; no witness stored)')
        continue
    j = int(jl[0].split()[1])
    N = 0
    for d in nl[0].split()[1].strip(',').split(','):
        N = N * b + int(d)
    if J0:
        assert j == 0
        x, A, B = N, beta, S2
    else:
        x, A, B = c * N + j, S2, beta
    P, k = A * B, 0
    while P % b == 0:
        P //= b; k += 1
    ok = P == 1 and sd(x, b) == A and sd(B * x, b) == B
    seq = [x]
    for n in range(6):
        seq.append(seq[-1] * (B if n % 2 == 0 else A))
    ok = ok and all(seq[n + 1] % sd(seq[n + 1], b) == 0 and seq[n + 1] // sd(seq[n + 1], b) == seq[n] for n in range(6))
    starts[name] = x
    print(f'{name:18s} base {b:2d}: digit sums ({A},{B}), k={k}: start has {nd(x, b)} base-{b} digits '
          f'({len(str(x))} decimal)  {"OK" if ok else "FAIL"}')

if 'b6_16_81' in starts:
    print('base 6 start equals the paper value 119037716653231:', starts['b6_16_81'] == 119037716653231)
pb = [blk for blk in blocks if blk.startswith('perb')]
if pb:
    digs = pb[0].strip().split('\n')[2].strip(',').split(',')
    w = 0
    for d in digs:
        w = w * 12 + int(d)
    print('perb (independent exact search) agrees on base 12:', w == starts.get('b12_243_1024'))

print('\nAdmissible ordered pairs (A,B) with the paper\'s Thm 5.9 and 5.10, smallest digit lower bounds first:')
def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f
for b in [6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26, 28, 30, 33, 34, 35, 36]:
    f = factor(b); ps = list(f); out = []
    for k in range(1, 40):
        for xs in itertools.product(*[range(f[p] * k + 1) for p in ps]):
            A = 1
            for p, e in zip(ps, xs):
                A *= p**e
            B = b**k // A
            if A < 2 or B < 2 or ispow(A, b) or ispow(B, b) or A % (b - 1) != 1:
                continue
            if B > sd(B, b) * A or A > B * sd(A, b):
                continue
            lb = max(math.ceil(A / (b - 1)), math.ceil(B / (b - 1)) - nd(B, b))
            out.append((lb, A, B, k))
    out = sorted(set(out))[:4]
    print(f'  b={b:2d}: ' + '; '.join(f'({A},{B}) k={k} lb={lb}' for lb, A, B, k in out))
