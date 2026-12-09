"""Odd case of AKMS Conjecture 10.3(i) range (their Remark 10.6): q^od_eu(n) > 5 q^{eu,(A)}_od(n) for odd n >= 61,
failing for odd n <= 59. Checks for odd n = 2m+1 <= N:
  (L) q^od_eu(2m+1) >= p(m);
  (U) q^{eu,(A)}_od(2m+1) <= p(m) + p(m-1) - p(m-5) - p(m-6);
and the analytic step: with rho = p(M0)/p(M0-1), 10(1 - rho^-5) < 1, valid for m >= M0+5."""
import sys
from fractions import Fraction as Fr
from c103 import sep, pfun
N = int(sys.argv[1]); M0 = int(sys.argv[2])
A, B = sep(N, True, True, False, 2); qod_eu = [A[i] + B[i] for i in range(N + 1)]
A, B = sep(N, False, False, True, 2); qeu_od = B
p = pfun(max(N, M0) + 2); P = lambda j: p[j] if j >= 0 else 0
odd = range(1, N + 1, 2)
print('odd n <=', N, 'with q^od_eu <= 5 q^eu_od:', [n for n in odd if not qod_eu[n] > 5 * qeu_od[n]])
print('(L) fails at:', [n for n in odd if qod_eu[n] < P((n - 1) // 2)])
print('(U) fails at:', [n for n in odd if qeu_od[n] > P((n-1)//2) + P((n-1)//2-1) - P((n-1)//2-5) - P((n-1)//2-6)])
rho = Fr(P(M0), P(M0 - 1)); c = 10 * (1 - rho ** -5)
print('rho=p(%d)/p(%d)=%.6f  10(1-rho^-5)=%.5f  analytic range: odd n >= %d' % (M0, M0 - 1, float(rho), float(c), 2 * (M0 + 5) + 1))
