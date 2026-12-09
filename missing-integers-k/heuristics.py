"""Heuristic growth exponents (NOT a proof).

If |G(e^{-t} zeta)| = exp(E/t + o(1/t)) near a root of unity zeta and that direction dominates,
the coefficients grow like exp(2 sqrt(E n)).

b_k: dominated by q -> -1 with E_b = pi^2/24 (from (q;q^2)_inf), for every k.
a_k: two candidate directions.
  q -> 1 : E_1(k) = Psi*(k) = int_0^{s*} log((2e^{-ku}-1)/(1-e^{-u})) du,  2e^{-ks*}+e^{-s*}=2
           (the positive block L <= log2/(kt) of T_k; the alternating tail cancels)
  q -> -1, k odd: E_{-1}(k) = pi^2/24 - (pi^2/4 + Li2(-2))/(2k)
           (no alternation there, the tail sums to (2;q^k)_inf/(q;q)_inf times a nonzero factor)
Also evaluates t*log|A_k(e^{-t} zeta)| numerically from the T_k representation, for all
zeta of order m <= 2k, to check that no other direction is larger.
"""
import math
import mpmath as mp


def psi_star(k):
    mp.mp.dps = 30
    x = mp.findroot(lambda x: 2 * x ** k + x - 2, 0.8)
    s = -mp.log(x)
    return mp.quad(lambda u: mp.log((2 * mp.e ** (-k * u) - 1) / (1 - mp.e ** (-u))), [0, s])


def e_minus1(k):
    return mp.pi ** 2 / 24 - (mp.pi ** 2 / 4 + mp.polylog(2, -2)) / (2 * k)


def T(k, q, z, t):
    qk = q ** k
    X = mp.mpc(1); s = mp.mpc(1); pk = mp.mpc(1); pq = mp.mpc(1); zL = mp.mpc(1)
    for L in range(1, int((1.5 / t + 60) / t) + 50):
        X *= (1 - 2 * pk) / (1 - pq * q)
        pk *= qk; pq *= q; zL *= z
        s += X * zL
    return s


def A(k, q, t):
    return 2 * T(k, q, -q ** k, t) - T(k, q, -q, t)


def scan(k, t):
    mp.mp.dps = int(1.6 / t / 2.3) + 40
    out = []
    for m in range(1, 2 * k + 1):
        for h in range(0, m // 2 + 1):
            if math.gcd(h, m) != 1:
                continue
            q = mp.expjpi(mp.mpf(2 * h) / m) * mp.e ** (-t)
            out.append((float(t * mp.log(abs(A(k, q, t)))), "%d/%d" % (h, m)))
    out.sort(reverse=True)
    return out[:4]


if __name__ == '__main__':
    print("E_b = pi^2/24 = %.5f  (rate 2*sqrt = %.4f)" % (mp.pi ** 2 / 24, 2 * mp.sqrt(mp.pi ** 2 / 24)))
    for k in range(1, 9):
        p1 = psi_star(k)
        line = "k=%d  E_1=%.5f (rate %.4f)" % (k, p1, 2 * mp.sqrt(p1))
        if k % 2 == 1:
            em = e_minus1(k)
            line += "  E_-1=%.5f" % em + ("" if em <= 0 else " (rate %.4f)" % (2 * mp.sqrt(em)))
        print(line, flush=True)
    for k in range(2, 9):
        print("k=%d numeric t*log|A_k| at t=0.02, top directions h/m:" % k, scan(k, 0.02), flush=True)
