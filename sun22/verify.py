"""Exact rational check of Sun Conjecture 22 (general odd n) and of the
key estimate v_p(Q_n(n/2)) >= 5 + 3*v_p(n) used in proof.md.

Run: python3 verify.py
"""
from fractions import Fraction
from math import comb


def F(n):
    return sum(
        Fraction((42 * k + 5) * comb(2 * k, k) ** 3, 4096**k)
        for k in range((n - 1) // 2 + 1)
    )


def C(n):
    t = (n - 1) // 2
    return Fraction(comb(2 * t, t), 16**t)


def vp(x, p):
    if x == 0:
        return 10**9
    v, a, b = 0, abs(x.numerator), x.denominator
    while a % p == 0:
        a //= p
        v += 1
    while b % p == 0:
        b //= p
        v -= 1
    return v


def binom_frac(x, j):
    r = Fraction(1)
    for i in range(j):
        r *= (x - i) / (i + 1)
    return r


def B(L, x):
    return sum(binom_frac(x, j) ** 2 for j in range(L))


def a(n):
    r = Fraction(1)
    for i in range(1, n):
        r *= 1 - Fraction(n, 2 * i)
    return r


primes = [7, 11, 13, 17, 19, 23, 29, 31]
ns = [1, 3, 5, 7, 9, 11, 13, 15, 21, 25, 27, 35, 49]
rows, bad = [], []
for p in primes:
    eps = (-1) ** ((p - 1) // 2)
    H = sum(Fraction(1, i) for i in range(1, p))
    rhs = Fraction(-3, 4) * eps * H / p**2
    for n in ns:
        if p * n > 400:
            continue
        lhs = (F(p * n) - eps * p * F(n)) / ((p * n) ** 4 * C(n) ** 3)
        v = vp(lhs - rhs, p)
        # Q_n(n/2) from Delta_n(n/2) = n^2 binom(n/2, n)^2 Q_n(n/2),
        # with rho(n/2) = a_n / a_{pn}.
        x = Fraction(n, 2)
        rho = a(n) / a(p * n)
        Q = (B(p * n, Fraction(p * n, 2)) - rho * B(n, x)) / (
            n * n * binom_frac(x, n) ** 2
        )
        s, mm = 0, n
        while mm % p == 0:
            mm //= p
            s += 1
        vq = vp(Q, p)
        rows.append((p, n, v, vq, 5 + 3 * s, vp(C(n), p)))
        if v < 2 or vq < 5 + 3 * s:
            bad.append((p, n, v, vq))

print("cases", len(rows), "bad", bad)
print("min v_p(lhs-rhs)", min(r[2] for r in rows))
print("min v_p(Q)-(5+3s)", min(r[3] - r[4] for r in rows))
print("examples with p|n or C_n not a p-unit (p, n, v_diff, v_Q, 5+3s, v_p(C_n)):")
for r in rows:
    if r[1] % r[0] == 0 or r[5] != 0:
        print(r)
