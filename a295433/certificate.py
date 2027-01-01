#!/usr/bin/env python3
"""Certificate for linear-form divisibilities of a(n) = (12n)! n! / ((8n)! (3n)! (2n)!).

Checks, all in exact integer / rational arithmetic:
 1. Two independent implementations of a(n) agree (factorials vs binomials).
 2. The step function g is 0/1 with g = 1 exactly on the stated intervals.
 3. The valuation formula v_p(a(n)) = sum_e g({n/p^e}) matches direct
    factorisation of a(n) for small n and primes.
 4. The small-scale residue claims used in the proof (theta values).
 5. All divisibility statements of the theorem for n = 0..60 exactly,
    and via prime valuations for n up to 5000, primes up to 50.
 6. Sharpness: every prime factor of 35 and of 95095 is needed.
"""

from fractions import Fraction
from math import comb, factorial, prod


def a_factorial(n):
    return factorial(12 * n) * factorial(n) // (
        factorial(8 * n) * factorial(3 * n) * factorial(2 * n)
    )


def a_binomial(n):
    # Independent form: C(12n,4n) * C(4n,n) / C(2n,n); division is exact.
    num = comb(12 * n, 4 * n) * comb(4 * n, n)
    den = comb(2 * n, n)
    assert num % den == 0
    return num // den


def g(theta):
    # theta: Fraction in [0, 1)
    return (
        int(12 * theta)
        - int(8 * theta)
        - int(3 * theta)
        - int(2 * theta)
    )


INTERVALS = [
    (Fraction(1, 12), Fraction(1, 8)),
    (Fraction(1, 6), Fraction(3, 8)),
    (Fraction(5, 12), Fraction(1, 2)),
    (Fraction(7, 12), Fraction(5, 8)),
    (Fraction(5, 6), Fraction(7, 8)),
    (Fraction(11, 12), Fraction(1, 1)),
]


def in_I(theta):
    return any(lo <= theta < hi for lo, hi in INTERVALS)


def vp_int(x, p):
    x = abs(x)
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def vp_a_formula(n, p):
    total = 0
    q = p
    while q <= 12 * max(n, 1):
        total += g(Fraction(n % q, q))
        q *= p
    return total


def primes_upto(m):
    sieve = [True] * (m + 1)
    out = []
    for i in range(2, m + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, m + 1, i):
                sieve[j] = False
    return out


def main():
    # 1. Independent implementations agree; values match the entry.
    expected = [1, 990, 3432198, 13768454700, 58626071754822]
    for n in range(61):
        assert a_factorial(n) == a_binomial(n)
    assert [a_factorial(n) for n in range(5)] == expected
    print("1. implementations agree, initial values match")

    # 2. g is the indicator of I: check every breakpoint interval exactly.
    breaks = sorted(
        {Fraction(i, k) for k in (12, 8, 3, 2) for i in range(k + 1)}
    )
    for lo, hi in zip(breaks, breaks[1:]):
        mid = (lo + hi) / 2
        assert g(lo) == (1 if in_I(lo) else 0), lo
        assert g(mid) == (1 if in_I(mid) else 0), mid
    print("2. step function g is exactly the indicator of I")

    # 3. Valuation formula vs direct factorisation.
    for n in range(1, 41):
        val = a_factorial(n)
        for p in primes_upto(50):
            assert vp_a_formula(n, p) == vp_int(val, p), (n, p)
    print("3. valuation formula matches direct factorisation (n<=40)")

    # 4. Small-scale residue claims: if p | 12n-i at the exceptional
    #    primes, theta = {n/p} lies in I as claimed in the proof.
    claims = [  # (i, p, n mod p)
        (7, 5, 1),
        (7, 13, 6),
        (11, 5, 3),
        (11, 17, 8),
    ]
    for i, p, r in claims:
        assert (12 * r - i) % p == 0
        # residue class is unique since gcd(12, p) = 1
        assert [x for x in range(p) if (12 * x - i) % p == 0] == [r]
        assert in_I(Fraction(r, p)), (i, p)
    print("4. small-scale residue claims verified")

    # 5a. Theorem statements, exact integer arithmetic, n = 0..60.
    for n in range(61):
        val = a_factorial(n)
        assert val % (6 * n - 1) == 0
        assert val % (12 * n - 1) == 0
        assert val % (8 * n + 1) == 0
        assert (35 * val) % ((6 * n - 1) * (12 * n - 1) * (8 * n + 1)) == 0
        assert (35 * val) % (12 * n - 5) == 0
        assert (77 * val) % (12 * n - 7) == 0
        assert (19019 * val) % (12 * n - 11) == 0
        assert (95095 * val) % prod(12 * n - i for i in (1, 5, 7, 11)) == 0
    print("5a. all statements hold exactly for n = 0..60")

    # 5b. Valuation scan over a wider range (adversarial: primes that
    #     divide several factors at once are included automatically).
    for n in range(1, 5001):
        triple = (6 * n - 1) * (12 * n - 1) * (8 * n + 1)
        quad = prod(12 * n - i for i in (1, 5, 7, 11))
        for p in primes_upto(50):
            va = vp_a_formula(n, p)
            assert vp_int(triple, p) <= va + vp_int(35, p), (n, p)
            assert vp_int(quad, p) <= va + vp_int(95095, p), (n, p)
            assert vp_int(12 * n - 5, p) <= va + vp_int(35, p), (n, p)
            assert vp_int(12 * n - 7, p) <= va + vp_int(77, p), (n, p)
            assert vp_int(12 * n - 11, p) <= va + vp_int(19019, p), (n, p)
    print("5b. valuation scan holds for n <= 5000, primes <= 50")

    # 6. Sharpness of the constants, prime by prime.
    for p, n in [(5, 3), (7, 1), (11, 7), (13, 2), (19, 12)]:
        quad = prod(12 * n - i for i in (1, 5, 7, 11))
        assert vp_int(quad, p) - vp_a_formula(n, p) == 1, (p, n)
    for p, n in [(5, 3), (7, 6)]:
        triple = (6 * n - 1) * (12 * n - 1) * (8 * n + 1)
        assert vp_int(triple, p) - vp_a_formula(n, p) == 1, (p, n)
    print("6. every prime factor of 35 and 95095 is needed")

    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
