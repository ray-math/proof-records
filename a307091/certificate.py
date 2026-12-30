"""Numerical certificate for the A307091 supercongruence.

Checks, with exact integer / rational arithmetic only:
  1. initial terms against the recorded sequence;
  2. an independent Gaussian-integer implementation of a(n);
  3. the literal conjectured congruence on a finite range;
  4. the stronger one-step estimate proved in note.md;
  5. the binomial-square lemma used in the proof;
  6. the 3-adic harmonic-sum bounds used for p = 3;
  7. instances of the classical binomial congruence cited for p >= 5.

These finite checks are sanity checks only; the proof in note.md is
analytic and covers all cases.
"""

import math
from fractions import Fraction


def vp(n, p):
    """p-adic valuation of a nonzero integer; vp(0) = +infinity (large)."""
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(x, p):
    return vp(x.numerator, p) - vp(x.denominator, p)


def a(n):
    """a(n) = sum_k (-1)^k binom(n, 2k)^2, direct definition."""
    return sum((-1) ** k * math.comb(n, 2 * k) ** 2
               for k in range(n // 2 + 1))


def a_gaussian(n):
    """Independent implementation: a(n) = Re sum_j i^j binom(n, j)^2."""
    re = 0
    for j in range(n + 1):
        c = math.comb(n, j) ** 2
        if j % 4 == 0:
            re += c
        elif j % 4 == 2:
            re -= c
    return re


def primes_upto(limit):
    sieve = [True] * (limit + 1)
    out = []
    for i in range(2, limit + 1):
        if sieve[i]:
            out.append(i)
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return out


def main():
    counts = {}

    # 1. Initial terms.
    recorded = [1, 1, 0, -8, -34, -74, 0, 736, 3334, 7606, 0,
                -80464, -372436, -864772, 0]
    assert [a(n) for n in range(len(recorded))] == recorded
    counts["initial terms"] = len(recorded)

    # 2. Independent implementation.
    for n in range(0, 61):
        assert a(n) == a_gaussian(n), n
    counts["gaussian cross-check n<=60"] = 61

    # 3. Literal conjecture: a(n p^r) == a(n p^(r-1)) (mod p^(2r)),
    #    p >= 3 prime, n, r >= 1.  Finite range with n p^r <= 1500.
    cases = 0
    for p in primes_upto(31):
        if p < 3:
            continue
        for n in range(1, 31):
            for r in range(1, 5):
                if n * p ** r > 1500:
                    continue
                diff = a(n * p ** r) - a(n * p ** (r - 1))
                assert vp(diff, p) >= 2 * r, (p, n, r)
                cases += 1
    counts["literal congruence cases"] = cases

    # 4. Stronger one-step estimate: v_p(a(pT) - a(T)) >= 2 v_p(T) + 2.
    cases = 0
    for p in [3, 5, 7, 11, 13]:
        for T in range(1, 81):
            diff = a(p * T) - a(T)
            assert vp(diff, p) >= 2 * vp(T, p) + 2, (p, T)
            cases += 1
    counts["one-step estimate cases"] = cases

    # 5. Binomial-square lemma:
    #    v_p(binom(pT, pU)^2 - binom(T, U)^2) >= 2 v_p(T) + 2.
    cases = 0
    for p in [3, 5, 7, 11]:
        for T in range(1, 61):
            for U in range(0, T + 1):
                A = math.comb(p * T, p * U)
                B = math.comb(T, U)
                assert vp(A * A - B * B, p) >= 2 * vp(T, p) + 2, (p, T, U)
                cases += 1
    counts["binomial-square lemma cases"] = cases

    # 6. 3-adic harmonic bounds: for H_m(U) = sum_{s<=3U, 3∤s} s^(-m)
    #    and alpha = v_3(U):
    #      v_3(H_m(U)) >= alpha       (m even)
    #      v_3(H_m(U)) >= 1 + 2 alpha (m odd)
    cases = 0
    for U in range(1, 61):
        alpha = vp(U, 3)
        for m in range(1, 13):
            H = sum(Fraction(1, s ** m)
                    for s in range(1, 3 * U + 1) if s % 3 != 0)
            bound = alpha if m % 2 == 0 else 1 + 2 * alpha
            assert vp_frac(H, 3) >= bound, (U, m)
            cases += 1
    counts["harmonic bound cases"] = cases

    # 7. Instances of the classical congruence cited for p >= 5:
    #    v_p(binom(pT, pU) - binom(T, U)) >= 3 + v_p(T U (T-U)).
    cases = 0
    for p in [5, 7, 11, 13]:
        for T in range(2, 41):
            for U in range(1, T):
                A = math.comb(p * T, p * U)
                B = math.comb(T, U)
                bound = 3 + vp(T, p) + vp(U, p) + vp(T - U, p)
                assert vp(A - B, p) >= bound, (p, T, U)
                cases += 1
    counts["classical congruence instances"] = cases

    for name, count in counts.items():
        print(f"{name}: {count}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
