#!/usr/bin/env python3
"""Finite sanity certificate for OEIS A307740.

The proof in note.md is analytic and covers every positive integer k;
this script only checks the statement computationally in a finite range
and against the initial terms recorded in the OEIS, using two independent
implementations of sigma and tau:

  1. a divisor sieve for all k <= 200000;
  2. trial-division factorisation for the 27 multiply-perfect numbers
     listed in OEIS A007691 (up to 403031236608).

It also verifies the prime-wise characterisation of A307740 terms
(Lemma in note.md) for all k <= 5000.

Standard library only. Run: python3 certificate.py
"""

import math

# Initial terms of A307740 as recorded in the OEIS (all terms <= 10000).
OEIS_TERMS_LE_10000 = [
    1, 2, 6, 12, 24, 28, 40, 84, 120, 252, 360, 496, 672,
    2480, 3276, 4680, 7440, 8128,
]

# Multiply-perfect numbers listed in OEIS A007691.
A007691_TERMS = [
    1, 6, 28, 120, 496, 672, 8128, 30240, 32760, 523776, 2178540,
    23569920, 33550336, 45532800, 142990848, 459818240, 1379454720,
    1476304896, 8589869056, 14182439040, 31998395520, 43861478400,
    51001180160, 66433720320, 137438691328, 153003540480, 403031236608,
]


def sieve_sigma_tau(n):
    """sigma[k], tau[k] for 0 <= k <= n by a divisor sieve."""
    sigma = [0] * (n + 1)
    tau = [0] * (n + 1)
    for d in range(1, n + 1):
        for m in range(d, n + 1, d):
            sigma[m] += d
            tau[m] += 1
    return sigma, tau


def primes_upto(n):
    is_prime = [True] * (n + 1)
    is_prime[0] = is_prime[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if is_prime[i]:
            for j in range(i * i, n + 1, i):
                is_prime[j] = False
    return [i for i, ok in enumerate(is_prime) if ok]


def sigma_tau_by_factorisation(n, primes):
    """sigma(n), tau(n) from the prime factorisation (trial division)."""
    if n == 1:
        return 1, 1
    x, sigma, tau = n, 1, 1
    for p in primes:
        if p * p > x:
            break
        if x % p == 0:
            e, pw = 0, 1
            while x % p == 0:
                x //= p
                e += 1
                pw *= p
            sigma *= (pw * p - 1) // (p - 1)
            tau *= e + 1
    if x > 1:
        sigma *= 1 + x
        tau *= 2
    return sigma, tau


def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def main():
    n_max = 200_000
    sigma, tau = sieve_sigma_tau(n_max)

    # Boundary values.
    assert (sigma[1], tau[1]) == (1, 1)
    assert math.lcm(tau[1], sigma[1]) % 1 == 0

    # Sieve range: every multiply-perfect k <= n_max is an A307740 term.
    multiply_perfect = [k for k in range(1, n_max + 1) if sigma[k] % k == 0]
    terms = [k for k in range(1, n_max + 1)
             if math.lcm(tau[k], sigma[k]) % k == 0]
    assert set(multiply_perfect) <= set(terms), multiply_perfect
    assert [k for k in terms if k <= 10_000] == OEIS_TERMS_LE_10000
    print(f"sieve k <= {n_max}: multiply-perfect = {multiply_perfect}")
    print(f"sieve k <= {n_max}: {len(terms)} A307740 terms, "
          f"all multiply-perfect numbers among them: OK")
    print("terms <= 10000 match the OEIS initial segment: OK")

    # Lemma (note.md): k is a term iff r(k) | tau(k), where r(k) is the
    # product of p**v_p(k) over primes p with v_p(k) > v_p(sigma(k)).
    primes = primes_upto(700_000)
    for k in range(1, 5001):
        r, x = 1, k
        for p in primes:
            if p * p > x:
                break
            if x % p == 0:
                e = vp(k, p)
                if e > vp(sigma[k], p):
                    r *= p ** e
                while x % p == 0:
                    x //= p
        if x > 1 and vp(sigma[k], x) == 0:
            r *= x
        assert (math.lcm(tau[k], sigma[k]) % k == 0) == (tau[k] % r == 0), k
    print("prime-wise characterisation verified for k <= 5000: OK")

    # Independent implementation: factorisation check of every
    # multiply-perfect number listed in A007691.
    for k in A007691_TERMS:
        s, t = sigma_tau_by_factorisation(k, primes)
        assert s % k == 0, (k, s)            # k is multiply-perfect
        assert math.lcm(t, s) % k == 0, (k, t, s)  # k is an A307740 term
    print(f"all {len(A007691_TERMS)} listed A007691 terms verified by "
          f"factorisation (largest {A007691_TERMS[-1]}): OK")

    print("certificate: all checks passed")


if __name__ == "__main__":
    main()
