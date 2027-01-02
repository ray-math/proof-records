#!/usr/bin/env python3
"""Certificate checks for the jump-length 8 simultaneous phi/sigma theorem.

The analytic proof is in note.md.  This script is an independent finite check:
it sieves phi, sigma, Omega, primality, and squarefreeness; verifies the
pattern formulas by direct divisor enumeration; and verifies the two algebra
identities used in the proof by integer substitution.
"""

from fractions import Fraction
from math import gcd, isqrt


LIMIT = 1_000_000
EXTRA = 1_000


def sieve(limit):
    size = limit + EXTRA
    is_prime = bytearray(b"\x01") * size
    is_prime[0:2] = b"\x00\x00"
    for p in range(2, isqrt(size) + 1):
        if is_prime[p]:
            start = p * p
            step = p
            is_prime[start:size:step] = b"\x00" * (((size - 1 - start) // step) + 1)

    primes = [i for i in range(2, size) if is_prime[i]]

    phi = list(range(size))
    sigma = [0] * size
    omega_big = [0] * size
    squarefree = bytearray(b"\x01") * size
    squarefree[0] = 0

    for p in primes:
        for m in range(p, size, p):
            phi[m] -= phi[m] // p
        power = p
        while power < size:
            for m in range(power, size, power):
                omega_big[m] += 1
            if power > (size - 1) // p:
                break
            power *= p
        pp = p * p
        if pp < size:
            for m in range(pp, size, pp):
                squarefree[m] = 0

    for d in range(1, size):
        for m in range(d, size, d):
            sigma[m] += d

    return primes, is_prime, phi, sigma, omega_big, squarefree


def jump_solutions(limit, h, is_prime, phi, sigma):
    return [
        n
        for n in range(4, limit + 1)
        if not is_prime[n]
        and not is_prime[n + h]
        and phi[n + h] - phi[n] == h
        and sigma[n + h] - sigma[n] == h
    ]


def brute_phi_sigma(n):
    phi = sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)
    sigma = sum(d for d in range(1, n + 1) if n % d == 0)
    return phi, sigma


def check_pattern_formulas(primes):
    small_primes = [p for p in primes if p <= 47]
    checked = 0

    def verify(n, d_value, c_value):
        nonlocal checked
        phi, sigma = brute_phi_sigma(n)
        assert Fraction(sigma + phi, 2) - n == d_value, (n, sigma, phi, d_value)
        assert n - phi == c_value, (n, phi, c_value)
        checked += 1

    for p in small_primes:
        verify(p * p, Fraction(1, 2), p)
        verify(p**3, Fraction(p + 1, 2), p * p)
        for q in small_primes:
            if q == p:
                continue
            if p < q:
                verify(p * q, Fraction(1, 1), p + q - 1)
            verify(p * p * q, Fraction(2 * p + q + 1, 2), p * (p + q - 1))
            for r in small_primes:
                if p < q < r:
                    n = p * q * r
                    if n <= 5000:
                        verify(
                            n,
                            Fraction(p + q + r, 1),
                            p * q + p * r + q * r - (p + q + r) + 1,
                        )
    return checked


def check_algebra_identities():
    checked = 0

    # p^2 q versus r^2 s: after substituting s = 2p + q - 2r, the
    # c-equality difference factors as (p - r)(p + q - r - 1).
    for p in range(2, 120):
        for q in range(2, 120):
            for r in range(2, 120):
                s = 2 * p + q - 2 * r
                lhs = p * (p + q - 1) - r * (r + s - 1)
                rhs = (p - r) * (p + q - r - 1)
                assert lhs == rhs
                checked += 1

    # Expansion (12) in note.md, with S = 5p + u, q = 2S - 2p - 1, and
    # e2 = (2p + 1)S - (p + 1)^2.
    for p in range(3, 1000):
        coeff_u2 = 2 * p * p - 4 * p - 1
        coeff_u = 18 * p**3 - 33 * p * p - 2 * p - 25
        const = 39 * p**4 - 69 * p**3 + 9 * p * p - 129 * p - 1
        assert coeff_u2 > 0 and coeff_u > 0 and const > 0
        for u in (1, 2, 3, 10, 100):
            S = 5 * p + u
            q = 2 * S - 2 * p - 1
            e2 = (2 * p + 1) * S - (p + 1) ** 2
            lhs = 3 * S * (p * p * q - 9) - e2 * e2
            rhs = coeff_u2 * u * u + coeff_u * u + const
            assert lhs == rhs
            assert lhs > 0
            checked += 1

    return checked


def main():
    primes, is_prime, phi, sigma, omega_big, squarefree = sieve(LIMIT)

    h8 = jump_solutions(LIMIT, 8, is_prime, phi, sigma)
    h8_squarefree = [n for n in h8 if squarefree[n] and squarefree[n + 8]]
    h8_low_omega = [
        n for n in h8 if omega_big[n] <= 3 and omega_big[n + 8] <= 3
    ]

    h12 = jump_solutions(LIMIT, 12, is_prime, phi, sigma)
    h16 = jump_solutions(LIMIT, 16, is_prime, phi, sigma)
    h320 = jump_solutions(LIMIT, 320, is_prime, phi, sigma)

    assert h8 == []
    assert h8_squarefree == []
    assert h8_low_omega == []
    assert h12 == [65, 209, 11009, 38009, 680609]
    assert h16 == [39]
    assert h320 == [7337]

    pattern_checks = check_pattern_formulas(primes)
    algebra_checks = check_algebra_identities()

    print(f"limit={LIMIT}")
    print(f"h8_solutions={len(h8)}")
    print(f"h8_squarefree_solutions={len(h8_squarefree)}")
    print(f"h8_omega_le_3_solutions={len(h8_low_omega)}")
    print(f"h12_solutions={h12}")
    print(f"h16_solutions={h16}")
    print(f"h320_solutions={h320}")
    print(f"pattern_formula_checks={pattern_checks}")
    print(f"algebra_identity_checks={algebra_checks}")
    print("PASS")


if __name__ == "__main__":
    main()
