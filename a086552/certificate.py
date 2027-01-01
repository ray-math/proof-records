#!/usr/bin/env python3
"""Certificate for the A086552 part (2) counterexample.

Checks, by two independent divisor-count computations, that x = 983040 is
the least integer x >= 2 with tau(x) = 17 * tau(x - 1), and that
x - 1 = 983039 = 241 * 4079 is composite.
"""

from math import isqrt

LIMIT = 983040
RATIO = 17


def tau_by_multiples(limit):
    """tau[m] = number of positive divisors of m, counted by multiples."""
    tau = [0] * (limit + 1)
    for d in range(1, limit + 1):
        for multiple in range(d, limit + 1, d):
            tau[multiple] += 1
    return tau


def tau_by_factorization(limit):
    """tau[m] computed from prime exponents via a smallest-prime-factor sieve."""
    spf = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:  # p is prime
            start = p * p
            for multiple in range(start, limit + 1, p):
                if spf[multiple] == multiple:
                    spf[multiple] = p

    tau = [0] * (limit + 1)
    tau[1] = 1
    for m in range(2, limit + 1):
        n = m
        value = 1
        while n > 1:
            p = spf[n]
            exponent = 0
            while n % p == 0:
                n //= p
                exponent += 1
            value *= exponent + 1
        tau[m] = value
    return tau


def tau_bruteforce(m):
    """Direct divisor count for a single integer."""
    count = 0
    for d in range(1, isqrt(m) + 1):
        if m % d == 0:
            count += 1 if d * d == m else 2
    return count


def is_prime(m):
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def main():
    tau_a = tau_by_multiples(LIMIT)
    tau_b = tau_by_factorization(LIMIT)
    assert tau_a == tau_b, "the two tau tables disagree"

    hits = [x for x in range(2, LIMIT + 1) if tau_a[x] == RATIO * tau_a[x - 1]]
    assert hits == [LIMIT], f"unexpected hits for ratio {RATIO}: {hits}"

    # Boundary / edge case mentioned in the note.
    assert tau_a[1] == 1 and tau_a[2] == 2
    assert tau_a[2] == 2 * tau_a[1]

    # Factorizations and divisor counts at the counterexample.
    assert LIMIT == 2**16 * 3 * 5
    assert LIMIT - 1 == 241 * 4079
    assert is_prime(241) and is_prime(4079)
    assert not is_prime(LIMIT - 1)
    assert tau_a[LIMIT] == (16 + 1) * (1 + 1) * (1 + 1) == 68
    assert tau_a[LIMIT - 1] == (1 + 1) * (1 + 1) == 4
    assert tau_bruteforce(LIMIT) == 68
    assert tau_bruteforce(LIMIT - 1) == 4
    assert tau_a[LIMIT] == RATIO * tau_a[LIMIT - 1]

    print(f"least x >= 2 with tau(x) = {RATIO} * tau(x-1): x = {LIMIT}")
    print(f"tau({LIMIT}) = {tau_a[LIMIT]}, tau({LIMIT - 1}) = {tau_a[LIMIT - 1]}")
    print(f"{LIMIT} = 2^16 * 3 * 5")
    print(f"{LIMIT - 1} = 241 * 4079 (composite)")
    print("PASS")


if __name__ == "__main__":
    main()
