#!/usr/bin/env python3
"""Exact-arithmetic sanity check for the two binomial-sum identities
recorded in OEIS A365028 (see note.md).  Standard library only.

This is a sanity check over a finite range; the proof is analytic.
"""
from fractions import Fraction
from math import comb, factorial


def gbinom(z, m):
    """Generalised binomial coefficient C(z, m) for integer m >= 0,
    z a Fraction, computed by the product formula."""
    assert m >= 0
    num = Fraction(1)
    for i in range(m):
        num *= z - i
    return num / factorial(m)


def lhs1_theorem(n, a):
    return sum(
        (-1) ** (n + k) * comb(n, k) * gbinom(a + k - 1, n) * gbinom(a + n + k - 1, n)
        for k in range(n + 1)
    )


def lhs2_theorem(n, a, b):
    return sum(
        (-1) ** k * comb(2 * n, k) * gbinom(a + k - 1, n) * gbinom(b + k - 1, n)
        for k in range(2 * n + 1)
    )


def finite_difference_at_zero(values):
    """Iterated forward difference Delta^m f(0) from f(0..m),
    computed by a difference table (independent of the sum formula)."""
    row = list(values)
    while len(row) > 1:
        row = [row[i + 1] - row[i] for i in range(len(row) - 1)]
    return row[0]


def main():
    checks = 0

    # Theorem 1: arbitrary parameter a, including n = 0, a = 0,
    # negative and half-integer a.
    a_values = [Fraction(v) for v in (-5, -2, -1, 0, 1, 2, 3, 7)]
    a_values += [Fraction(-3, 2), Fraction(1, 2), Fraction(5, 2), Fraction(7, 3)]
    for n in range(0, 31):
        for a in a_values:
            lhs = lhs1_theorem(n, a)
            rhs = comb(2 * n, n) * gbinom(a + n - 1, n)
            assert lhs == rhs, (n, a, lhs, rhs)
            checks += 1

    # Identity (1) as displayed: n >= 1, x != -1, including x = 0.
    x_values = [Fraction(v) for v in (-4, -2, 0, 1, 2, 3, 5)]
    x_values += [Fraction(-1, 2), Fraction(1, 2), Fraction(3, 2), Fraction(-5, 3)]
    for n in range(1, 31):
        for x in x_values:
            lhs = lhs1_theorem(n, x * n)
            rhs = x / (x + 1) * gbinom((x + 1) * n, n) * comb(2 * n, n)
            assert lhs == rhs, (n, x, lhs, rhs)
            checks += 1

    # Edge case: displayed form (1) fails at n = 0 (LHS = 1, RHS = x/(x+1)).
    for x in x_values:
        assert lhs1_theorem(0, Fraction(0)) == 1
        assert x / (x + 1) != 1
        checks += 1

    # Theorem 2: arbitrary parameters a, b, including n = 0.
    for n in range(0, 26):
        for a in a_values:
            for b in (Fraction(-2), Fraction(0), Fraction(1, 2), Fraction(4)):
                lhs = lhs2_theorem(n, a, b)
                rhs = Fraction(comb(2 * n, n))
                assert lhs == rhs, (n, a, b, lhs, rhs)
                checks += 1

    # Identity (2) as displayed: a = x*n, b = y*n.
    for n in range(0, 26):
        for x in x_values:
            for y in (Fraction(-1), Fraction(0), Fraction(2), Fraction(7, 2)):
                lhs = lhs2_theorem(n, x * n, y * n)
                assert lhs == comb(2 * n, n), (n, x, y, lhs)
                checks += 1

    # Independent recomputation via finite-difference tables.
    for n in range(0, 13):
        for a in (Fraction(-1), Fraction(0), Fraction(3, 2), Fraction(5)):
            q_values = [gbinom(a + k - 1, n) * gbinom(a + n + k - 1, n)
                        for k in range(n + 1)]
            assert finite_difference_at_zero(q_values) == lhs1_theorem(n, a)
            checks += 1
        for a, b in ((Fraction(1), Fraction(2)), (Fraction(-3, 2), Fraction(7, 3))):
            p_values = [gbinom(a + k - 1, n) * gbinom(b + k - 1, n)
                        for k in range(2 * n + 1)]
            assert finite_difference_at_zero(p_values) == comb(2 * n, n)
            checks += 1

    # Spot values mentioned in note.md (x = 1 case).
    assert lhs1_theorem(2, Fraction(2)) == 18
    assert lhs1_theorem(3, Fraction(3)) == 200
    assert lhs1_theorem(6, Fraction(6)) == 426888
    checks += 3

    print(f"PASS ({checks} exact checks)")


if __name__ == "__main__":
    main()
