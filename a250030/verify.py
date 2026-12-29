#!/usr/bin/env python3
"""Finite check for OEIS A250030 Conjecture 2 proof, n <= 2000.

Verifies, for 6 <= n <= 2000:
  * the f-orbit reaches 5 (terms stay >= 5),
  * n does not divide S(n), except n = 8, 9,
  * S-bounds (A) S(m) <= 4m+120, (B) even m: 2S(m) <= 5m+120,
    (C) odd composite m: 6S(m) <= 11m+480,
    (E) even m with m/2 composite: S(m) <= 2m+40,
  * f-bounds (F1) composite m: 2f(m) <= m+8,
    (F2) composite m not twice a prime: 3f(m) <= m+15.
"""
N = 2000

def factor(m):
    d = {}
    t = m
    p = 2
    while p * p <= t:
        while t % p == 0:
            d[p] = d.get(p, 0) + 1
            t //= p
        p += 1 if p == 2 else 2
    if t > 1:
        d[t] = d.get(t, 0) + 1
    return d

def f(m):
    return sum(p + e for p, e in factor(m).items())

def is_prime(n):
    if n < 2:
        return False
    p = 2
    while p * p <= n:
        if n % p == 0:
            return False
        p += 1 if p == 2 else 2
    return True

def S(n):
    total = 0
    x = n
    steps = 0
    while x != 5:
        assert x >= 5, (n, x)
        total += x
        x = f(x)
        steps += 1
        assert steps < 1000, n
    return total

assert f(4) == 4 <= 4 / 2 + 4  # (F1) base case m = 4
for m in range(6, N + 1):
    s = S(m)
    if m not in (8, 9):
        assert s % m != 0, ("main", m, s)
    assert s <= 4 * m + 120, ("A", m, s)
    if m % 2 == 0:
        assert 2 * s <= 5 * m + 120, ("B", m, s)
        if not is_prime(m // 2):
            assert s <= 2 * m + 40, ("E", m, s)
    elif not is_prime(m):
        assert 6 * s <= 11 * m + 480, ("C", m, s)
    if not is_prime(m):
        assert 2 * f(m) <= m + 8, ("F1", m, f(m))
        if not (m % 2 == 0 and is_prime(m // 2)):
            assert 3 * f(m) <= m + 15, ("F2", m, f(m))

print(f"All checks passed for 6 <= n <= {N}.")
