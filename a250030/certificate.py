#!/usr/bin/env python3
"""Finite certificate for OEIS A250030, Ianakiev Conjecture 2.

Verifies, with exact integer arithmetic:
  1. The conjecture for 5 < n <= 5000 (n not in {8, 9}):
     n does not divide S(n), where S(n) is the orbit sum under
     f(m) = sum_{p^e || m} (p + e), excluding the final 5.
  2. The base cases (m <= 1000) of the orbit-sum bounds used in the proof:
       S(m) <= 3.5 m + 130   (m prime)
       S(m) <= 2.5 m + 120   (m = 2q, q prime)
       S(m) <= 2 m + 100     (m other composite)
     for m > 5.
  3. Sanity checks of the f-bounds (not part of the proof) up to 200000.
"""
from functools import lru_cache
import sys

sys.setrecursionlimit(10000)


def sieve(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


N = 200000
SPF = sieve(N)


def is_prime(n):
    return n >= 2 and SPF[n] == n


def f(m):
    s = 0
    while m > 1:
        p = SPF[m]
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        s += p + e
    return s


@lru_cache(maxsize=None)
def S(n):
    if n == 5:
        return 0
    return n + S(f(n))


def check(cond, msg=""):
    if not cond:
        raise AssertionError(msg)


def main():
    # 1. Conjecture up to 5000.
    bad = [n for n in range(6, 5001) if n not in (8, 9) and S(n) % n == 0]
    check(not bad, f"counterexamples: {bad}")
    # Exceptions really are exceptions.
    check(S(8) == 8 and S(9) == 9)
    print("conjecture verified for 5 < n <= 5000 (except n = 8, 9)")

    # 2. Base cases of the S-bounds, m <= 1000. Multiply by 2 to stay integral.
    for m in range(6, 1001):
        if is_prime(m):
            check(2 * S(m) <= 7 * m + 260, m)
        elif m % 2 == 0 and is_prime(m // 2):
            check(2 * S(m) <= 5 * m + 240, m)
        else:
            check(S(m) <= 2 * m + 100, m)
    print("S-bound base cases verified for 5 < m <= 1000")

    # 3. Sanity checks of f-bounds up to 200000 (proof is in note.md).
    for m in range(6, N + 1):
        if is_prime(m):
            continue
        check(2 * f(m) <= m + 8, m)                      # f(m) <= m/2 + 4
        if not (m % 2 == 0 and is_prime(m // 2)):
            check(3 * f(m) <= m + 15, m)                 # f(m) <= m/3 + 5
            if not (m % 3 == 0 and is_prime(m // 3)):
                check(4 * f(m) <= m + 28, m)             # f(m) <= m/4 + 7
    print("f-bound sanity checks passed up to 200000")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
