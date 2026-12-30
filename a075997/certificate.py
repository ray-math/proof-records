"""Certificate for OEIS A075997.

Three independent implementations are compared:
  1. the alternating floor sum a(n),
  2. the literal residue sum sum_{k=1}^{n-1} f(n+k, n-k),
  3. the count of 1 <= k < n with floor(n/k) even (the intermediate
     quantity in the proof).
"""

# Terms of A075997 for n = 0, 1, 2, ... as listed in the entry.
OEIS_TERMS = [
    0, 0, 1, 0, 2, 1, 2, 1, 4, 2, 3, 2, 5, 4, 5, 2, 6, 5, 6, 5,
    8, 5, 6, 5, 10, 8, 9, 6, 9, 8, 9, 8, 13, 10, 11, 8, 12, 11,
    12, 9, 14, 13, 14, 13, 16, 11, 12, 11, 18, 16, 17, 14, 17, 16,
    17, 14, 19, 16, 17, 16, 21, 20, 21, 16, 22, 19, 20, 19, 22, 19,
    20, 19, 26, 25, 26, 21, 24, 21, 22, 21,
]


def alternating_sum(n):
    total = 0
    j = 2
    while j <= n:
        total += (n // j) if j % 2 == 0 else -(n // j)
        j += 1
    return total


def f(a, b):
    d = abs(a - b)
    assert d > 0
    return 1 if (a + b) % d != (a % d) + (b % d) else 0


def residue_sum(n):
    return sum(f(n + k, n - k) for k in range(1, n))


def even_quotient_count(n):
    return sum(1 for k in range(1, n) if (n // k) % 2 == 0)


def check(n):
    a = alternating_sum(n)
    r = residue_sum(n)
    e = even_quotient_count(n)
    assert a == r == e, (n, a, r, e)
    return a


def main():
    # Boundary and small cases, including n = 0, 1 (empty sum).
    for n, expected in enumerate(OEIS_TERMS):
        assert check(n) == expected, n

    # Exhaustive range.
    limit = 2000
    for n in range(limit + 1):
        check(n)

    # Large spot values (each check is O(n)).
    large = [10_000, 99_991, 100_000, 999_983, 1_000_000]
    values = {n: check(n) for n in large}

    print(f"OEIS terms matched: n = 0..{len(OEIS_TERMS) - 1}")
    print(f"exhaustive check passed: n = 0..{limit}")
    print(f"large values: {values}")
    print("all checks passed")


if __name__ == "__main__":
    main()
