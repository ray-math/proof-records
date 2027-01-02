#!/usr/bin/env python3
"""Exact-integer certificate for the two OEIS A378145 conjectures.

Checks (all with exact integer / rational arithmetic):
  1. The explicit formula reproduces the 66 listed terms (rows n = 0..10)
     and is integral for n <= 60.
  2. The coefficient formula T(n,k) = [x^(n-k)] (1 + x*C(x)) * C(x)^k,
     computed by independent power-series convolution from C = 1 + x*C^2,
     agrees with the explicit formula for n <= 60.
  3. Conjecture 1 for 0 <= k <= n <= 40 and 1 <= m <= 20.
  4. Conjecture 2 for 0 <= n <= 120.
  5. Independent cross-check: (-1)^(n-k) T(n,k) inverts the A004070
     triangle A(n,k) = sum_{m=0}^{n-k} binomial(k, m), for n,k <= 25,
     in both multiplication orders.
  6. Edge cases: n = k = 0, d = n - k in {0, 1}, k = 0, m = 1.
"""
from fractions import Fraction
from math import comb


def T_explicit(n, k):
    """OEIS explicit formula, returned as an exact Fraction."""
    if k < 0 or k > n:
        return Fraction(0)
    if k == n:
        return Fraction(1)
    return Fraction(
        comb(2 * n - k, n) * (n * (3 * k + 1) - 2 * k * (k + 1)),
        (2 * n - k) * (2 * n - k - 1),
    )


def T(n, k):
    v = T_explicit(n, k)
    assert v.denominator == 1, (n, k, v)
    return v.numerator


def a000108(n):
    return comb(2 * n, n) // (n + 1)


# ---- 1. Listed terms and integrality -------------------------------------
listed = [
    1,
    1, 1,
    1, 2, 1,
    2, 4, 3, 1,
    5, 10, 8, 4, 1,
    14, 28, 23, 13, 5, 1,
    42, 84, 70, 42, 19, 6, 1,
    132, 264, 222, 138, 68, 26, 7, 1,
    429, 858, 726, 462, 240, 102, 34, 8, 1,
    1430, 2860, 2431, 1573, 847, 385, 145, 43, 9, 1,
    4862, 9724, 8294, 5434, 3003, 1430, 583, 198, 53, 10, 1,
]
flat = [T(n, k) for n in range(11) for k in range(n + 1)]
assert flat == listed, "listed terms mismatch"
integral_count = 0
for n in range(61):
    for k in range(n + 1):
        T(n, k)  # asserts integrality
        integral_count += 1

# ---- 2. Coefficient formula by independent series convolution ------------
N = 60
# A000108 coefficients from C = 1 + x C^2 by convolution (no closed form).
cat = [0] * (N + 1)
cat[0] = 1
for n in range(1, N + 1):
    cat[n] = sum(cat[i] * cat[n - 1 - i] for i in range(n))
assert cat == [a000108(n) for n in range(N + 1)]
# Powers C^k truncated to degree N, by repeated convolution.
powers = [[1] + [0] * N]  # C^0
for _ in range(1, N + 2):
    prev = powers[-1]
    cur = [0] * (N + 1)
    for i in range(N + 1):
        if prev[i]:
            for j in range(N + 1 - i):
                cur[i + j] += prev[i] * cat[j]
    powers.append(cur)


def T_coeff(n, k):
    d = n - k
    # [x^d] C^k + [x^(d-1)] C^(k+1)
    return powers[k][d] + (powers[k + 1][d - 1] if d >= 1 else 0)


coeff_count = 0
for n in range(N + 1):
    for k in range(n + 1):
        assert T_coeff(n, k) == T(n, k), (n, k)
        coeff_count += 1

# Lemma coefficient formula [x^d] C^k = k/(2d+k) * binomial(2d+k, d), d >= 1.
lemma_count = 0
for k in range(0, N + 1):
    for d in range(1, N + 1):
        lhs = Fraction(powers[k][d])
        rhs = Fraction(k * comb(2 * d + k, d), 2 * d + k)
        assert lhs == rhs, (k, d)
        lemma_count += 1

# ---- 3. Conjecture 1 ------------------------------------------------------
conj1_count = 0
for n in range(41):
    row = [T(n, k) for k in range(n + 1)]
    for k in range(n + 1):
        for m in range(1, 21):
            lhs = sum(comb(i + m - 1, i) * row[i + k] for i in range(n - k + 1))
            rhs = T(n + m, m + k)
            assert lhs == rhs, (n, k, m, lhs, rhs)
            conj1_count += 1

# ---- 4. Conjecture 2 ------------------------------------------------------
conj2_count = 0
for n in range(121):
    lhs = sum((1 + k // 2) * T(n, k) for k in range(n + 1))
    assert lhs == a000108(n + 1), (n, lhs, a000108(n + 1))
    conj2_count += 1

# ---- 5. Matrix-inverse cross-check (independent characterization) --------
def a004070_triangle(n, k):
    if k < 0 or k > n:
        return 0
    return sum(comb(k, m) for m in range(n - k + 1))


def signed_T(n, k):
    if k < 0 or k > n:
        return 0
    return ((-1) ** (n - k)) * T(n, k)


inverse_count = 0
for n in range(26):
    for k in range(26):
        delta = 1 if n == k else 0
        prod1 = sum(a004070_triangle(n, j) * signed_T(j, k) for j in range(26))
        prod2 = sum(signed_T(n, j) * a004070_triangle(j, k) for j in range(26))
        assert prod1 == delta and prod2 == delta, (n, k, prod1, prod2)
        inverse_count += 1

# ---- 6. Edge cases ---------------------------------------------------------
assert T(0, 0) == 1
for m in range(1, 31):
    # n = k = 0 in Conjecture 1
    assert comb(m - 1, 0) * T(0, 0) == T(m, m) == 1
for n in range(31):
    assert T(n, n) == 1                      # d = 0
    if n >= 1:
        assert T(n, n - 1) == n              # d = 1
        assert T(n, 0) == a000108(n - 1)     # k = 0
    # m = 1 in Conjecture 1: plain row-tail sum
    for k in range(n + 1):
        assert sum(T(n, i + k) for i in range(n - k + 1)) == T(n + 1, k + 1)

print("PASS")
print(f"listed_terms={len(listed)} integral_entries={integral_count}")
print(f"coefficient_formula_entries={coeff_count} lemma_coefficients={lemma_count}")
print(f"conjecture1_cases={conj1_count} (0<=k<=n<=40, 1<=m<=20)")
print(f"conjecture2_cases={conj2_count} (0<=n<=120)")
print(f"matrix_inverse_entries={inverse_count} (both orders, n,k<=25)")
print("edge_cases=n=k=0, d=0, d=1, k=0, m=1 all checked")
