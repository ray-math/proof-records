#!/usr/bin/env python3
"""Numerical verification for A051709: f(n) = sigma(n) + phi(n) - 2n.

Checks, for all n <= N (default N = 2_000_000), using exact integer
arithmetic (linear sieve for phi, sigma, omega, squarefreeness):

  * if f(n) >= 3 then n <= (f(n) - 1)^3;
  * equality n = (f(n) - 1)^3 with f(n) >= 3 holds only for n = p^3
    (p prime), and does hold for every prime cube p^3 <= N;
  * stronger case bounds from the proof:
      - omega(n) = 2 and n not squarefree: (f(n) - 1)^3 >= 27 n;
      - omega(n) >= 3:                     f(n)^3 >= 216 n;
      - omega(n) = 2 and n squarefree:     f(n) = 2;
  * complete solution lists for k <= 30 (complete because the proved
    bound gives n <= 29^3 = 24389 << N), including the spot checks
    k = 8 -> {12, 343}, k = 12 -> {28, 45, 1331},
    k = 20 -> {24, 30, 117, 245, 6859}.
"""

import sys
from array import array
from collections import defaultdict


def linear_sieve(n):
    """Return (phi, sigma, omega, squarefree, primes) for 0..n."""
    phi = array("I", [0]) * (n + 1)
    sigma = array("I", [0]) * (n + 1)
    omega = bytearray(n + 1)
    squarefree = bytearray(b"\x01") * (n + 1)
    is_composite = bytearray(n + 1)
    # For the smallest prime power p^e dividing m: cnt = e,
    # pow_spf = p^e, sigma_pow = 1 + p + ... + p^e.
    cnt = bytearray(n + 1)
    pow_spf = array("I", [0]) * (n + 1)
    sigma_pow = array("I", [0]) * (n + 1)
    primes = []

    if n >= 1:
        phi[1] = 1
        sigma[1] = 1
        squarefree[1] = 1
    for i in range(2, n + 1):
        if not is_composite[i]:
            primes.append(i)
            phi[i] = i - 1
            sigma[i] = i + 1
            omega[i] = 1
            cnt[i] = 1
            pow_spf[i] = i
            sigma_pow[i] = i + 1
        for p in primes:
            m = i * p
            if m > n:
                break
            is_composite[m] = 1
            if i % p == 0:
                cnt[m] = cnt[i] + 1
                omega[m] = omega[i]
                squarefree[m] = 0
                phi[m] = phi[i] * p
                pow_spf[m] = pow_spf[i] * p
                sigma_pow[m] = sigma_pow[i] + pow_spf[m]
                sigma[m] = sigma[i] // sigma_pow[i] * sigma_pow[m]
                break
            cnt[m] = 1
            omega[m] = omega[i] + 1
            squarefree[m] = squarefree[i]
            phi[m] = phi[i] * (p - 1)
            pow_spf[m] = p
            sigma_pow[m] = p + 1
            sigma[m] = sigma[i] * (p + 1)
    return phi, sigma, omega, squarefree, primes


def main():
    n_max = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
    phi, sigma, omega, squarefree, primes = linear_sieve(n_max)
    prime_set = set(primes)

    violations = []
    equality_cases = []
    max_ratio = 0.0
    max_ratio_n = None
    solutions = defaultdict(list)  # k <= 30 -> [n, ...]

    for n in range(1, n_max + 1):
        f = sigma[n] + phi[n] - 2 * n
        if f < 0:
            violations.append((n, f, "f(n) < 0"))
        w = omega[n]
        if w == 2 and squarefree[n] and f != 2:
            violations.append((n, f, "omega=2 squarefree but f != 2"))
        if w == 2 and not squarefree[n] and (f - 1) ** 3 < 27 * n:
            violations.append((n, f, "omega=2 bound (f-1)^3 >= 27n fails"))
        if w >= 3 and f ** 3 < 216 * n:
            violations.append((n, f, "omega>=3 bound f^3 >= 216n fails"))
        if f >= 3:
            if n > (f - 1) ** 3:
                violations.append((n, f, "n > (f-1)^3"))
            ratio = n / (f - 1) ** 3
            if ratio > max_ratio:
                max_ratio, max_ratio_n = ratio, n
            if n == (f - 1) ** 3:
                equality_cases.append(n)
            if f <= 30:
                solutions[f].append(n)
        elif f in (0, 1, 2) and f <= 30:
            # Only record small-k examples; these families are infinite.
            if len(solutions[f]) < 12:
                solutions[f].append(n)

    # Equality must hold exactly at prime cubes.
    prime_cubes = [p ** 3 for p in primes if p ** 3 <= n_max]
    for n in prime_cubes:
        f = sigma[n] + phi[n] - 2 * n
        p = round(n ** (1 / 3))
        assert p in prime_set and p ** 3 == n
        if f != p + 1:
            violations.append((n, f, "f(p^3) != p+1"))
    if equality_cases != prime_cubes:
        violations.append(
            (None, None, f"equality cases {equality_cases} != prime cubes {prime_cubes}")
        )

    # Spot checks from the candidate sketch (complete lists by the bound).
    expected = {
        8: [12, 343],
        12: [28, 45, 1331],
        20: [24, 30, 117, 245, 6859],
    }
    for k, want in expected.items():
        if solutions[k] != want:
            violations.append((None, k, f"solutions[{k}]={solutions[k]} != {want}"))

    print(f"N = {n_max}")
    print(f"violations: {len(violations)}")
    for v in violations[:20]:
        print("  ", v)
    print(f"max n/(f(n)-1)^3 over f(n)>=3: {max_ratio} at n={max_ratio_n}")
    print(f"equality cases n=(f(n)-1)^3, f(n)>=3: {equality_cases}")
    print("complete solution lists for 3 <= k <= 30 (bound: n <= (k-1)^3):")
    for k in range(3, 31):
        print(f"  k={k}: {solutions[k]}")
    if violations:
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
