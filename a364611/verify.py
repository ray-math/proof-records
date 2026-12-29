#!/usr/bin/env python3
"""Numerical verification for the D(p) boundary formulas (p >= 5 prime).

Simulates the definition exactly:
  n = p^m + k with p^m the largest power of p <= n;
  a(n) = n if k = 0, else the smallest q*a(k) with q prime, q != p,
  not occurring among a(1), ..., a(n-1).

Checks, for every prime 5 <= p <= 31, simulating up to n = p^4 - 1:
  * a(p^m - 1) = 2**((p-1)*m - 1)          for m = 1..4
  * a(p^m - 2) = 3**(m-1) * 2**((p-2)*m - 1) for m = 1..4
  * the x-chain and y-chain intermediate values used in the proof (m = 2..4)
  * the auxiliary lemma values a(c*p**(m-1) - 1 - p**j)
        = 3**(m-1-j) * 2**((p-2)*(m-1) + c + j - 3)
    for m = 3,4, 1 <= j <= m-2, 2 <= c <= p
  * distinctness of all simulated values
  * the invariants v_p(a(n)) = v_p(n) and
    Omega(a(n)) = s_p(n) - 1 + v_p(n) for every simulated n.
    Omega(a(n)) and v_p(a(n)) are tracked through the construction
    (a(n) = q*a(k) adds 1 to Omega and leaves v_p unchanged;
     a(p^m) = p^m has Omega = v_p = m),
    while s_p(n) and v_p(n) are computed directly from n.
"""

import sys
import time


def primes_upto(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            sieve[i * i : limit + 1 : i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if sieve[i]]


Q_PRIMES = primes_upto(100_000)


def simulate(p, n_max):
    """Return (a, omega, vp_a, max_q) for n = 1..n_max."""
    a = [0] * (n_max + 1)
    omega = [0] * (n_max + 1)
    vp_a = [0] * (n_max + 1)
    used = set()
    pm = 1          # largest power of p <= n
    pm_exp = 0
    next_pm = p
    max_q = 0
    for n in range(1, n_max + 1):
        while next_pm <= n:
            pm = next_pm
            pm_exp += 1
            next_pm *= p
        k = n - pm
        if k == 0:
            a[n] = n
            omega[n] = pm_exp
            vp_a[n] = pm_exp
        else:
            ak = a[k]
            for q in Q_PRIMES:
                if q == p:
                    continue
                v = q * ak
                if v not in used:
                    a[n] = v
                    if q > max_q:
                        max_q = q
                    break
            else:  # pragma: no cover - q list is far more than enough
                raise RuntimeError(f"ran out of primes at p={p}, n={n}")
            omega[n] = omega[k] + 1
            vp_a[n] = vp_a[k]
        assert a[n] not in used, f"duplicate value at p={p}, n={n}"
        used.add(a[n])
    assert len(used) == n_max
    return a, omega, vp_a, max_q


def digit_sum_and_vp(p, n_max):
    """s_p(n) and v_p(n) for n = 0..n_max, computed directly from n."""
    s = [0] * (n_max + 1)
    v = [0] * (n_max + 1)
    for n in range(1, n_max + 1):
        q, r = divmod(n, p)
        s[n] = s[q] + r
        v[n] = v[q] + 1 if r == 0 else 0
    return s, v


def check_prime(p):
    n_max = p**4 - 1
    a, omega, vp_a, max_q = simulate(p, n_max)
    s, v = digit_sum_and_vp(p, n_max)

    # Invariants for every simulated n.
    for n in range(1, n_max + 1):
        assert vp_a[n] == v[n], f"v_p invariant fails: p={p}, n={n}"
        assert omega[n] == s[n] - 1 + v[n], f"Omega invariant fails: p={p}, n={n}"

    # Boundary formulas, m = 1..4.
    for m in range(1, 5):
        assert a[p**m - 1] == 2 ** ((p - 1) * m - 1), f"F1 fails: p={p}, m={m}"
        assert a[p**m - 2] == 3 ** (m - 1) * 2 ** ((p - 2) * m - 1), \
            f"F2 fails: p={p}, m={m}"

    # Chain intermediate values, m = 2..4.
    for m in range(2, 5):
        for c in range(1, p + 1):
            x = c * p ** (m - 1) - 1
            assert a[x] == 2 ** ((p - 1) * (m - 1) - 1 + c - 1), \
                f"x-chain fails: p={p}, m={m}, c={c}"
            y = c * p ** (m - 1) - 2
            if c == 1:
                expected = 3 ** (m - 2) * 2 ** ((p - 2) * (m - 1) - 1)
            else:
                expected = 3 ** (m - 1) * 2 ** ((p - 2) * (m - 1) - 1 + c - 2)
            assert a[y] == expected, f"y-chain fails: p={p}, m={m}, c={c}"

    # Auxiliary lemma, m = 3,4.
    lemma_count = 0
    for m in (3, 4):
        for j in range(1, m - 1):
            for c in range(2, p + 1):
                idx = c * p ** (m - 1) - 1 - p**j
                expected = 3 ** (m - 1 - j) * 2 ** ((p - 2) * (m - 1) + c + j - 3)
                assert a[idx] == expected, \
                    f"lemma fails: p={p}, m={m}, c={c}, j={j}"
                lemma_count += 1

    return n_max, max_q, lemma_count


def main():
    primes = [p for p in primes_upto(31) if p >= 5]
    total_n = 0
    start = time.time()
    for p in primes:
        n_max, max_q, lemma_count = check_prime(p)
        total_n += n_max
        print(f"p={p:2d}: simulated n<=p^4-1={n_max:7d}, max q used={max_q}, "
              f"formulas m=1..4 OK, chains OK, lemma cases={lemma_count} OK, "
              f"invariants OK for all n")
    print(f"ALL CHECKS PASSED: primes {primes}, m=1..4, "
          f"{total_n} indices simulated in total, "
          f"{time.time() - start:.1f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
