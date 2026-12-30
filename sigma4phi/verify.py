#!/usr/bin/env python3
"""Verification for sigma(n) = 4 phi(n), n = 2^e p^a q^b (p < q odd primes).

1. Divisor enumeration of (p-1-2M)(q-1-2M) = 4M(M+1), M = 2^(e+1)-1,
   for e <= 30: every solution found is checked directly against
   sigma(n) = 4 phi(n) with exact integer arithmetic.
2. Sieve brute force to n <= 200000: all even omega(n) = 3 solutions of
   sigma(n) = 4 phi(n) are compared with the parametrization.
3. Exponent search: for e <= 12, primes p in (2M+1, 4M+1], a = 2..8,
   the necessary condition that q is the unique integer in (L, L+1/2)
   (L from proof.md eq. (8)) with q | sigma(p^a) is tested; no candidate
   survives. This is a finite check, not part of the proof.
"""
from fractions import Fraction
from math import isqrt


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # deterministic Miller-Rabin for n < 3.3e24
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sigma_phi_prime_power(r, s):
    return (r ** (s + 1) - 1) // (r - 1), r ** (s - 1) * (r - 1)


def check_solution(e, p, a, q, b):
    sig = phi = 1
    for r, s in [(2, e), (p, a), (q, b)]:
        sr, ph = sigma_phi_prime_power(r, s)
        sig *= sr
        phi *= ph
    return sig == 4 * phi


def divisors_of_4M_Mplus1(e, M):
    # 4M(M+1) = 2^(e+3) * M with M odd; factor M by trial division
    fac = {}
    m = M
    d = 3
    while d * d <= m:
        while m % d == 0:
            fac[d] = fac.get(d, 0) + 1
            m //= d
        d += 2
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    ds = [1]
    for prime, exp in fac.items():
        ds = [x * prime ** k for x in ds for k in range(exp + 1)]
    return [x * 2 ** i for x in ds for i in range(e + 4)]


# 1. divisor enumeration e <= 30
total = 0
per_e = {}
for e in range(1, 31):
    M = 2 ** (e + 1) - 1
    N = 4 * M * (M + 1)
    sols = []
    for u in divisors_of_4M_Mplus1(e, M):
        v = N // u
        if u >= v:
            continue
        p, q = 2 * M + 1 + u, 2 * M + 1 + v
        if is_prime(p) and is_prime(q):
            assert check_solution(e, p, 1, q, 1), (e, p, q)
            sols.append((p, q))
    per_e[e] = len(sols)
    total += len(sols)
print("divisor enumeration e<=30: total", total)
print("per e:", per_e)
assert total == 156 and per_e[23] == 33 and per_e[1] == 1

# 2. sieve to 200000
LIM = 200000
sigma = [0] * (LIM + 1)
for i in range(1, LIM + 1):
    for j in range(i, LIM + 1, i):
        sigma[j] += i
phi = list(range(LIM + 1))
omega = [0] * (LIM + 1)
for i in range(2, LIM + 1):
    if phi[i] == i:  # prime
        for j in range(i, LIM + 1, i):
            phi[j] -= phi[j] // i
            omega[j] += 1
found = [n for n in range(2, LIM + 1)
         if n % 2 == 0 and omega[n] == 3 and sigma[n] == 4 * phi[n]]
print("sieve n<=200000 even omega=3 solutions:", found)
assert found == [418, 3596, 3956, 5396, 8636, 41656, 56536]
for n in found:
    # strip factors of 2; remaining part must be p*q with p<q primes
    e, m = 0, n
    while m % 2 == 0:
        m //= 2
        e += 1
    M = 2 ** (e + 1) - 1
    fac = [d for d in range(3, isqrt(m) + 1, 2) if m % d == 0]
    assert len(fac) == 1, (n, fac)
    p, q = fac[0], m // fac[0]
    assert is_prime(p) and is_prime(q) and p < q
    assert (p - 1 - 2 * M) * (q - 1 - 2 * M) == 4 * M * (M + 1)

# 3. exponent search e <= 12, a = 2..8 (finite check only)
survivors = 0
for e in range(1, 13):
    M = 2 ** (e + 1) - 1
    for p in range(2 * M + 3, 4 * M + 2, 2):
        if not is_prime(p):
            continue
        u = p - 1 - 2 * M
        K = M * (2 * u - 1) + u * u
        for a in range(2, 9):
            L = 1 + Fraction(2 * M * (p ** (a + 1) - 1), K * p ** (a - 1) + M)
            q = L.numerator // L.denominator + 1  # ceil, L not integer here
            if q <= p or q - L >= Fraction(1, 2):
                continue
            Sp = (p ** (a + 1) - 1) // (p - 1)
            if Sp % q == 0 and is_prime(q):
                survivors += 1
                print("candidate survivor", e, p, a, q)
print("exponent search e<=12 a=2..8 survivors:", survivors)
assert survivors == 0
print("ALL CHECKS PASSED")
