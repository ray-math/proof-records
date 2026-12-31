"""Certificate for the A025529 composite-cube counterexample.

Checks:
1. p = 16843 is prime (trial division).
2. sum_{u=1}^{p-1} u^{-1} == 0 (mod p^3), nonzero (mod p^4),
   i.e. v_p(H_{p-1}) = 3 exactly. By the theorem in note.md,
   p^3 divides a(p^3 - 1) for a(n) = H_n * lcm(1..n).
3. Small-prime sanity checks by direct computation of a(p^s - 1).
"""
from math import lcm, isqrt


def is_prime(n):
    if n < 2:
        return False
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return False
    return True


def vp(n, p):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def a(m):
    L = lcm(*range(1, m + 1))
    return sum(L // k for k in range(1, m + 1))


p = 16843
assert is_prime(p), "16843 not prime"
print(f"p = {p} is prime (trial division)")
print(f"n = p^3 = {p**3}")

for e in (3, 4):
    mod = p**e
    s = sum(pow(u, -1, mod) for u in range(1, p)) % mod
    print(f"sum of inverses mod p^{e}: {s}")
    if e == 3:
        assert s == 0, "v_p(H_{p-1}) < 3"
    else:
        assert s != 0, "v_p(H_{p-1}) > 3"
print("v_p(H_{p-1}) = 3 exactly, hence p^3 | a(p^3 - 1) by note.md")

# Sanity checks: small primes have v_p(H_{p-1}) = 2, so the
# square divides but the cube does not.
for q in (5, 7, 11, 13):
    assert is_prime(q)
    v2 = vp(a(q * q - 1), q)
    v3 = vp(a(q**3 - 1), q)
    print(f"q={q}: v_q(a(q^2-1))={v2}, v_q(a(q^3-1))={v3}")
    assert v2 == 2 and v3 == 2

assert a(24) % 25 == 0
assert a(124) % 125 == 50
print("a(24) = 0 mod 25, a(124) = 50 mod 125")
print("All checks pass.")
