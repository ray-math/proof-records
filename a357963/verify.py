#!/usr/bin/env python3
"""Numerical check for OEIS A357963 (not part of the proof)."""
import sympy as sp

N = 200_000
used = {1, 2}
a = [None, 1, 2]
ptr = {}

def least_mult(d):
    k = ptr.get(d, 1)
    while k * d in used:
        k += 1
    ptr[d] = k
    return k * d

def prime_divisors(x):
    return set(sp.factorint(x).keys())

for _ in range(3, N + 1):
    prev, prev2 = a[-1], a[-2]
    new = prime_divisors(prev) - prime_divisors(prev2)
    if new:
        cand = min(least_mult(p) for p in new)
    else:
        rad = 1
        for p in prime_divisors(prev):
            rad *= p
        cand = least_mult(rad)
    a.append(cand)
    used.add(cand)

terms = a[1:]
assert terms[:27] == [1,2,4,6,3,9,12,8,10,5,15,18,14,7,21,24,16,20,25,30,22,11,33,27,36,26,13]
assert len(set(terms)) == N
prime_terms = [x for x in terms if sp.isprime(x)]
assert prime_terms == sorted(prime_terms)
# first divisibility order and the observed 2q -> q pattern (pattern not claimed in proof)
seen = {}
for i, x in enumerate(terms, 1):
    for p in prime_divisors(x):
        if p not in seen:
            seen[p] = i
first_primes = [p for p, _ in sorted(seen.items(), key=lambda kv: kv[1])]
assert first_primes == sorted(first_primes)
least_unused = min(i for i in range(1, 2 * N) if i not in used)
print(f"terms={N} prime_terms={len(prime_terms)} largest_prime_term={prime_terms[-1]}")
print(f"least_unused={least_unused} max_term={max(terms)}")
print("all checks passed")
