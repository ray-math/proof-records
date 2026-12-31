#!/usr/bin/env python3
"""Certificate: squarefree n with omega(n)=5 and sigma(n)=a*phi(n), a=2,3.

For squarefree n = p1*...*p5 with p1<...<p5 prime,
sigma(n)/phi(n) = prod (pi+1)/(pi-1).  The search below enumerates
p1<...<p4 with exact rational arithmetic and forces p5 from the equation.
Primality of the forced last prime is tested by deterministic trial
division, never by lookup in a finite prime table.
"""
from fractions import Fraction
from math import isqrt, prod


def primes_upto(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * ((limit - i * i) // i + 1)
    return [i for i in range(limit + 1) if sieve[i]]


PRIMES = primes_upto(100000)
PRIME_INDEX = {p: i for i, p in enumerate(PRIMES)}


def is_prime(n):
    if n < 2:
        return False
    for p in PRIMES:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    # Fallback trial division (not reached for the values here).
    d = PRIMES[-1] + 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def f(p):
    return Fraction(p + 1, p - 1)


def search(a, strong=True):
    """All prime 5-tuples with prod f(pi) = a.

    strong=True prunes with the product over r consecutive primes;
    strong=False uses only the weaker bound f(q)**r > R, as an
    independent implementation.  Returns (solutions, node_counts)
    where node_counts[d] counts prefixes of length d that are
    extended (d=0 is the empty prefix).
    """
    solutions = []
    node_counts = [0] * 5

    def rec(start, chosen, remaining):
        # remaining = product still needed from the last 5-len(chosen) factors
        node_counts[len(chosen)] += 1
        r = 5 - len(chosen)
        if r == 1:
            # (p+1)/(p-1) = remaining  =>  p = (remaining+1)/(remaining-1)
            if remaining <= 1:
                return
            p = (remaining + 1) / (remaining - 1)
            if p.denominator == 1:
                p = int(p)
                if p > chosen[-1] and is_prime(p):
                    solutions.append(tuple(chosen + [p]))
            return
        for i in range(start, len(PRIMES)):
            q = PRIMES[i]
            if f(q) >= remaining:
                continue  # other factors exceed 1, so f(q) < remaining
            if strong:
                # Largest possible remaining product with next prime q:
                # r consecutive primes starting at q.
                if prod(f(PRIMES[i + j]) for j in range(r)) < remaining:
                    break  # larger q only shrinks this maximum
            else:
                if f(q) ** r <= remaining:
                    break
            rec(i + 1, chosen + [q], remaining / f(q))

    rec(0, [], Fraction(a))
    return solutions, node_counts


def sigma_phi_from_primes(ps):
    sigma = prod(p + 1 for p in ps)
    phi = prod(p - 1 for p in ps)
    return sigma, phi


EXPECTED = {
    2: (40, [1, 2, 6, 24, 154]),
    3: (27, [1, 2, 4, 13, 86]),
}

for a in (2, 3):
    sols, nodes = search(a, strong=True)
    sols_weak, nodes_weak = search(a, strong=False)
    assert sols == sols_weak, (a, "strong/weak searches disagree")
    count, expected_nodes = EXPECTED[a]
    assert len(sols) == count, (a, len(sols))
    if expected_nodes is not None:
        assert nodes == expected_nodes, (a, nodes)
    for ps in sols:
        assert len(set(ps)) == 5 and list(ps) == sorted(ps)
        assert all(is_prime(p) for p in ps)
        sigma, phi = sigma_phi_from_primes(ps)
        assert sigma == a * phi, (a, ps)
    print(f"a={a}: {len(sols)} solutions, node counts by prefix length "
          f"{nodes} (weak-bound search {nodes_weak})")
    for ps in sols:
        print(f"  {ps}  n={prod(ps)}")

print("All checks pass.")
