#!/usr/bin/env python3
"""Exact certificate: squarefree n, omega(n)=4, sigma(n)=a*phi(n), a>=3.

Two independent computations:
1. Recursion on primes p1<p2<p3<p4 with exact Fraction target ratio.
   Pruning: with k primes remaining and remaining ratio R>1, the next prime
   p must satisfy ((p+1)/(p-1))^k >= R (each remaining factor is at most
   (p+1)/(p-1), since (x+1)/(x-1) decreases in x). The last prime is forced:
   (p+1)/(p-1)=R, i.e. p=(R+1)/(R-1), checked for integrality/primality.
2. Sieve brute force over all n <= 300000 computing sigma, phi, squarefree,
   omega directly, filtering a>=3 integer. (Sanity check only; completeness
   rests on the recursion, whose pruning is proved in proof.md.)
"""
from fractions import Fraction
from math import prod

EXPECTED = {
    3: [(3, 7, 29, 41), (3, 11, 13, 29), (3, 11, 17, 19)],
    4: [(2, 11, 23, 109), (2, 13, 17, 127), (2, 13, 19, 71),
        (2, 13, 23, 43), (2, 13, 29, 31), (2, 17, 19, 31), (3, 5, 11, 19)],
    5: [(2, 5, 23, 109), (2, 7, 13, 29), (2, 7, 17, 19)],
    6: [(2, 5, 11, 19)],
    7: [(2, 3, 19, 41), (2, 5, 7, 13)],
    8: [(2, 3, 11, 19)],
    9: [(2, 3, 7, 17)],
    10: [(2, 3, 5, 19)],
    11: [],
    12: [(2, 3, 5, 7)],
}


def is_prime(m):
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def next_prime(m):
    m += 1
    while not is_prime(m):
        m += 1
    return m


def recursion(a):
    """All prime quadruples with prod (p+1)/(p-1) = a. Returns (sols, nodes)."""
    sols, nodes = [], 0

    def rec(chosen, lo, R):
        nonlocal nodes
        nodes += 1
        k = 4 - len(chosen)
        if k == 1:
            # (p+1)/(p-1) = R  =>  p = (R+1)/(R-1); need R>1
            if R > 1:
                p = (R + 1) / (R - 1)
                if p.denominator == 1 and p.numerator > lo and is_prime(p.numerator):
                    sols.append(tuple(chosen + [p.numerator]))
            return
        p = next_prime(lo)
        while Fraction(p + 1, p - 1) ** k >= R:
            # remaining factors after p are >1, so need f(p) < R strictly;
            # f decreasing means this only becomes easier as p grows
            if Fraction(p + 1, p - 1) < R:
                rec(chosen + [p], p, R / Fraction(p + 1, p - 1))
            p = next_prime(p)

    rec([], 1, Fraction(a))
    return sols, nodes


def sieve(limit=300000):
    sigma = [0] * (limit + 1)
    phi = list(range(limit + 1))
    omega = [0] * (limit + 1)
    squarefree = [True] * (limit + 1)
    for p in range(2, limit + 1):
        if omega[p] == 0 and squarefree[p]:  # p prime (no smaller factor seen)
            for m in range(p, limit + 1, p):
                omega[m] += 1
                phi[m] -= phi[m] // p
            pp = p * p
            if pp <= limit:
                for m in range(pp, limit + 1, pp):
                    squarefree[m] = False
    for d in range(1, limit + 1):
        for m in range(d, limit + 1, d):
            sigma[m] += d
    out = {}
    for n in range(2, limit + 1):
        if squarefree[n] and omega[n] == 4 and sigma[n] % phi[n] == 0:
            a = sigma[n] // phi[n]
            if a >= 3:
                out.setdefault(a, []).append(n)
    return out


def main():
    total_nodes = 0
    got = {}
    for a in range(3, 13):
        sols, nodes = recursion(a)
        total_nodes += nodes
        got[a] = sorted(sols)
        print(f"a={a}: {len(sols)} solutions, {nodes} recursion nodes: {sorted(sols)}")
    print("total recursion nodes:", total_nodes)
    assert got == {a: sorted(v) for a, v in EXPECTED.items()}, "recursion mismatch"

    # a>=13 impossible: max ratio at (2,3,5,7) is 12 (f decreasing):
    assert prod(Fraction(p + 1, p - 1) for p in (2, 3, 5, 7)) == 12

    # direct check of each solution
    for a, quads in EXPECTED.items():
        for q in quads:
            assert all(is_prime(p) for p in q) and len(set(q)) == 4
            assert prod(p + 1 for p in q) == a * prod(p - 1 for p in q)

    brute = sieve()
    expect_n = {a: sorted(prod(q) for q in v) for a, v in EXPECTED.items() if v}
    print("sieve brute force (n<=300000):", brute)
    assert brute == expect_n, "sieve mismatch"
    print("OK: 20 solutions total; recursion and sieve agree.")


if __name__ == "__main__":
    main()
