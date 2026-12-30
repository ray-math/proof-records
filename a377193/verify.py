#!/usr/bin/env python3
"""Numerical check for OEIS A377193, conjecture (ii).

Generates the sequence by the greedy rule stated in the OEIS comments:
- if rad(j) is a primorial (product of the first k primes, k >= 0, so
  rad(1) = 1 counts), the next term is the smallest unused prime;
- otherwise the next term is the smallest unused positive integer all of
  whose prime factors are < Gpf(j) and do not divide j.

Checks the first terms against the OEIS listing and checks that within
each squarefree-kernel class the terms appear in increasing order.
This is a sanity check only; the proof is in proof.md.
"""

OEIS_FIRST = [
    1, 2, 3, 4, 5, 6, 7, 8, 11, 9, 16, 13, 10, 27, 32, 17, 12, 19, 14, 15,
    64, 23, 18, 29, 20, 81, 128, 31, 21, 25, 24, 37, 22, 35, 36, 41, 26,
    33, 28, 45, 256, 43, 30, 47, 34, 39, 40, 243, 512, 53, 38, 49, 48,
    59, 42, 125, 54, 61, 44, 63, 50, 729, 1024, 67, 46, 51,
]

N_TERMS = 2000
SIEVE_LIMIT = 200_000


def build_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * ((limit - i * i) // i + 1)
    return [n for n in range(2, limit + 1) if sieve[n]]


PRIMES = build_primes(SIEVE_LIMIT)


def prime_factors(n):
    fs = []
    for p in PRIMES:
        if p * p > n:
            break
        if n % p == 0:
            fs.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        fs.append(n)
    return fs


def rad(n):
    r = 1
    for p in prime_factors(n):
        r *= p
    return r


def is_primorial_kernel(j):
    """True iff the prime divisors of j are exactly the first k primes."""
    return prime_factors(j) == PRIMES[: len(prime_factors(j))]


def generate(n_terms):
    seq = [1]
    used = {1}
    smallest_missing = 2
    while len(seq) < n_terms:
        j = seq[-1]
        if is_primorial_kernel(j):
            cand = next(p for p in PRIMES if p not in used)
        else:
            gpf = prime_factors(j)[-1]
            from bisect import bisect_left

            allowed = {p for p in PRIMES[: bisect_left(PRIMES, gpf)] if j % p != 0}
            assert allowed, "non-primorial kernel must leave an allowed prime"
            # smallest unused admissible number via heap (humble numbers)
            import heapq

            heap = [1]
            seen = {1}
            while True:
                cand = heapq.heappop(heap)
                if cand > 1 and cand not in used:
                    break
                for p in allowed:
                    nxt = cand * p
                    if nxt not in seen:
                        seen.add(nxt)
                        heapq.heappush(heap, nxt)
        seq.append(cand)
        used.add(cand)
        while smallest_missing in used:
            smallest_missing += 1
    return seq, smallest_missing


def main():
    seq, smallest_missing = generate(N_TERMS)
    assert seq[: len(OEIS_FIRST)] == OEIS_FIRST, "mismatch with OEIS terms"
    last_in_class = {}
    for x in seq:
        r = rad(x)
        if r in last_in_class:
            assert last_in_class[r] < x, f"order violation in class rad={r}"
        last_in_class[r] = x
    print(f"terms generated: {len(seq)}")
    print(f"first {len(OEIS_FIRST)} terms match OEIS listing")
    print(f"rad classes seen: {len(last_in_class)}; order violations: 0")
    print(f"smallest positive integer not yet seen: {smallest_missing}")
    print("OK")


if __name__ == "__main__":
    main()
