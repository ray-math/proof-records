#!/usr/bin/env python3
"""Certificate: squarefree n with omega(n)=6 and sigma(n)=a*phi(n), a=2,3.

For squarefree n = p1*...*p6 with p1<...<p6 prime,
sigma(n)/phi(n) = prod (pi+1)/(pi-1).  Three enumerations are run in
exact rational arithmetic and must agree:

1. strong bound: enumerate p1<...<p5, pruning with the product of f
   over r consecutive primes, and force p6 from the equation;
2. weak bound: the same split, pruning only with f(q)**r > R;
3. a different split: enumerate p1<...<p4 (weak bound), then iterate
   p5 in the interval forced by f(p5) < R < f(p5)**2 together with
   the consecutive-prime maximum, and force p6.

Primality of a forced last prime is tested by deterministic trial
division, never by lookup in a finite prime table.  Every prime loop
must terminate through its bound (asserted), so the finite prime
table cannot silently cap the search.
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


PRIMES = primes_upto(1000000)


def is_prime(n):
    """Deterministic trial division."""
    if n < 2:
        return False
    for p in PRIMES:
        if p * p > n:
            return True
        if n % p == 0:
            return n == p
    d = PRIMES[-1] + 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def f(p):
    return Fraction(p + 1, p - 1)


def forced_prime(remaining, lower):
    """The prime p > lower with f(p) = remaining, or None."""
    if remaining <= 1:
        return None
    p = (remaining + 1) / (remaining - 1)
    if p.denominator != 1:
        return None
    p = int(p)
    if p > lower and is_prime(p):
        return p
    return None


def search_five_plus_one(a, strong=True):
    """All prime 6-tuples with prod f(pi) = a, via p1<...<p5 + forced p6.

    Returns (solutions, node_counts); node_counts[d] counts prefixes
    of length d that are extended (d=0 is the empty prefix).
    """
    solutions = []
    node_counts = [0] * 6

    def rec(start, chosen, remaining):
        # Invariant: remaining > 1 is the product still needed.
        assert remaining > 1
        node_counts[len(chosen)] += 1
        r = 6 - len(chosen)
        if r == 1:
            p = forced_prime(remaining, chosen[-1])
            if p is not None:
                solutions.append(tuple(chosen + [p]))
            return
        broke = False
        for i in range(start, len(PRIMES)):
            q = PRIMES[i]
            if f(q) >= remaining:
                continue  # other factors exceed 1, so f(q) < remaining
            if strong:
                # Largest possible remaining product with next prime q:
                # r consecutive primes starting at q.  Equality is kept:
                # it would itself be a solution prefix.
                if prod(f(PRIMES[i + j]) for j in range(r)) < remaining:
                    broke = True
                    break  # larger q only shrinks this maximum
            else:
                if f(q) ** r <= remaining:
                    broke = True
                    break
            rec(i + 1, chosen + [q], remaining / f(q))
        assert broke, "prime table exhausted before the bound cut the loop"

    rec(0, [], Fraction(a))
    return solutions, node_counts


def search_four_plus_two(a):
    """Independent split: p1<...<p4 by the weak bound, then p5, forced p6."""
    solutions = []
    node_counts = [0] * 5

    def finish(chosen, remaining):
        # f(p5)*f(p6) = remaining with chosen[-1] < p5 < p6.
        # Hence f(p5) < remaining (as f(p6) > 1) and
        # remaining < f(p5)**2 (as f(p6) < f(p5)).
        start = PRIMES.index(chosen[-1]) + 1
        broke = False
        for i in range(start, len(PRIMES)):
            q = PRIMES[i]
            if f(q) >= remaining:
                continue
            if f(q) * f(PRIMES[i + 1]) < remaining:
                broke = True
                break
            p = forced_prime(remaining / f(q), q)
            if p is not None:
                solutions.append(tuple(chosen + [q, p]))
        assert broke, "prime table exhausted before the bound cut the loop"

    def rec(start, chosen, remaining):
        assert remaining > 1
        node_counts[len(chosen)] += 1
        if len(chosen) == 4:
            finish(chosen, remaining)
            return
        r = 6 - len(chosen)
        broke = False
        for i in range(start, len(PRIMES)):
            q = PRIMES[i]
            if f(q) >= remaining:
                continue
            if f(q) ** r <= remaining:
                broke = True
                break
            rec(i + 1, chosen + [q], remaining / f(q))
        assert broke, "prime table exhausted before the bound cut the loop"

    rec(0, [], Fraction(a))
    return sorted(solutions), node_counts


EXPECTED = {
    # a: (count, strong node counts, weak node counts, smallest n, largest n)
    2: (557, [1, 3, 9, 43, 373, 8454], [1, 5, 16, 60, 419, 8651],
        41523911, 1045841016476465),
    3: (276, [1, 2, 5, 22, 201, 7142], [1, 3, 10, 31, 225, 7241],
        6953765, 1552823089221369),
}


def main():
    # Boundary checks on the bound logic itself.
    assert all(f(PRIMES[i]) > f(PRIMES[i + 1]) > 1
               for i in range(1000))
    # f(q) = R with r >= 2 is impossible (other factors exceed 1);
    # the same value with r = 1 forces p = q.
    assert forced_prime(f(11), 7) == 11
    assert forced_prime(Fraction(1), 7) is None
    assert forced_prime(Fraction(1, 2), 7) is None

    all_solutions = {}
    for a in (2, 3):
        sols, nodes = search_five_plus_one(a, strong=True)
        sols_weak, nodes_weak = search_five_plus_one(a, strong=False)
        sols_alt, nodes_alt = search_four_plus_two(a)
        assert sols == sols_weak == sols_alt, (a, "searches disagree")
        count, expected_nodes, expected_weak, smallest, largest = EXPECTED[a]
        assert len(sols) == count, (a, len(sols))
        assert nodes == expected_nodes, (a, nodes)
        assert nodes_weak == expected_weak, (a, nodes_weak)
        values = [prod(ps) for ps in sols]
        assert min(values) == smallest and max(values) == largest
        for ps in sols:
            assert len(set(ps)) == 6 and list(ps) == sorted(ps)
            assert all(is_prime(p) for p in ps)
            assert prod(p + 1 for p in ps) == a * prod(p - 1 for p in ps)
        all_solutions[a] = sols
        print(f"a={a}: {len(sols)} solutions, node counts by prefix "
              f"length {nodes} (weak-bound {nodes_weak}, "
              f"four-plus-two prefixes {nodes_alt})")
        print(f"  smallest n={smallest}, largest n={largest}, "
              f"largest prime {max(max(ps) for ps in sols)}")
        for ps in sols:
            print(f"  {ps}  n={prod(ps)}")

    # Consistency check: replacing f(7)=4/3 by f(3)=2 multiplies the
    # product by 3/2, so a=2 solutions with p1=7 correspond bijectively
    # to a=3 solutions with p1=3 and p2>7.
    left = [ps[1:] for ps in all_solutions[2] if ps[0] == 7]
    right = [ps[1:] for ps in all_solutions[3]
             if ps[0] == 3 and ps[1] > 7]
    assert left == right and len(left) == 59
    print("Consistency check (a=2, p1=7) <-> (a=3, p1=3, p2>7): "
          "59 solutions each, identical tails.")
    print("All checks pass.")


if __name__ == "__main__":
    main()
