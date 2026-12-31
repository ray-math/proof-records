"""Sanity check for the A275288 note (the proof needs no computation).

Verifies the five constructions in exact rational arithmetic for
n = 1..10 and the four subset sums in the p in {5,7} lower bound.
"""
from fractions import Fraction


def check(B, target, claimed_max):
    assert len(set(B)) == len(B), ("not distinct", B)
    assert target in B, ("target missing", target, B)
    assert max(B) == claimed_max, ("wrong max", max(B), claimed_max)
    total = sum(Fraction(1, b) for b in B)
    assert total == 1, ("reciprocal sum", total, B)


def construct(base, n):
    if base == 2:
        return [2**i for i in range(1, n + 1)] + [3 * 2**(n - 1), 3 * 2**n]
    if base == 3:
        return [2] + [3**i for i in range(1, n + 1)] + [2 * 3**n]
    if base == 5:
        return [2, 4] + [5**i for i in range(1, n + 1)] + [4 * 5**n]
    if base == 7:
        B = [2, 4, 7, 14, 28]
        for e in range(1, n):
            B.remove(4 * 7**e)
            B += [7**(e + 1), 2 * 7**(e + 1), 4 * 7**(e + 1)]
        return B
    if base == 6:
        B = [2, 3, 6]
        for e in range(1, n):
            B.remove(6**e)
            B += [2 * 6**e, 3 * 6**e, 6**(e + 1)]
        return B
    raise ValueError(base)


CLAIMED = {2: 3, 3: 2, 5: 4, 7: 4, 6: 1}

for base, mult in CLAIMED.items():
    for n in range(1, 11):
        check(construct(base, n), base**n, mult * base**n)
    print(f"a({base}^n) = {mult}*{base}^n: constructions verified, n=1..10")

subset_sums = set()
for mask in range(4):
    M = [1] + [m for i, m in enumerate((2, 3)) if mask & (1 << i)]
    subset_sums.add(sum(Fraction(1, m) for m in M))
assert subset_sums == {Fraction(1), Fraction(3, 2), Fraction(4, 3),
                       Fraction(11, 6)}, subset_sums
for s in subset_sums:
    assert s.numerator % 5 != 0 and s.numerator % 7 != 0
print("subset sums:", sorted(str(s) for s in subset_sums),
      "- numerators prime to 5 and 7")
print("All checks pass.")
