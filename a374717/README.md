# De Vlieger's closed form for OEIS A374717

Hoechang Ray Kim, 2026-12-29.

## Statement

Let q_i = prime(2^i) for i ≥ 0 (2, 3, 7, 19, ...). A374717 is defined by
a(n) = n if n is a power of 2; otherwise, writing n = 2^j + k with 2^j the
greatest power of 2 not exceeding n, a(n) is the least novel number of the
form m·a(k) with m ∈ {q_i}.

**Theorem (De Vlieger's formula, OEIS comment, Aug 09 2024).** For n ≥ 1,
let c_i be the number of 1's in the binary expansion of n−1 having exactly
i zeros in total to their right. Then a(n) = ∏ q_i^{c_i}.

## Proof outline

Define b(n) by the right-hand side and show b satisfies the same recursion
as a; strong induction gives a = b. Key points: n is recoverable from the
exponent vector, so b is injective; for n = 2^j + k, b(n) = q_{j−s}·b(k)
with s = popcount(k−1); every smaller multiplier q_i (i < j−s) inserts i
into the exponent multiset and already occurred at a smaller index, since
distinct powers of 2 sum to less than 2^j.

## Files

- `paper.typ` — Typst source of the note (2 pages).
- `lean/A374717.lean` — Lean 4 formalization (578 lines, no sorry, only the
  standard axioms propext, Classical.choice, Quot.sound).

## Novelty and prior work

The permutation property is prior work (Left to Solve, Lean proof accepted)
and is not claimed here. As of 2026-12-29 we could not find a proof of the
closed-form equivalence in OEIS comments, Left to Solve, GitHub, arXiv or
Zenodo; "not found" is not a claim that none exists. Numerical check:
greedy definition vs closed form agree for n ≤ 200,000.
