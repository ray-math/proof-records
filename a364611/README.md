# Boundary formulas for the D(p) greedy permutations (OEIS A364611), p ≥ 5

Hoechang Ray Kim, 2026-12-29.

## Statement

For a prime p ≥ 5, let a_p be the D(p) sequence (OEIS A364611 is D(5)):
writing n = p^e + k with p^e the largest power of p not exceeding n,
a_p(n) = n if k = 0, and otherwise a_p(n) is the smallest unused
multiple q·a_p(k) with q prime, q ≠ p. Then for every m ≥ 1,

  a_p(p^m − 1) = 2^((p−1)m−1),
  a_p(p^m − 2) = 3^(m−1) · 2^((p−2)m−1).

In particular for A364611 = D(5): a(5^m−1) = 2^(4m−1) and
a(5^m−2) = 3^(m−1)·2^(3m−1). The case p = 3 is excluded: the second
formula has a different shape there (a(3^m−2) = 10^(m−1), prior work).

Scope: this is a paper proof of the two boundary formulas only.
Permutation (surjectivity) of D(p) is not claimed here; it follows
from Karttunen's argument for D(3), which transfers to general p.
No Lean formalization.

## Files

- `proof.md` — full proof (in Korean): invariants
  v_p(a(n)) = v_p(n), Ω(a(n)) = s_p(n) − 1 + v_p(n), digit-sum
  candidate enumeration, and the induction.
- `verify.md` — adversarial verification record, including an
  independent simulation.
- `verify.py` — numerical verification script.
- `novelty.md` — novelty check record (in Korean).

## Novelty and prior work

As of 2026-12-29 we could not find these p ≥ 5 boundary formulas or a
proof of them in the OEIS entries A364611, A364628 (D(7)), A356867
(D(3)), A005940 (D(2)), Zenodo, SSRN, or general web search. "Not
found" is not a claim that no prior record exists. Known gaps: the
SeqFan archive could not be searched directly (poor indexing), and
OEIS edit histories were checked at the diff-summary level only.
The first formula generalizes Karttunen's recorded p = 3 case
a(3^n−1) = 2^(2n−1) (A356867, 2023-09-17); the pattern is visible
from that prior record. The novelty claim is limited to the p ≥ 5
formulas and their proof.
