# Verification record for A377193 conjecture (ii)

Date: 2026-12-30.

## Adversarial review

An independent adversarial review of the argument in proof.md found no
fatal gap, subject to the following premises, all now stated explicitly
in proof.md:

- The OEIS comment citing A005932 conflicts with the example and
  cross-references citing A055932; the proof uses the verbal definition
  (rad(j) is a primorial), matching A055932.
- rad(1) = 1 must count as a primorial kernel (empty product);
  otherwise Gpf(1) is undefined and the sequence could not start at 1.
  The OEIS example treats 1 this way.
- "Lexicographically earliest" equals the greedy rule: the greedy
  sequence is infinite (each step has an admissible unused value:
  unused primes in the primorial case; powers of an allowed prime
  otherwise, the allowed set being nonempty for non-primorial j), and
  any competing sequence first differs where the greedy term is
  smallest. The first term is 1.
- A composite term y has a predecessor because the first term is 1;
  this line is in the proof.
- The product form in the OEIS comment includes 1, harmless since 1 is
  already used.
- Scope: only the order of appearing terms with equal rad is proved.
  Conjecture (i) (permutation, primes in order) is not addressed.

## Numerical check

verify.py regenerates the sequence by the greedy rule (heap generation
of admissible numbers at non-primorial steps) and checks:

- first 66 terms match the OEIS listing;
- within each of the 994 squarefree-kernel classes seen among the
  first 2000 terms, terms appear in strictly increasing order
  (0 violations);
- smallest positive integer not seen in 2000 terms: 1039.

Output:

```
terms generated: 2000
first 66 terms match OEIS listing
rad classes seen: 994; order violations: 0
smallest positive integer not yet seen: 1039
OK
```

This is a sanity check of the definition encoding, not part of the
proof. No Lean formalization.
