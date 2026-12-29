# limsup a(n)/n ≤ 1 for OEIS A285487

Author: Hoechang Ray Kim
Date: 2026-12-30

**Result.** For OEIS A285487 (lexicographically earliest distinct
positive integers with $\omega(a(n-1)a(n)) \ge 5$),
$\limsup a(n)/n \le 1$. The same proof gives
$\limsup d_k(n)/n \le 1$ for every fixed threshold $k$ in the family
$d_k$ of OEIS A285655.

**Scope.** This is the upper half of the conjecture $a(n) \sim n$
only; the lower bound is not addressed.

**Novelty level.** No previous proof of this bound was found in the
sources checked (see `novelty.md`). This is a "not found" statement,
not a priority claim; the proof is short and may be folklore.

**Verification.** Human argument (`proof.md`), adversarial review
(`verify.md`), and a numerical sanity check (`verify.py`, first
100000 terms; first 20 agree with OEIS,
$\max_{50000 \le n \le 100000} a(n)/n \approx 1.0006$). No Lean
formalization.
