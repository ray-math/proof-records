# OEIS A377193, conjecture (ii): same squarefree kernel, in order

Author: Hoechang Ray Kim. Date: 2026-12-30.

**Result.** In A377193 (lexicographically earliest sequence of distinct
positive integers where a primorial-kernel term is followed by a prime
and any other term $j$ is followed by a number whose prime factors are
below $\operatorname{Gpf}(j)$ and do not divide $j$), terms with the
same squarefree kernel appear in increasing order: if $x<y$,
$\operatorname{rad}(x)=\operatorname{rad}(y)$, and both appear, then
$x$ appears first. This is conjecture (ii) of the OEIS entry.
Conjecture (i) (permutation with primes in order) is not addressed.

**Novelty.** "No proof found" level; see novelty.md for the places
checked (OEIS entry in full, Left to Solve item — 404, sibling
A280864, GitHub, arXiv, Zenodo, SSRN, Formal Conjectures, Palomar,
framing literature) and the remaining gaps. No priority claim. The
proof is short, so an unindexed prior note is a real possibility.

**Verification.** Paper proof (proof.md), adversarially reviewed
(verify.md), plus verify.py regenerating 2000 terms, matching the
OEIS listing and checking kernel-class order, as a sanity check.
No Lean formalization.
