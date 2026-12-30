# OEIS A357963: permutation and primes in natural order

Author: Hoechang Ray Kim. Date: 2026-12-30.

**Result.** The greedy sequence A357963 (least unused multiple of a new
prime divisor of the previous term, with squarefree-kernel fallback) is
a permutation of the positive integers, and its prime terms occur in
natural order. The conjectured $2p,p,3p$ pattern for odd primes is not
proved here.

**Novelty.** "No proof found" level; see novelty.md for the places
checked (OEIS and its history, Left to Solve item and repository,
siblings A357992/A357994/A358267/A352187/A357942, GitHub, arXiv,
Zenodo, SSRN, Formal Conjectures, Palomar, framing literature) and the
remaining gaps. No priority claim. The sibling A357992 has an accepted
Lean proof of the same two properties under a different rule and does
not cover this sequence.

**Verification.** Paper proof (proof.md), adversarially reviewed
(verify.md), plus verify.py recomputing 200,000 terms as a sanity
check. No Lean formalization.
