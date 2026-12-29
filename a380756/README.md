# A380756 — Self-inverse property and boundary formulas

Hoechang Ray Kim, 2026-12-29.

For the greedy permutation a(n) (the smallest unused m with gcd(m,n)=1 and the same number of zeros in its binary expansion), we prove a(a(n))=n and the boundary formulas a(2^k)=2^(k+1)+1, a(2^k+1)=2^(k-1) (k>1).

- Level: paper proof + numerical verification. No Lean.
- Novelty: at the level of "no proof found" (see novelty.md). Permutativity itself is a prior result (a Lean proof accepted at Left to Solve) and is not claimed.
- Files: proof.md (proof), novelty.md (novelty check record), verify.md (adversarial verification), verify.py (numerical verification).

Author: Hoechang Ray Kim, 2026-12-29.
