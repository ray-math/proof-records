# Novelty check — A357057 boundary-ratio pattern (2026-12-30)

Classification: apparently open; novelty at the "no earlier proof
found" level only. The claim is the boundary-ratio pattern only;
permutation/primes-in-order for A356886 is prior work and is not
claimed (and not needed).

Checked (candidate stage, 2026-12-30, plus pre-start recheck):
- OEIS A357057 original entry and comments: Scheuerle's pattern
  conjecture with heuristic only, no proof recorded. A356886,
  A359416, A365436, A005940 entries checked.
- Left to Solve item page for A357057 opened directly: only a
  mis-stated formal version refuted by Lean; main pattern stated
  unsolved; at least 4 attempts, 2 returned "too hard", last attempt
  2026-12-06. A356886 permutation/primes Lean proof accepted
  2026-11-29 (prior work, excluded from claim).
- Siblings: A359416 and A365436 already have permutation proofs
  (excluded); A005940 known results do not include this pattern.
- GitHub / web search for "A357057" and the pattern statement: no
  earlier proof found (only the mis-stated-version files linked from
  Left to Solve). Full code-search sweep not possible; recorded as a
  gap.
- arXiv, Zenodo, SSRN: no record for A357057/A356886 found.
- Formal Conjectures, Palomar: web search found no entry/proof;
  direct exhaustive registry query not done; recorded as a gap.
- Framing literature: Doudna A005940 and variants A356886, A359416,
  A365436, ternary A356867 compared; known results are
  permutation/primes-in-order/boundary values/even bisection. No
  general theorem containing the repeated-prime run pattern was
  found in the checked sibling range.
- Author/phrase search (Scheuerle, Curtz, pattern wording): nothing.

Statement freezing: the OEIS wording is ambiguous about initial
terms; the proved statement fixes b(1)=b(2)=b(3)=3 as initial
exceptions and blocks of length s+2 from m=4, matching all 31 listed
terms. This interpretation is stated explicitly in proof.md.
