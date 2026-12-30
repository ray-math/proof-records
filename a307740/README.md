# OEIS A307740: multiply-perfect numbers are terms

Hoechang Ray Kim, 2026-12-30.

**Result.** Every multiply-perfect number $k$ (OEIS A007691, i.e.
$\sigma(k) = tk$ for a positive integer $t$) satisfies
$k \mid \operatorname{lcm}(\tau(k), \sigma(k))$, so A007691 is a
subsequence of A307740. This proves the conjecture recorded in the
A307740 entry. A prime-wise characterisation of all A307740 terms is
included as a lemma.

**Novelty level.** Very small / trivial observation. The conjecture
follows immediately from the definitions by transitivity of
divisibility ($k \mid \sigma(k) \mid
\operatorname{lcm}(\tau(k), \sigma(k))$); $\tau$ is irrelevant to the
main statement. Recorded for completeness, not as a substantial
result.

**Verification method.** Complete analytic proof for all positive
integers $k$ (including the boundary case $k = 1$), in `note.md`.
`certificate.py` is a finite sanity check only: divisor sieve up to
$k \le 200000$, agreement with the OEIS initial segment up to $10000$,
the lemma checked for $k \le 5000$, and an independent
factorisation-based check of the 27 multiply-perfect numbers listed in
A007691. It runs cleanly from scratch with the Python standard library
only.

**Sources checked for prior proofs (2026-12-30).**

- OEIS A307740 entry itself (read directly): the statement is recorded
  as a conjecture; no proof is recorded in the entry. OEIS A007691
  entry likewise lists A307740 only as a conjectured supersequence.
- Left to Solve (lefttosolve.com): site search for the A-number
  returned no results; no entry found. (Search-index absence, not a
  direct confirmation from the site's own index.)
- Zenodo, arXiv, SSRN: web searches by A-number and by key phrase
  ("multiply-perfect numbers are terms", "k divides lcm(tau(k),
  sigma(k))") returned no relevant record.
- General web, including trureturing.org (site search: no results):
  only the OEIS entry and an automatically generated open-problems
  index page restating the conjecture were found; no proof.

Searches were repeated at the end of the work over the same sources
with the same outcome.
