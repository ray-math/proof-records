# Novelty check (2026-12-30)

Classification: apparently open slice; novelty of the explicit complete
list is "not found" level only. No priority claim. The proof is a short
finite enumeration, so prior existence in a comment, table, or procedure
output is plausible.

Statement claimed: squarefree n, omega(n)=4, sigma(n)=a*phi(n) with
integer a>=3 — complete list of 20 prime quadruples (a=2 excluded, done
separately in sigma2phi; non-squarefree excluded).

Checked 2026-12-30 (candidate stage, next-candidates-20261230f.md §3,
plus the pre-start rechecks below):

- OEIS originals read directly (internal format) on 2026-12-30:
  - A074891: sigma(n)=phi(3n). No comments; no classification. (Its terms
    divisible by 3 are sigma=3phi solutions, e.g. 10659, 12441, 24969,
    but the entry states no completeness for any slice.)
  - A062699: sigma(k)=2phi(k) (a=2, excluded slice). Comments give
    parity/prime-power remarks only.
  - A068390: sigma(k)=4phi(k). Comments: Mersenne-type families only;
    links Broughan–Delbourgo and Broughan–Zhou. No squarefree omega=4
    sublist stated.
  - A104900: sigma(n)=6phi(n); A104901: sigma(n)=8phi(n). Comments:
    Mersenne-type families only.
  - A062699 cross-references A104900/A104901; checked as above.
  - A079363 (primes 2*3^k-1) and A003307 (k with 2*3^k-1 prime): cited by
    Broughan–Zhou for a different purpose; unrelated to this list.
  None of these entries states the squarefree omega=4, a>=3 list.
- Framing literature: Broughan–Delbourgo (2013) PDF read directly
  2026-12-30. Theorem 1: sigma=2phi, omega<=3. Theorem 2: count bound
  (at most 2^(k^2+k)-k) for squarefree solutions with omega(n)=k — a
  bound, not a list; for k=4 it does not determine the solutions.
  Broughan–Zhou (2014): phi(n)|sigma(n) with at most three prime
  factors (one exception); omega=4 is outside its stated scope.
- Left to Solve: general item mo-476578 (Sun's conjecture on values of
  sigma/phi) brief read at candidate stage; it is not this
  classification. Site search found no item for this statement; no item
  page exists to open. Recorded as a gap, not as proof of absence.
- GitHub / arXiv / Zenodo / SSRN / Formal Conjectures / Palomar: searched
  at candidate stage by statement keywords and solution values
  (10659, 12441, 24969 with sigma/phi); no record of this list found.
  GitHub search was web-search-mediated, so unindexed repositories are
  not excluded.
- Exact-list web search 2026-12-30: "10659" "12441" "24969" sigma phi
  squarefree — no classification found (unrelated OEIS b-files only).

Remaining gaps: OEIS edit histories not read; Left to Solve has no item
to inspect; unindexed code not excluded. Hence "not found", not "new".
