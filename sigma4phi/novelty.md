# Novelty check (2026-12-30)

Claim checked: classification of $\sigma(n) = 4\varphi(n)$ for
$n = 2^e p^a q^b$ ($e \ge 1$, $p < q$ odd primes), namely $a = b = 1$ and
$(p-1-2M)(q-1-2M) = 4M(M+1)$ with $M = 2^{e+1}-1$.

Novelty level: **"not found"** — no prior proof of this classification
was found in the places below. This is not a claim of priority or of the
problem being unresolved in the literature.

Places checked (2026-12-30):

- Broughan–Zhou (2014), "On the ratio of the sum of divisors and Euler's
  totient function II", J. Integer Sequences 17, Article 14.9.2, read in
  the original: the $\omega(n) \le 3$ classification of
  $\varphi(n) \mid \sigma(n)$ leaves quotient 4 with $n$ even as the
  exception; Lemma 13 covers $\omega(n) = 2$ (Mersenne family), Lemma 14
  covers $\omega(n) = 3$, quotient 4, $n$ odd ($n \in \{105, 1485\}$).
  For $n$ even, $\omega(n) = 3$, quotient 4 they record found solutions
  of the form $2^e p q$ (e.g. 418, 3596, 8636; 33 at $e = 23$) without
  proving the exponents are 1, and leave infinitude open.
- Broughan–Delbourgo (2013), part I: $\sigma(n) = 2\varphi(n)$,
  $\omega(n) \le 3$; does not contain this slice. No part III found.
- OEIS A068390 ($\sigma(k) = 4\varphi(k)$), A020492 (balanced numbers),
  A062699 ($\sigma = 2\varphi$), A104901 ($\sigma = 8\varphi$), read
  directly: comments give the Mersenne family only; no $2^e p q$
  classification or exponent-1 proof.
- Left to Solve item pages oeis-a068390, oeis-a020492, oeis-a062699,
  oeis-a104901 opened directly: all 404 (no item). Sibling oeis-a351112
  exists with an accepted Lean proof, but its statement (average-value
  convergence for balanced numbers) is a different problem.
- Left to Solve repository (lefttosolve2/open-math-agents): GitHub code
  search for `oeis-a068390` and filenames
  `oeis-a068390/a020492/a062699/a104901.lean` returned 0 results;
  `proofs/`, `statements/`, `reductions/` files for these ids are absent
  (control id a351112 resolves normally). Body matches for "A068390" were
  hex-hash substrings only.
- Formal Conjectures repository: code search for A068390, Broughan,
  A020492, balanced sigma: 0 results. The $\sigma/\varphi$ entry found
  (MathOverflow 476578, Sun's value-set conjecture) is a different problem.
- Palomar registry: site search for A068390, Broughan, balanced/A020492:
  no results. Limitation: item pages are JS-rendered, so no exhaustive
  API query was made.
- MathOverflow: site search found no thread on this slice; the related
  discussion is MO 476578 (different problem).
- arXiv, Zenodo, SSRN, general web/GitHub search (2026-12-30): keyword
  searches on Broughan/Zhou/$\sigma$/$\varphi$/A068390 and on the terms
  418/3596 with $\omega(n) = 3$ found no follow-up classification, no
  preprint, and no Lean formalization of this slice. Sándor–Atanassov
  (2019) on balanced numbers uses a different definition.
- Framing literature: general results on $\varphi(n) \mid \sigma(n)$ /
  balanced numbers found in the searches above do not contain this slice;
  Broughan–Zhou's own statement that the case is exceptional was
  re-verified in the original, so the result is not an immediate
  corollary of their lemmas.

Remaining gaps: Palomar exhaustive API query, files outside code-search
indexing, and a full citing-paper census (e.g. MathSciNet) were not done.
Re-check before any journal submission.
