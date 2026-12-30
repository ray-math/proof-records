# OEIS A307091: a supercongruence for an alternating sum of squared binomial coefficients

Hoechang Ray Kim, 2026-12-30.

## Result

For $a(n)=\sum_{k=0}^{\lfloor n/2\rfloor}(-1)^k\binom{n}{2k}^2$ (OEIS
A307091), the congruence $a(np^r)\equiv a(np^{r-1})\pmod{p^{2r}}$
holds for every prime $p\ge3$ and all positive integers $n,r$; in
fact $v_p(a(pT)-a(T))\ge2v_p(T)+2$ for all $T\ge1$.

## Novelty level

The statement is the conjecture recorded in the OEIS entry itself,
which still lists it as a conjecture with no proof. No prior proof of
this entry was found in the sources checked below. The proof is
elementary modulo one classical input: for $p\ge5$ it uses the
classical refined binomial supercongruence
$v_p\bigl(\binom{pT}{pU}-\binom{T}{U}\bigr)\ge3+v_p(TU(T-U))$
(arXiv:1409.3820, equation (23)); the case $p=3$, which that input
does not cover, is proved directly by a $3$-adic harmonic-sum
estimate. So the result is best described as a short proof of a
recorded conjecture, not as a new general theorem: the $p\ge5$ part
is an application of classical literature, and the $p=3$ part is an
elementary refinement in the same spirit. General constant-term /
exponential-transform supercongruence theorems in the recent
literature were considered; this sequence is not of the rational
exponential-transform form those theorems address, and no statement
found there covers this entry (in particular not at $p=3$).

## Verification method

- Analytic proof in `note.md`, covering all primes $p\ge3$, all
  $n,r\ge1$, including boundary cases $U=0$, $U=T$, $T=1$, and
  $a(T)=0$.
- `certificate.py` (exact integer/rational arithmetic, runs in a few
  seconds): initial terms; an independent implementation of $a(n)$
  via $\operatorname{Re}\sum_j i^j\binom{n}{j}^2$ for $n\le60$; the
  literal congruence for primes $3\le p\le31$, $1\le n\le30$,
  $1\le r\le4$, $np^r\le1500$ (490 cases); the stronger one-step
  estimate for $p\in\{3,5,7,11,13\}$, $1\le T\le80$ (400 cases); the
  binomial-square lemma for $p\in\{3,5,7,11\}$, $1\le T\le60$, all
  $0\le U\le T$ (7560 cases); the $3$-adic harmonic-sum bounds for
  $1\le U\le60$, $1\le m\le12$ (720 cases); instances of the cited
  classical congruence for $p\in\{5,7,11,13\}$, $2\le T\le40$
  (3120 cases). All checks pass.

## Sources checked (2026-12-30, before and after the proof)

- OEIS entry A307091 itself: definition, initial terms, conjecture
  wording; no proof recorded.
- Left to Solve (lefttosolve.com): site search for the A-number
  returned no results; no entry or proof found. This is a search
  result, not a confirmed absence from every part of that site.
- Zenodo, arXiv, SSRN: searches by A-number returned no relevant
  records.
- General web: searches by A-number, by the defining sum, by the
  congruence shape, and by initial terms returned no proof; the only
  relevant hit restates the OEIS conjecture as open.
- Framing literature: the classical binomial supercongruence used
  for $p\ge5$ (arXiv:1409.3820, equation (23)) and its $p=3$
  analogue in the literature (ratio congruent to
  $1-p^2TU(T-U)$ modulo $p^3$), which is weaker than what is needed
  here and is therefore replaced by a direct proof; recent general
  supercongruence theorems for exponential transforms of factorial
  ratios, which do not apply to this sequence.
