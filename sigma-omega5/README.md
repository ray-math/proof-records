# Squarefree solutions of sigma(n) = a*phi(n) with five prime factors, a = 2 and a = 3

Hoechang Ray Kim, 2026-12-31.

## Result

For squarefree $n$ with $\omega(n)=5$ (exactly five distinct prime
factors), the equation $\sigma(n)=2\varphi(n)$ has exactly $40$
solutions and $\sigma(n)=3\varphi(n)$ has exactly $27$ solutions.
The complete lists of prime factorisations are in `note.md`; the
smallest solutions are $n=1390753=7\cdot13\cdot17\cdot29\cdot31$
for $a=2$ and $n=124355=5\cdot7\cdot11\cdot17\cdot19$ for $a=3$.

## Novelty level

Low to moderate, and stated plainly: this is an explicit finite
classification one step beyond the $\omega(n)=4$ squarefree cases,
obtained by an elementary monotonicity/backtracking argument. The
framing literature classifies $\sigma(n)=a\varphi(n)$ for
$\omega(n)\le3$ in general (see references in `note.md`) and gives
finiteness and upper bounds for fixed $\omega(n)$, but no explicit
$\omega(n)=5$ list was found in the sources checked below. This is
not presented as the solution of a deep open problem; its content
is the complete explicit list, with a short proof that the list is
complete.

## Verification method

- Analytic reduction in `note.md`: for squarefree $n$,
  $\sigma(n)/\varphi(n)=\prod_{p\mid n}(p+1)/(p-1)$, and the two
  monotonicity bounds there confine the first four primes to a
  finite explicit search tree ($154$ candidate quadruples for
  $a=2$, $86$ for $a=3$); the fifth prime is then forced by a
  formula.
- `certificate.py` (exact rational arithmetic, runs in well under a
  second): enumerates the search tree, forces the last prime,
  tests its primality by deterministic trial division, verifies
  $\prod(p_i+1)=a\prod(p_i-1)$ for every solution, and repeats the
  enumeration with only the weaker bound $f(q)^r>R$ as an
  independent implementation, obtaining identical lists. Node
  counts by prefix length are $[1,2,6,24,154]$ for $a=2$ and
  $[1,2,4,13,86]$ for $a=3$.

## Sources checked (2026-12-31, before and after the proof)

- Framing literature: Journal of Integer Sequences 16 (2013),
  Article 13.8.8 (the case $a=2$, $\omega(n)\le3$, finiteness for
  bounded total prime factor count, upper bounds for squarefree
  solutions at fixed $\omega(n)$); part II of the same series,
  Journal of Integer Sequences 17 (2014), Article 14.9.2,
  classifying the forms for $\omega(n)\le3$ apart from one
  exceptional case. Neither contains the $\omega(n)=5$ lists.
- General web: searches for the equation with five distinct prime
  factors, for the count $40$, and for exact values and tuples from
  the lists (including $1390753$, $602036045$, and the tuple
  $7,13,17,29,31$) returned no published list.
- arXiv, Zenodo, SSRN: site-restricted searches for the
  $\sigma(n)/\varphi(n)$ ratio with squarefree and $\omega$
  conditions returned nothing on this classification.
- OEIS: A062699 (numbers $n$ with $\sigma(n)=2\varphi(n)$) lists
  many of the $a=2$ values here among solutions of all forms, so
  individual values are not new. What was not found, in A062699 or
  elsewhere in the sources checked, is a complete list restricted
  to squarefree $n$ with $\omega(n)=5$ (for $a=2$ or $a=3$); the
  novelty claim is limited to that complete $\omega(n)=5$
  classification. This was search-based, so an unindexed table
  cannot be ruled out.
- Left to Solve and isitsolved: searches for this equation found
  only neighbouring problems, not this classification.
