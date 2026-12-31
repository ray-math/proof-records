# Squarefree solutions of sigma(n) = a*phi(n) with six prime factors, a = 2 and a = 3

Hoechang Ray Kim, 2026-12-31.

## Result

For squarefree $n$ with $\omega(n)=6$ (exactly six distinct prime
factors), the equation $\sigma(n)=2\varphi(n)$ has exactly $557$
solutions and $\sigma(n)=3\varphi(n)$ has exactly $276$ solutions.
The complete lists of prime factorisations are in `note.md`; the
smallest solutions are $n=41523911=11\cdot13\cdot17\cdot19\cdot29
\cdot31$ for $a=2$ and $n=6953765=5\cdot7\cdot13\cdot17\cdot29
\cdot31$ for $a=3$, and the largest are $1045841016476465$ and
$1552823089221369$.

## Novelty level

Low, and stated plainly: this is an explicit finite classification
one step beyond the $\omega(n)=5$ squarefree cases, obtained by an
elementary monotonicity/backtracking argument. The framing
literature classifies $\sigma(n)=a\varphi(n)$ for $\omega(n)\le3$
in general (see references in `note.md`) and gives finiteness and
upper bounds for squarefree solutions at fixed $\omega(n)$, but no
explicit $\omega(n)=6$ list was found in the sources checked
below. For $a=2$ the claim is further limited: OEIS A062699 lists
all $n$ with $\sigma(n)=2\varphi(n)$, and its table of the first
$10000$ terms, ending at $77773135665445$, already contains $551$
of the $557$ values here (unlabelled by $\omega(n)$); only $6$
values exceed that table. The content for $a=2$ is therefore the
completeness statement, the explicit $\omega(n)=6$ list, and those
$6$ values, not the small values individually. For $a=3$ no OEIS
sequence for $\sigma(n)=3\varphi(n)$ was found, so no such overlap
is known, but that is a search result and an unindexed table
cannot be ruled out. This is not presented as the solution of a
deep open problem.

## Verification method

- Analytic reduction in `note.md`: for squarefree $n$,
  $\sigma(n)/\varphi(n)=\prod_{p\mid n}(p+1)/(p-1)$, and the two
  monotonicity bounds there confine the first five primes to a
  finite explicit search tree ($8454$ candidate quintuples for
  $a=2$, $7142$ for $a=3$); the sixth prime is then forced by a
  formula.
- `certificate.py` (exact rational arithmetic, runs in about a
  second): enumerates the search tree, forces the last prime,
  tests its primality by deterministic trial division, verifies
  $\prod(p_i+1)=a\prod(p_i-1)$ for every solution, and repeats the
  enumeration in two independent ways with identical lists: using
  only the weaker bound $f(q)^r>R$, and using a four-plus-two split
  (first four primes by the weak bound, fifth prime in the interval
  forced by $f(p_5)<R<f(p_5)^2$ and the consecutive-prime maximum,
  sixth prime forced). Node counts by prefix length are
  $[1,3,9,43,373,8454]$ for $a=2$ and $[1,2,5,22,201,7142]$ for
  $a=3$ (weak bound: $[1,5,16,60,419,8651]$ and
  $[1,3,10,31,225,7241]$). Every prime loop is asserted to
  terminate through its bound, so the finite prime table cannot
  silently cap the search, and the boundary cases of the bounds
  ($f(q)=R$ impossible for $r\ge2$, equality in the
  consecutive-prime bound kept, $R\le1$ forcing nothing) are
  checked in the certificate and discussed in `note.md`.
- Consistency check: the $59$ solutions for $a=2$ with $p_1=7$
  correspond bijectively to the $59$ solutions for $a=3$ with
  $p_1=3$, $p_2>7$, by replacing $f(7)=4/3$ with $f(3)=2$.

## Sources checked (2026-12-31, before and after the proof)

- Framing literature: Journal of Integer Sequences 16 (2013),
  Article 13.8.8 (the case $a=2$, $\omega(n)\le3$, finiteness for
  bounded total prime factor count, upper bounds for squarefree
  solutions at fixed $\omega(n)$); part II of the same series,
  Journal of Integer Sequences 17 (2014), Article 14.9.2,
  classifying the forms for $\omega(n)\le3$ apart from one
  exceptional case. Both were opened directly; neither contains
  $\omega(n)=6$ lists, and no later part covering $\omega(n)=6$
  was found.
- OEIS: A062699 ($\sigma(k)=2\varphi(k)$) was opened directly,
  including its comments, links, and the table of the first
  $10000$ terms (last term $77773135665445$); $551$ of the $557$
  values for $a=2$ lie in that range and $6$ exceed it, so the
  table is not the complete $\omega(n)=6$ list. The neighbouring
  entries A068390 ($a=4$) and A104901 ($a=8$) linked from the
  framing literature were also opened. Searches for an OEIS
  sequence defined by $\sigma(n)=3\varphi(n)$ found none; this was
  search-based, so an unindexed entry cannot be ruled out.
- Left to Solve: searches for this equation and for A062699 found
  only neighbouring problems (the range of $\sigma(n)/\varphi(n)$,
  and other $\sigma$/$\varphi$ equations), not this
  classification; there is no entry page for it to open.
- isitsolved: site-restricted and general searches for the
  $\sigma/\varphi$ ratio classification returned no entry.
- arXiv, Zenodo, SSRN: site-restricted searches for the
  $\sigma(n)/\varphi(n)$ ratio with squarefree and $\omega$
  conditions, returned nothing
  on this classification beyond the framing literature itself.
- Formal Conjectures and Palomar: searches by A062699 and by the
  equation returned no statement of this classification.
- Exact values: searches for the counts $557$ and $276$ together
  with the equation, for the smallest values $41523911$ and
  $6953765$, for the largest values $1045841016476465$ and
  $1552823089221369$, and for the tuple $11,13,17,19,29,31$
  returned no published list (the smallest $a=2$ value is of
  course a term of A062699 itself).
